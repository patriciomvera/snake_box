import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s26050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557896908816) (lf 57349) (lf 57349)) (node (lf 999903581552459926) (lf 9371900862525073948744) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117661167575174) (lf 130851950936086) (lf 117661167575174) (lf 117661167575174)) (lf 16309182643)) (node (node (lf 110511187435657) (lf 7084369465202851627036) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 1441819) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 114362497499206) (lf 1744981) (lf 1744981)) (lf 3482023)) (node (node (lf 114910844559503) (lf 8265096195010743402526) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702859460757) (lf 138002668650576) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 8560181054193896308774) (lf 2056403) (lf 2056403)) (lf 3293509)) (node (node (lf 118207768879251) (lf 117659421818926) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 7674737322161552801800) (lf 4094009373) (lf 4094009373)) (lf 7047274567) (lf 5829855753602429288464))) (node (node (node (lf 2483134469) (lf 94568200896536) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 1130484879457419272) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874309) (lf 1062931982679998486) (lf 57729796874309) (lf 57729796874309)) (lf 69826975162455)) (node (node (lf 15944059559947) (lf 117658213859356) (lf 15944059559947) (lf 15944059559947)) (node (lf 131404458762415) (lf 16510050422) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653250196) (lf 16375513176) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277077)) (node (node (lf 12013723795) (lf 9371756731943835041836) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 675614714654539784) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523620447) (lf 108863463030854) (lf 8523620447) (lf 8523620447)) (lf 3342681)) (node (node (lf 7896026205551489900690) (lf 8265006135112823734324) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309023) (lf 130851279847436) (lf 4228309023) (lf 4228309023)) (lf 1908841) (lf 6346391609265000529936))) (node (node (node (lf 2617319431) (lf 7822320290746845429784) (lf 2617319431) (lf 2617319431)) (node (lf 7046897701) (lf 1130538755527983112) (lf 7046897701) (lf 7046897701)) (node (lf 114912455598217) (lf 114360350015526) (lf 114912455598217) (lf 114912455598217)) (lf 2023657)) (node (node (lf 774704907278172292) (lf 8264925058224903012382) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105564995961004) (lf 1130533259983028262) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951382) (lf 9002758795676143108132) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260709)) (node (node (lf 99516339626131) (lf 116559775957036) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542169) (lf 792723703497785352) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401323098192) (lf 108857557303352) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3309923)) (node (node (lf 10330573028832560971784) (lf 7822284278442500816950) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581121) (lf 9932570644) (lf 1581121) (lf 1581121)) (lf 893029) (lf 9371720687753653223440))) (node (node (node (lf 13355901063) (lf 6420241642551826022428) (lf 13355901063) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 1130512368053829652) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6510223377) (lf 13288128568) (lf 6510223377) (lf 6510223377)) (lf 2089185)) (node (node (lf 711647915559436422) (lf 7822284265248361283614) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638579237) (lf 138004279394360) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691760790363645214744) (lf 8707908128071660404772) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3424567)) (node (node (lf 7822230218758660702340) (lf 7084369475098456277038) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564827) (lf 882802293115224072) (lf 1564827) (lf 1564827)) (node (lf 7852630117) (lf 8560226106682844512324) (lf 7852630117) (lf 7852630117)) (lf 3219847)) (node (node (lf 10478164998020038606868) (lf 116561118134336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111478853765) (lf 81369766494228) (lf 117111478853765) (lf 117111478853765)) (lf 131407344877742) (lf 100065222246416)))) (node (node (node (node (lf 1161938600137375748) (lf 8265096187314162008080) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3557138469) (lf 2080894) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 8560027923010472411158) (lf 1646665) (lf 1646665)) (lf 7852564533)) (node (node (lf 900803497552822404) (lf 9371765730346996776988) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 16845930564) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 130855172161606) (lf 64327403610133) (lf 64327403610133)) (lf 3211529)) (node (node (lf 114910844559497) (lf 6715398563727063498796) (lf 114910844559497) (lf 114910844559497)) (node (lf 1098981675319574676) (lf 1130533264412213352) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810525) (lf 114361021104184) (lf 1810525) (lf 1810525)) (lf 3227975)) (node (node (lf 100615582834823) (lf 123156980039726) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559213) (lf 8781541966586139164680) (lf 12953559213) (lf 12953559213)) (lf 7986798631) (lf 83572547584016))) (node (node (node (lf 9463472261) (lf 7379481339386699038744) (lf 9463472261) (lf 9463472261)) (node (lf 100067236438150) (lf 1130493675550572552) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729259970569) (lf 107763145932836) (lf 57729259970569) (lf 57729259970569)) (lf 17114783987)) (node (node (lf 9887580933094851559428) (lf 7084324430306089467934) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 1130511269615927332) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 135255500439656) (lf 65426915254295) (lf 65426915254295)) (lf 3424537)) (node (node (lf 1220629) (lf 7822239236948668891180) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 91268592222216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523603999) (lf 1044949474571255888) (lf 8523603999) (lf 8523603999)) (lf 3318163)) (node (node (lf 1253401) (lf 7896107282434980642868) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 11812323342) (lf 8523341855) (lf 8523341855)) (lf 128108541542600) (lf 86871082516496))) (node (node (node (lf 4764852231) (lf 139648178307096) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 1130533258238197772) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 130853024677926) (lf 936859236700815496) (lf 936859236700815496)) (lf 2056435)) (node (node (lf 17043571204103) (lf 98966650126366) (lf 17043571204103) (lf 17043571204103)) (node (lf 105564995944592) (lf 138001864065092) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348821) (lf 882795691481956388) (lf 53332287348821) (lf 53332287348821)) (lf 3457321)) (node (node (lf 99516339658901) (lf 116559775957036) (lf 99516339658901) (lf 99516339658901)) (node (lf 499755) (lf 8560027915313891016712) (lf 499755) (lf 499755)) (node (lf 942181) (lf 1044949469739221048) (lf 942181) (lf 942181)) (lf 3408241)) (node (node (lf 10268885140) (lf 116560447045686) (lf 10268885140) (lf 10268885140)) (node (lf 175926223028284) (lf 127553281785876) (lf 175926223028284) (lf 175926223028284)) (lf 130307833233580) (lf 95667175669776))) (node (node (node (lf 1140924423) (lf 94568469331996) (lf 1140924423) (lf 1140924423)) (node (lf 11068532865973856010252) (lf 1130537656821645332) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027391120) (lf 15838576696) (lf 14027391120) (lf 14027391120)) (lf 3162371)) (node (node (lf 783713206178758790) (lf 109961766567966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 138005219033144) (lf 31339638464533) (lf 31339638464533)) (node (lf 778323) (lf 891809494383247398) (lf 778323) (lf 778323)) (lf 3522875)) (node (node (lf 30238650343447) (lf 7822239238048180518958) (lf 30238650343447) (lf 30238650343447)) (node (lf 1400987) (lf 1062946278210371592) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 8707908145663846449220) (lf 6778560549) (lf 6778560549)) (lf 3441021)) (node (node (lf 990878240020267148) (lf 117660629778496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404100) (lf 8707754996888236507156) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449976913) (lf 105562780467216)))) (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 139652339056726) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 96767090032662) (lf 40136939708425) (lf 40136939708425)) (lf 16443662517)) (node (node (lf 1006739467) (lf 7896071240443822080028) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 1269848) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 117112149942421) (lf 127557308317776) (lf 117112149942421) (lf 117112149942421)) (lf 3195149)) (node (node (lf 936845489248256136) (lf 7895990184446622285868) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1499191) (lf 1130537662727225452) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 135251742343224) (lf 761941) (lf 761941)) (lf 3293515)) (node (node (lf 118208171532435) (lf 100067638165556) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 1062924286098604040) (lf 12684992669) (lf 12684992669)) (lf 15638257863) (lf 6346382602065745772560))) (node (node (node (lf 10000375941) (lf 7084360455804573614104) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 1130511267736879112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745161) (lf 127554355527716) (lf 57730333745161) (lf 57730333745161)) (lf 17114783959)) (node (node (lf 95118293049483) (lf 7895981169550786134046) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 1130537657895387172) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151126) (lf 135256305746036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490077)) (node (node (lf 46731190542357) (lf 105564659515436) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 108860778528776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17114587351) (lf 127555160834136) (lf 17114587351) (lf 17114587351)) (lf 3473761)) (node (node (lf 31337759301641) (lf 117659824472116) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114341567) (lf 882802293517877262) (lf 17114341567) (lf 17114341567)) (lf 16040960235) (lf 9371657637358869921808))) (node (node (node (lf 9597689991) (lf 6420178592157042720796) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 138000521609230) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 13288996934) (lf 1663051) (lf 1663051)) (lf 208914457788476)) (node (node (lf 87420906365067) (lf 8264952079822667284510) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920813158069854226) (lf 138004279984232) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53332287348761) (lf 1062939679261130788) (lf 53332287348761) (lf 53332287348761)) (lf 3391789)) (node (node (lf 117110136316053) (lf 9371900847131911159852) (lf 117110136316053) (lf 117110136316053)) (node (lf 11584834534455200006170) (lf 747672308692598792) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990885) (lf 1099008059235991608) (lf 1990885) (lf 1990885)) (lf 3195253)) (node (node (lf 237595) (lf 117659958689846) (lf 237595) (lf 237595)) (node (lf 106115624304816) (lf 7305649324896429572116) (lf 106115624304816) (lf 106115624304816)) (lf 8523735147) (lf 6715425569931664982032))) (node (node (node (lf 4899151881) (lf 7084333436405832597532) (lf 4899151881) (lf 4899151881)) (node (lf 103915728511141) (lf 137998776074262) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 108864805060676) (lf 1728595) (lf 1728595)) (lf 3227907)) (node (node (lf 44531361898505) (lf 116558836432926) (lf 44531361898505) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 1130531062973005892) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810635) (lf 882796790993584166) (lf 1810635) (lf 1810635)) (lf 3473729)) (node (node (lf 47830836371475) (lf 7822284274044454305838) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548349) (lf 1062924286098341896) (lf 1548349) (lf 1548349)) (node (lf 15638241445) (lf 1062958370959065158) (lf 15638241445) (lf 15638241445)) (lf 3359103)) (node (node (lf 1302559) (lf 9371900858127027437632) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195910) (lf 90170020102166) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 202317522370640) (lf 9371810759746200797200)))) (node (node (node (node (lf 872488965) (lf 86871619387416) (lf 872488965) (lf 872488965)) (node (lf 125356406513796) (lf 139652204838996) (lf 125356406513796) (lf 125356406513796)) (node (lf 57730333745223) (lf 1062931982679736342) (lf 57730333745223) (lf 57730333745223)) (lf 1103514964915290292)) (node (node (lf 11476787339) (lf 1277980) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 16846258284) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098999269653364932) (lf 135253889826896) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3457297)) (node (node (lf 3422724115) (lf 98967589650476) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 7305550239107557474312) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101304989) (lf 1044942877501489220) (lf 15101304989) (lf 15101304989)) (lf 3424599)) (node (node (lf 118209782210711) (lf 105565196386356) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 90169349013516) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 85771570872336))) (node (node (node (lf 13221666949) (lf 7379517368183718068248) (lf 13221666949) (lf 13221666949)) (node (lf 3825524745) (lf 1130531058946473992) (lf 3825524745) (lf 3825524745)) (node (lf 128107132035271) (lf 135250937036836) (lf 128107132035271) (lf 128107132035271)) (lf 16577650871)) (node (node (lf 95118293049477) (lf 7379481342685233922078) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 1130511269750145062) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 7305658340891777351716) (lf 122609976533143) (lf 122609976533143)) (lf 3440927)) (node (node (lf 83418980840614172431630340) (lf 9371810775139363586092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543159) (lf 129751499767816) (lf 4362543159) (lf 4362543159)) (node (lf 12986944728738600517712) (lf 1071984266475061352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162467)) (node (node (lf 48929945329673) (lf 123157382692916) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226783) (lf 882783598196326414) (lf 12819226783) (lf 12819226783)) (lf 9224444023324234301610) (lf 7084324422609508073488))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (node (lf 1053937981860438154) (lf 1130494775867523092) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1712209) (lf 15839133804) (lf 1712209) (lf 1712209)) (lf 1720444884026638398)) (node (node (lf 96217938927759) (lf 100066161770526) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 138005219508342) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 8560172045895129923620) (lf 48933972287513) (lf 48933972287513)) (lf 3277107)) (node (node (lf 117110136283269) (lf 7084360467899201519662) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548443) (lf 8560036922513145774088) (lf 1548443) (lf 1548443)) (node (lf 133056612319460) (lf 8707755023276515573828) (lf 133056612319460) (lf 133056612319460)) (lf 3252619)) (node (node (lf 1269907) (lf 9371954895824997842998) (lf 1269907) (lf 1269907)) (node (lf 1459221259681832964) (lf 891809493175287828) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 140203773485231) (lf 7822230214356251344912))) (node (node (node (lf 110511187370119) (lf 9371729701549977747484) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812916909) (lf 1130533258909286422) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916691) (lf 129755526299716) (lf 14295916691) (lf 14295916691)) (lf 3326211)) (node (node (lf 79724190736521) (lf 117658348077086) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 138001997561926) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 1062940778772758566) (lf 1827019) (lf 1827019)) (lf 3178821)) (node (node (lf 84023517546404981246148614) (lf 8265042160611307880494) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 532541) (lf 882780299661443080) (lf 532541) (lf 532541)) (node (lf 16443547845) (lf 1062963868517204048) (lf 16443547845) (lf 16443547845)) (lf 3473791)) (node (node (lf 86441664369572064459407374) (lf 116561655005256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 127008023060679) (lf 114359276273686) (lf 127008023060679) (lf 127008023060679)) (lf 16443662547) (lf 9371846788543219826704))))) (node (node (node (node (node (lf 90117) (lf 117657408552976) (lf 90117) (lf 90117)) (node (lf 999903581552459918) (lf 1736788) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126457260597382) (lf 135249997512726) (lf 126457260597382) (lf 126457260597382)) (lf 9224480056519836713138)) (node (node (lf 684626317392527492) (lf 100066027552796) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709976289488486540) (lf 1441947) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327135158293) (lf 13288276038) (lf 64327135158293) (lf 64327135158293)) (lf 3514795)) (node (node (lf 97316510998665) (lf 9371900839435329765406) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322458773) (lf 138004279394392) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 1044926379995103270) (lf 1728667) (lf 1728667)) (lf 3342661)) (node (node (lf 87421443301511) (lf 139649654702126) (lf 87421443301511) (lf 87421443301511)) (node (lf 499757) (lf 891787498916200456) (lf 499757) (lf 499757)) (lf 7986864231) (lf 6346364587667236257808))) (node (node (node (lf 4630618117) (lf 94568200896536) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 1130485978969063432) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 91270471270436) (lf 44535120437257) (lf 44535120437257)) (lf 69826975162423)) (node (node (lf 15944059559941) (lf 139648446742556) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403519221903) (lf 16846340214) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 16509747288) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 14161207443) (lf 7084369473998944649260) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 675614716802023432) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338079) (lf 1044943977013116998) (lf 6510338079) (lf 6510338079)) (lf 3359067)) (node (node (lf 7896026202252887867526) (lf 9371810779537410097204) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341879) (lf 135249326424076) (lf 8523341879) (lf 8523341879)) (lf 860233) (lf 6641539514444890226704))) (node (node (node (lf 4764803079) (lf 9371846792941266337816) (lf 4764803079) (lf 4764803079)) (node (lf 7046733833) (lf 10403020812) (lf 7046733833) (lf 7046733833)) (node (lf 128106595131529) (lf 11140792358) (lf 128106595131529) (lf 128106595131529)) (lf 2007273)) (node (node (lf 774704907479523460) (lf 9371729702649489375262) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318457409680) (lf 1130534359494672422) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108003719927611542) (lf 96768029556772) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309861)) (node (node (lf 117108525670547) (lf 117659287601196) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825639449) (lf 738665109437841416) (lf 3825639449) (lf 3825639449)) (node (lf 15101321425) (lf 1044943972181000248) (lf 15101321425) (lf 15101321425)) (lf 3342691)) (node (node (lf 84122774184073) (lf 7896071254737473241142) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047702584) (lf 107762072190996) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 892973) (lf 6715398548333900709904))) (node (node (node (lf 13356032135) (lf 6641602571436743295004) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 1130531059751780372) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 123709085524113) (lf 13959299128) (lf 123709085524113) (lf 123709085524113)) (lf 2089153)) (node (node (lf 783705509597364358) (lf 7896071241543333707806) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864371) (lf 138004547862584) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691792317210438467608) (lf 9003056033251550101540) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3359035)) (node (node (lf 7822230220957683957892) (lf 7379517380278345973806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056383) (lf 891809492369981448) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 1044942872669519940) (lf 7315693637) (lf 7315693637)) (lf 3375485)) (node (node (lf 10478164998020038606860) (lf 117660629778496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125358554284229) (lf 1044916484390191124) (lf 125358554284229) (lf 125358554284229)) (lf 139654017663150) (lf 7822239221555506102288)))) (node (node (node (node (lf 1106053) (lf 9371900831738748370960) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608644) (lf 117661971955796) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 44535120453701) (lf 792724803948953622) (lf 44535120453701) (lf 44535120453701)) (lf 7852433461)) (node (node (lf 900803498022609030) (lf 105563585773596) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 61026049777679) (lf 16845946950) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 134153707094086) (lf 64327135043605) (lf 64327135043605)) (lf 3260681)) (node (node (lf 792713258540826760) (lf 95669054717996) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1098977826827436180) (lf 1130534363923857512) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321749) (lf 11811881016) (lf 6510321749) (lf 6510321749)) (lf 3260743)) (node (node (lf 118207768879239) (lf 139649654702126) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559197) (lf 936823495189987336) (lf 12953559197) (lf 12953559197)) (lf 6912794663) (lf 7822104113566684741648))) (node (node (node (lf 10000343173) (lf 95667712540696) (lf 10000343173) (lf 10000343173)) (node (lf 126456052433063) (lf 1130494775062216712) (lf 126456052433063) (lf 126456052433063)) (node (lf 57730333810761) (lf 108862657576996) (lf 57730333810761) (lf 57730333810761)) (lf 16577880279)) (node (node (lf 9887652990688889487364) (lf 94568603549726) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131404458745999) (lf 1130512369127571492) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426781003799) (lf 130857722298476) (lf 65426781003799) (lf 65426781003799)) (lf 3375389)) (node (node (lf 29139004465171) (lf 8264961094718503436332) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220161190) (lf 11812274184) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321431) (lf 1062963873080770640) (lf 15101321431) (lf 15101321431)) (lf 3375457)) (node (node (lf 13745439023113) (lf 9371846808334429126708) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575607) (lf 114358739402766) (lf 12953575607) (lf 12953575607)) (lf 1925227) (lf 86871082516496))) (node (node (node (lf 2617434119) (lf 116558433779736) (lf 2617434119) (lf 2617434119)) (node (lf 10994736874783114616842) (lf 1130485979371716622) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1044945627757707400) (lf 135251071254566) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2056427)) (node (node (lf 25840603766799) (lf 98966650126366) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 138001998282822) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 891802890870915108) (lf 48934106603593) (lf 48934106603593)) (lf 3244331)) (node (node (lf 117108525703317) (lf 117659287601196) (lf 117108525703317) (lf 117108525703317)) (node (lf 516147) (lf 8707601867903835865096) (lf 516147) (lf 516147)) (node (lf 1594336947366314084) (lf 127550328864824) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3457393)) (node (node (lf 84122707067016) (lf 117659958689846) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028280) (lf 129752305074196) (lf 175926223028280) (lf 175926223028280)) (lf 15906717868) (lf 7822203192758487072784))) (node (node (node (lf 1677860873) (lf 7822194192156302082076) (lf 1677860873) (lf 1677860873)) (node (lf 97318390292645) (lf 16845553686) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034097808) (lf 15972810808) (lf 15034097808) (lf 15034097808)) (lf 3187075)) (node (node (lf 1187857) (lf 109961766567966) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 1130512371275055172) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765570287955020955674) (lf 96768164036646) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3350935)) (node (node (lf 47830836387863) (lf 9371765740242601426990) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056363) (lf 882780298319167496) (lf 2056363) (lf 2056363)) (node (lf 15906709733) (lf 936857580050448454) (lf 15906709733) (lf 15906709733)) (lf 3473789)) (node (node (lf 990895282651873428) (lf 123158187999296) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125358554259588) (lf 8781541973183208931348) (lf 125358554259588) (lf 125358554259588)) (lf 7449944145) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (node (lf 98967590576260) (lf 139653010145376) (lf 98967590576260) (lf 98967590576260)) (node (lf 48933703852103) (lf 936845489583292438) (lf 48933703852103) (lf 48933703852103)) (lf 16443547861)) (node (node (lf 5033287691) (lf 9371810766343270563868) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594852366) (lf 2056280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704470319253) (lf 129756331606096) (lf 134704470319253) (lf 134704470319253)) (lf 3244301)) (node (node (lf 936845489248239752) (lf 9371729710346070769708) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339772698647) (lf 1130537662861443182) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 891820490170613828) (lf 6241820701) (lf 6241820701)) (lf 3342667)) (node (node (lf 118209782145171) (lf 100067638165556) (lf 118209782145171) (lf 118209782145171)) (node (lf 864795044384964764) (lf 1071931485487562760) (lf 864795044384964764) (lf 864795044384964764)) (lf 15638257831) (lf 6420169578360718196752))) (node (node (node (lf 11074117765) (lf 98966247473176) (lf 11074117765) (lf 11074117765)) (node (lf 3825524773) (lf 1130512367248523272) (lf 3825524773) (lf 3825524773)) (node (lf 114912455614661) (lf 129753378816036) (lf 114912455614661) (lf 114912455614661)) (lf 17114783927)) (node (node (lf 86321394720901) (lf 8264916051025648255006) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959783715651726) (lf 1130538757407031332) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804116164807) (lf 792724804888477732) (lf 135804116164807) (lf 135804116164807)) (lf 3522845)) (node (node (lf 46732801155093) (lf 105564659515436) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 114358336749576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038111) (lf 129754184122456) (lf 14967038111) (lf 14967038111)) (lf 3490145)) (node (node (lf 48929945346057) (lf 139650057355316) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292335) (lf 891809492772634638) (lf 12819292335) (lf 12819292335)) (lf 15906726091) (lf 6420241635954756255760))) (node (node (node (lf 10134560903) (lf 6641539521041959993372) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 1130512367651176462) (lf 11745452171) (lf 11745452171)) (node (lf 181426532737034) (lf 13960085584) (lf 181426532737034) (lf 181426532737034)) (lf 2089087)) (node (node (lf 96216999387275) (lf 9371756724247253647390) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 138004548419692) (lf 12282405043) (lf 12282405043)) (node (lf 48934106505241) (lf 1098968476816965668) (lf 48934106505241) (lf 48934106505241)) (lf 3457325)) (node (node (lf 99516339626117) (lf 8265105209906579554348) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 7231871349203642138632) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 7674737355146901635140) (lf 1925351) (lf 1925351)) (lf 3277173)) (node (node (lf 253979) (lf 123157516910646) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 8707601874500905631764) (lf 1613893) (lf 1613893)) (lf 7449960495) (lf 7084360451406527102992))) (node (node (node (lf 79791760533807327459983364) (lf 95667980976156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 1130511268676403222) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 114362363281476) (lf 5839167571) (lf 5839167571)) (lf 3260675)) (node (node (lf 44531361882121) (lf 117658348077086) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 1130533261996294212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056413) (lf 891803990382542886) (lf 2056413) (lf 2056413)) (lf 3506497)) (node (node (lf 30238650327047) (lf 9371810776238875213870) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575925) (lf 1098953083654176776) (lf 4362575925) (lf 4362575925)) (node (lf 16443613413) (lf 8707908146763358076998) (lf 16443613413) (lf 16443613413)) (lf 3383707)) (node (node (lf 10551960965571011592206) (lf 1638472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1468229558448218118) (lf 11812388886) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 202317522337872) (lf 109960827043856)))) (node (node (node (node (lf 1409359877) (lf 7822131139562495524888) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 891795195497594902) (lf 48933166964745) (lf 48933166964745)) (lf 2023543)) (node (node (lf 13624270987) (lf 117658213859356) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 15973179502) (lf 105015240155303) (lf 105015240155303)) (node (lf 990909030104334484) (lf 15570108504) (lf 990909030104334484) (lf 990909030104334484)) (lf 3490065)) (node (node (lf 10134659219) (lf 98967589650476) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 639585919782993928) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803997) (lf 1062957276011003972) (lf 14832803997) (lf 14832803997)) (lf 3490135)) (node (node (lf 118209782145159) (lf 105565196386356) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 11812306956) (lf 4362592287) (lf 4362592287)) (lf 16577781959) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (node (lf 7046897703) (lf 1130533257969762312) (lf 7046897703) (lf 7046897703)) (node (lf 114912455614601) (lf 11812519974) (lf 114912455614601) (lf 114912455614601)) (lf 140204310192311)) (node (node (lf 702640716170477700) (lf 95668115193886) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318524526737) (lf 1130512369261789222) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804116066455) (lf 747687704002871332) (lf 135804116066455) (lf 135804116066455)) (lf 3490079)) (node (node (lf 86321931657363) (lf 7822320301741961707564) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 130851011411976) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401457348696) (lf 1071986465498316908) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195235)) (node (node (lf 48932092846101) (lf 139650057355316) (lf 48932092846101) (lf 48932092846101)) (node (lf 17114325167) (lf 82473304375316) (lf 17114325167) (lf 17114325167)) (lf 1941613) (lf 94567664025616))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 96766955577364) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 15973351534) (lf 6510223433) (lf 6510223433)) (lf 17114783983)) (node (node (lf 96217938911371) (lf 9371765731446508404766) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 138001863180344) (lf 16308953267) (lf 16308953267)) (node (lf 53332287234073) (lf 891802892078989348) (lf 53332287234073) (lf 53332287234073)) (lf 3391797)) (node (node (lf 6641530511650192507012) (lf 98967723868206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056381) (lf 8707610875103090622472) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 8781541999571487998020) (lf 1876069) (lf 1876069)) (lf 3277175)) (node (node (lf 1269899) (lf 109964048269376) (lf 1269899) (lf 1269899)) (node (lf 11953940565910847266820) (lf 936845489449074708) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 140203773452463) (lf 9371756716550672252944))) (node (node (node (lf 84122371432581) (lf 6715425576528734748700) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577741) (lf 1130534358420930582) (lf 130304007577741) (lf 130304007577741)) (node (lf 16309215443) (lf 130855037943876) (lf 16309215443) (lf 16309215443)) (lf 3350935)) (node (node (lf 97316511015053) (lf 123155906297886) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702322573477) (lf 1130531063107223622) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056415) (lf 1098969576328593446) (lf 2056415) (lf 2056415)) (lf 3195205)) (node (node (lf 84023517546408279781031942) (lf 9371846805035894243374) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074925) (lf 8560172030501967134728) (lf 4094074925) (lf 4094074925)) (node (lf 16443547813) (lf 1062977062656868440) (lf 16443547813) (lf 16443547813)) (lf 3506559)) (node (node (lf 105014031999119) (lf 117661166649416) (lf 105014031999119) (lf 105014031999119)) (node (lf 118210990497927) (lf 10067050518) (lf 118210990497927) (lf 118210990497927)) (lf 16443662515) (lf 1179664))))) (node (node (node (node (node (lf 155653) (lf 123154966773776) (lf 155653) (lf 155653)) (node (lf 8191210140077751713934) (lf 1753174) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575462789254) (lf 6125057705276382412822) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2007157)) (node (node (lf 7379382255801213173892) (lf 100066027552796) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 2056368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610181) (lf 127556637229126) (lf 64327403610181) (lf 64327403610181)) (lf 3547567)) (node (node (lf 114908697043081) (lf 9371909846634584522782) (lf 114908697043081) (lf 114908697043081)) (node (lf 846776247694688404) (lf 138004547862616) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056395) (lf 9003056034351061729318) (lf 2056395) (lf 2056395)) (lf 3162439)) (node (node (lf 100615985504407) (lf 116559910174766) (lf 100615985504407) (lf 100615985504407)) (node (lf 499741) (lf 8560181037701221892104) (lf 499741) (lf 499741)) (lf 7449927751) (lf 6641512492847125954576))) (node (node (node (lf 4630683653) (lf 6641611576436974796824) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 10402988040) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 11812503588) (lf 57730333745221) (lf 57730333745221)) (lf 69826975031351)) (node (node (lf 24740957921293) (lf 9371900838335818137628) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 138000521789476) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254343) (lf 129757942218856) (lf 65426915254343) (lf 65426915254343)) (lf 3277079)) (node (node (lf 14161436819) (lf 100067101294636) (lf 14161436819) (lf 14161436819)) (node (lf 105015642742935) (lf 8707538817509052563464) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604055) (lf 1071965574777389126) (lf 8523604055) (lf 8523604055)) (lf 3391835)) (node (node (lf 7896026205551489900678) (lf 109963242962996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243487) (lf 82472901722126) (lf 4228243487) (lf 4228243487)) (lf 15638257865) (lf 6715326490739862650896))) (node (node (node (lf 1543626759) (lf 1245208) (lf 1543626759) (lf 1543626759)) (node (lf 7046897673) (lf 16845471756) (lf 7046897673) (lf 7046897673)) (node (lf 128107132035209) (lf 127554489745446) (lf 128107132035209) (lf 128107132035209)) (lf 16510779624)) (node (node (lf 1171471) (lf 6715425577628246376478) (lf 1171471) (lf 1171471)) (node (lf 864788446912544912) (lf 1130537658029604902) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553853078) (lf 1044931881579905060) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326245)) (node (node (lf 117110136283283) (lf 123156845821996) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543129) (lf 7231862342004387381256) (lf 4362543129) (lf 4362543129)) (node (lf 15101305041) (lf 1098987168514752568) (lf 15101305041) (lf 15101305041)) (lf 3285391)) (node (node (lf 84122707067016) (lf 9371810780636921724982) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047702584) (lf 114359142055956) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693613) (lf 7084333429808762830864))) (node (node (node (lf 7305658333200028598407) (lf 7084324429206577840156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532857727317475340) (lf 1130533258775068692) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15034097864) (lf 720952) (lf 15034097864) (lf 15034097864)) (lf 1843393)) (node (node (lf 783713206245908618) (lf 8265006123018195828766) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 29140480991253) (lf 138004682096696) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210304249880) (lf 96768163774502) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3391803)) (node (node (lf 7822230220957885309060) (lf 100067235512366) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466539) (lf 96766150770696) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 1062957271447437380) (lf 7852564549) (lf 7852564549)) (lf 3391869)) (node (node (lf 103914386137229) (lf 139650862661696) (lf 103914386137229) (lf 103914386137229)) (node (lf 116561655931012) (lf 1062930883168108564) (lf 116561655931012) (lf 116561655931012)) (lf 139654017630382) (lf 9371765723749927010320)))) (node (node (node (node (lf 1138821) (lf 9371954874934276915216) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 123159530176596) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 747680005273993238) (lf 48933166964805) (lf 48933166964805)) (lf 13724904574675183108148)) (node (node (lf 900803498022609028) (lf 105563585773596) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142112669538808283150) (lf 13959913552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400632852) (lf 135253218738246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326217)) (node (node (lf 936828446616682632) (lf 95669054717996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857884217955877012) (lf 1130537662458789992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794717) (lf 127555160834104) (lf 794717) (lf 794717)) (lf 3342663)) (node (node (lf 118209782161559) (lf 9371900848231422787630) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 8560226073697495678984) (lf 12685058221) (lf 12685058221)) (lf 16040927463) (lf 7895891089861657165840))) (node (node (node (lf 11074084997) (lf 95667712540696) (lf 11074084997) (lf 11074084997)) (node (lf 126455515504774) (lf 138000521560072) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933703852041) (lf 114360215797796) (lf 48933703852041) (lf 48933703852041)) (lf 16577880247)) (node (node (lf 86321394720907) (lf 94568603549726) (lf 86321394720907) (lf 86321394720907)) (node (lf 7010555477762724118670) (lf 137999715860516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426780905495) (lf 135255768875116) (lf 65426780905495) (lf 65426780905495)) (lf 3391773)) (node (node (lf 46731190509587) (lf 9371765739143089799212) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220161174) (lf 9127264264) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17114603743) (lf 1071971072335528016) (lf 17114603743) (lf 17114603743)) (lf 3408225)) (node (node (lf 31337759301653) (lf 1474612) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575599) (lf 130851414065166) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 7822131135164449013776))) (node (node (node (lf 4764917767) (lf 123155503644696) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 10403037198) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747592) (lf 1441848) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 208914994790460)) (node (node (lf 25840603750411) (lf 7822230222052832739358) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 138002669371472) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 90165859516452) (lf 48934106603545) (lf 48934106603545)) (lf 3309867)) (node (node (lf 99516071190661) (lf 123156845821996) (lf 99516071190661) (lf 99516071190661)) (node (lf 516139) (lf 9002749773083725561864) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 134148203937848) (lf 1892581) (lf 1892581)) (lf 3482023)) (node (node (lf 10268885128) (lf 139650191573046) (lf 10268885128) (lf 10268885128)) (node (lf 175926223011896) (lf 134150351650836) (lf 175926223011896) (lf 175926223011896)) (lf 15906668716) (lf 8264925050528321617936))) (node (node (node (lf 40133852274697) (lf 9371720694350722990108) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 1130493676490096662) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329702032) (lf 16375513144) (lf 123159329702032) (lf 123159329702032)) (lf 3195139)) (node (node (lf 9346855575561) (lf 7822320294045380313118) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 1130517868833275972) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 1044931881714122790) (lf 1827037) (lf 1827037)) (lf 3375425)) (node (node (lf 47832447000599) (lf 105564793733166) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056347) (lf 74772696727560) (lf 2056347) (lf 2056347)) (node (lf 16443580645) (lf 8560226107782356140102) (lf 16443580645) (lf 16443580645)) (lf 3506557)) (node (node (lf 990895282651873420) (lf 139650862661696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630279) (lf 1062930883168370708) (lf 1630279) (lf 1630279)) (lf 7315726417) (lf 7822284257551779889168)))) (node (node (node (node (lf 1204363) (lf 6641539518842936737816) (lf 1204363) (lf 1204363)) (node (lf 125356406571173) (lf 117661971955796) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729796874311) (lf 1107982275423682582) (lf 57729796874311) (lf 57729796874311)) (lf 16443547829)) (node (node (lf 9597722763) (lf 109961632350236) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 16846225512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134705007206597) (lf 130855843250256) (lf 134705007206597) (lf 134705007206597)) (lf 3244303)) (node (node (lf 1204243) (lf 6715425585324827770924) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 76974940848136) (lf 65424767508519) (lf 65424767508519)) (node (lf 761885) (lf 936856486444400708) (lf 761885) (lf 761885)) (lf 3424597)) (node (node (lf 100615985488007) (lf 7896026217641687826484) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 8707908112678497615880) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 6641530507245635469328))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 1130517864806744072) (lf 2617548809) (lf 2617548809)) (node (lf 128106595147973) (lf 130852890460196) (lf 128106595147973) (lf 128106595147973)) (lf 16577781975)) (node (node (lf 95117487743109) (lf 9371720695450234617886) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715618958) (lf 138000521805862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118211661586583) (lf 747687701855387684) (lf 118211661586583) (lf 118211661586583)) (lf 3359007)) (node (node (lf 46731190509573) (lf 7822284272944942678060) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558581) (lf 9127526408) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587295) (lf 130853695766616) (lf 17114587295) (lf 17114587295)) (lf 3514795)) (node (node (lf 48932092846103) (lf 116560312827956) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819292319) (lf 96766553423886) (lf 12819292319) (lf 12819292319)) (lf 16040943819) (lf 6641602564839673528336))) (node (node (node (lf 11208302727) (lf 6715326497336932417564) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 16845537300) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 1441880) (lf 15772246155) (lf 15772246155)) (lf 1720444884563640414)) (node (node (lf 87420906365063) (lf 7084369466302363254814) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 138004682637422) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 7305793448880598712356) (lf 53332287332425) (lf 53332287332425)) (lf 3359023)) (node (node (lf 117108525670533) (lf 9371909854331165917228) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548467) (lf 7305658325498614562824) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 891820484265033796) (lf 1990887) (lf 1990887)) (lf 3342709)) (node (node (lf 1286299) (lf 139650191573046) (lf 1286299) (lf 1286299)) (node (lf 1459221260487163973) (lf 7305658332095684329492) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 8523735087) (lf 98965710602256))) (node (node (node (lf 84122371432583) (lf 95667980976156) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577765) (lf 137998776336406) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151123) (lf 13154058308) (lf 5839151123) (lf 5839151123)) (lf 3285391)) (node (node (lf 1225023080250851340) (lf 139648580960286) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93091568025196665124454420) (lf 1130534361507938372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810587) (lf 91265371144230) (lf 1810587) (lf 1810587)) (lf 3522881)) (node (node (lf 47830836371463) (lf 109962840309806) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575917) (lf 7305793433487435923464) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 9003056051943247773766) (lf 15906676933) (lf 15906676933)) (lf 3408255)) (node (node (lf 10551960982613777399830) (lf 116561655005256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504451858438) (lf 10066788374) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 202317388120144) (lf 109960827043856)))) (node (node (node (node (lf 4630585349) (lf 6420241640352802766872) (lf 4630585349) (lf 4630585349)) (node (lf 3691372583) (lf 139653010145376) (lf 3691372583) (lf 3691372583)) (node (lf 57729259986953) (lf 8560181045397803286550) (lf 57729259986953) (lf 57729259986953)) (lf 69826975260759)) (node (node (lf 7453250302387237781643) (lf 139648446742556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 16846274670) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364884) (lf 15838576728) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3522833)) (node (node (lf 12013707411) (lf 7822230229749414133804) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 81372987424776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 1071964475265761348) (lf 1826911) (lf 1826911)) (lf 3211609)) (node (node (lf 6715326495144419672198) (lf 7822284277342989189172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523358271) (lf 114358605185036) (lf 8523358271) (lf 8523358271)) (lf 16577781927) (lf 7822122127965194256400))) (node (node (node (lf 1006706695) (lf 100065759117336) (lf 1006706695) (lf 1006706695)) (node (lf 7046750217) (lf 1130534357481406472) (lf 7046750217) (lf 7046750217)) (node (lf 128106595147913) (lf 11140530214) (lf 128106595147913) (lf 128106595147913)) (lf 9372058511608756486326)) (node (node (lf 774698310208405636) (lf 95668115193886) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751783057) (lf 137999850078246) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108007568553951430) (lf 8560036937906308562980) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522847)) (node (node (lf 99516071190675) (lf 7896107278036934131756) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655833) (lf 135249057988616) (lf 3825655833) (lf 3825655833)) (node (lf 1585320401457348688) (lf 891820483057057848) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3228003)) (node (node (lf 48932092846089) (lf 105565330604086) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114325151) (lf 90169885884436) (lf 17114325151) (lf 17114325151)) (lf 893035) (lf 94567664025616))) (node (node (node (lf 13355835527) (lf 7822131141761518780444) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 138000521658388) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 16510222454) (lf 53331750363153) (lf 53331750363153)) (lf 17114718399)) (node (node (lf 96217938911367) (lf 105563719991326) (lf 96217938911367) (lf 96217938911367)) (node (lf 1089971177462849682) (lf 138001997414456) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12691792317210438565960) (lf 8560181053094384680996) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3424565)) (node (node (lf 7822122132367603810436) (lf 98967723868206) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 9002758780282980319240) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 9002902928456405270596) (lf 7852597349) (lf 7852597349)) (lf 3449251)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (node (lf 1459221260487139332) (lf 882786895388934164) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 139654017663206) (lf 7084369458605781860368))) (node (node (node (lf 110510650499205) (lf 98966515908636) (lf 110510650499205) (lf 110510650499205)) (node (lf 6936768500368374268044) (lf 16845668388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 134153572876356) (lf 14430134419) (lf 14430134419)) (lf 3416479)) (node (node (lf 97316511015049) (lf 139648580960286) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322573461) (lf 1130533262130511942) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 882796792335859750) (lf 1826971) (lf 1826971)) (lf 3227973)) (node (node (lf 87421443301523) (lf 1425454) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074909) (lf 8707745983091911983112) (lf 4094074909) (lf 4094074909)) (lf 15369543845) (lf 3539327)) (node (node (lf 855771350710796430) (lf 139651399532616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023044231) (lf 127553416003606) (lf 127008023044231) (lf 127008023044231)) (lf 16577880275) (lf 116557896908816))))) (node (node (node (node (node (lf 155655) (lf 139647641436176) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 1835104) (lf 1351717) (lf 1351717)) (node (lf 126458200121478) (lf 738672806019235862) (lf 126458200121478) (lf 126458200121478)) (lf 7852679253)) (node (node (lf 900799099506311300) (lf 7822239228152575868956) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 2056248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 129755660517446) (lf 48933972254741) (lf 48933972254741)) (lf 3178761)) (node (node (lf 114910844559501) (lf 9371954882630858309662) (lf 114910844559501) (lf 114910844559501)) (node (lf 1098981675319574692) (lf 138004682096728) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956932425629850) (lf 107763951239224) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211591)) (node (node (lf 118208171548823) (lf 117659421818926) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 8707754990291166740488) (lf 12953559221) (lf 12953559221)) (lf 7986798663) (lf 7379382255796850196496))) (node (node (node (lf 4630814725) (lf 6715398552731947221016) (lf 4630814725) (lf 4630814725)) (node (lf 127005338427527) (lf 16845438984) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166948361) (lf 11006312484) (lf 48933166948361) (lf 48933166948361)) (lf 13798700558169410289718)) (node (node (lf 24740957888517) (lf 6715389548831227346974) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384971407) (lf 137999715598372) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106488855) (lf 130857453863016) (lf 48934106488855) (lf 48934106488855)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 100067101294636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 90169080578056) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 114361021169744) (lf 6376054815) (lf 6376054815)) (lf 3490139)) (node (node (lf 7896026205551422750854) (lf 7822320306140008218676) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341871) (lf 90169483231246) (lf 8523341871) (lf 8523341871)) (lf 15638241481) (lf 7084261372214724771856))) (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (node (lf 1333122668064718884) (lf 1130512367516958732) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1044949476249747652) (lf 129753513033766) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2089211)) (node (node (lf 17043571204107) (lf 7379508364282998194206) (lf 17043571204107) (lf 17043571204107)) (node (lf 105564995960976) (lf 16845766712) (lf 105564995960976) (lf 105564995960976)) (node (lf 9076798001593970114710) (lf 1062946280089419812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326247)) (node (node (lf 86321931657349) (lf 139649520484396) (lf 86321931657349) (lf 86321931657349)) (node (lf 516157) (lf 738665111585325064) (lf 516157) (lf 516157)) (node (lf 123709958095056) (lf 114355115524152) (lf 123709958095056) (lf 123709958095056)) (lf 3375473)) (node (node (lf 84122707067016) (lf 1490998) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047702584) (lf 9932832788) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906717924) (lf 95667175669776))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059404) (lf 1130534358286712852) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 123159329702032) (lf 15570108472) (lf 123159329702032) (lf 123159329702032)) (lf 17047486656)) (node (node (lf 783713206245908614) (lf 9371810767442782191646) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987412517) (lf 138005084799032) (lf 64324987412517) (lf 64324987412517)) (node (lf 778333) (lf 882802295128490022) (lf 778333) (lf 778333)) (lf 3473723)) (node (node (lf 1237015) (lf 100067235512366) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 1044931879700856840) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 1071964470836396100) (lf 7852564517) (lf 7852564517)) (lf 3416479)) (node (node (lf 846763051944411276) (lf 116561118134336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125357748953220) (lf 8707745989688981749780) (lf 125357748953220) (lf 125357748953220)) (lf 7449976937) (lf 7379562399781945344016)))) (node (node (node (node (lf 1204357) (lf 6641530511643681980440) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 139652204838996) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 8560036930209727168534) (lf 57729259987013) (lf 57729259987013)) (lf 16443662549)) (node (node (lf 1138699) (lf 7822284264148849655836) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 16846028880) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704470319301) (lf 13959364688) (lf 134704470319301) (lf 134704470319301)) (lf 3178765)) (node (node (lf 936845489248256140) (lf 7822203208151649861676) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1098981675319459988) (lf 1130538761970434152) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321693) (lf 129754184122424) (lf 6510321693) (lf 6510321693)) (lf 3244363)) (node (node (lf 100615985488019) (lf 7084369478396991160372) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 1044909887320686600) (lf 12685058205) (lf 12685058205)) (lf 16577798375) (lf 5829873768000938803216))) (node (node (node (lf 13221568645) (lf 9371729699350954491928) (lf 13221568645) (lf 13221568645)) (node (lf 126456052375686) (lf 137997836550152) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729796874249) (lf 11006574628) (lf 57729796874249) (lf 57729796874249)) (lf 17114783975)) (node (node (lf 95117487743115) (lf 7822194193255813709854) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 1130531060825522212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103366625961301253300994070) (lf 135255903092846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3440925)) (node (node (lf 29139004497941) (lf 7379562415175108132908) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986125593821334) (lf 107761266884616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321375) (lf 1107999869354557520) (lf 15101321375) (lf 15101321375)) (lf 3440993)) (node (node (lf 48929945346069) (lf 116560312827956) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575583) (lf 135249460641806) (lf 12953575583) (lf 12953575583)) (lf 7315742763) (lf 8264852992934283558928))) (node (node (node (lf 4765048839) (lf 139648178307096) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 16845488142) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 13154779204) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 208914994659388)) (node (node (lf 9961448974183116652550) (lf 7896017198347805163550) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691405331) (lf 16845766744) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348809) (lf 1044925280483213348) (lf 53332287348809) (lf 53332287348809)) (lf 3375405)) (node (node (lf 117108257235077) (lf 139649520484396) (lf 117108257235077) (lf 117108257235077)) (node (lf 417835) (lf 792724803009429512) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 1099005860212703288) (lf 1925349) (lf 1925349)) (lf 3178869)) (node (node (lf 10268868744) (lf 116560447045686) (lf 10268868744) (lf 10268868744)) (node (lf 12953575601) (lf 135249863294996) (lf 12953575601) (lf 12953575601)) (lf 1957999) (lf 9371729694952907980816))) (node (node (node (lf 4899086345) (lf 6715398554930970476572) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577771) (lf 138000521674774) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329702032) (lf 16509747256) (lf 123159329702032) (lf 123159329702032)) (lf 3219847)) (node (node (lf 44531361898509) (lf 1294366) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 138001863344196) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 1107982276497424422) (lf 1810643) (lf 1810643)) (lf 3408193)) (node (node (lf 30238650327059) (lf 105564793733166) (lf 30238650327059) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 1044909887320424456) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241477) (lf 1044943972181147718) (lf 15638241477) (lf 15638241477)) (lf 3539325)) (node (node (lf 8117414155484147122316) (lf 7896161332227578953792) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468229559387750471) (lf 9003074038853966594068) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 202317522370664) (lf 8265006115321614434320)))) (node (node (node (node (lf 80273610948740) (lf 86871619387416) (lf 80273610948740) (lf 80273610948740)) (node (lf 125355869642884) (lf 123159530176596) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453641) (lf 1044917583901818902) (lf 44535120453641) (lf 44535120453641)) (lf 16443416757)) (node (node (lf 13624254603) (lf 109961632350236) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 15838961772) (lf 97318524510375) (lf 97318524510375)) (node (lf 134704470204565) (lf 134154378182736) (lf 134704470204565) (lf 134704470204565)) (lf 3408145)) (node (node (lf 1543675923) (lf 7084360466799689891884) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 78074452492296) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305045) (lf 107763951403076) (lf 15101305045) (lf 15101305045)) (lf 3359063)) (node (node (lf 118208171532423) (lf 9371765743541136310324) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592311) (lf 78074720927756) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 7084252365015470014480))) (node (node (node (lf 11074183301) (lf 7084369463003828371480) (lf 11074183301) (lf 11074183301)) (node (lf 7046750245) (lf 137997836812296) (lf 7046750245) (lf 7046750245)) (node (lf 110514274869385) (lf 134151425392676) (lf 110514274869385) (lf 110514274869385)) (lf 16577781943)) (node (node (lf 95118293082253) (lf 6715398556030482104350) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 137999849816102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068487) (lf 7231871364596804927524) (lf 135804653068487) (lf 135804653068487)) (lf 3408159)) (node (node (lf 46732801187861) (lf 7896071249239915102252) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 127552476479496) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 1062977067220303976) (lf 1843297) (lf 1843297)) (lf 3539297)) (node (node (lf 31337759285257) (lf 117659824472116) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325175) (lf 1044931880103510030) (lf 17114325175) (lf 17114325175)) (lf 16040943787) (lf 6715389541134645952528))) (node (node (node (lf 13355786375) (lf 7379409283991684235292) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 1130493676355878932) (lf 15771984011) (lf 15771984011)) (node (lf 15705137290) (lf 15570698344) (lf 15705137290) (lf 15705137290)) (lf 1720444884563509310)) (node (node (lf 96216999387271) (lf 100066161770526) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 138005085290612) (lf 16308936883) (lf 16308936883)) (node (lf 53332287332377) (lf 882795692824231972) (lf 53332287332377) (lf 53332287332377)) (lf 3457327)) (node (node (lf 117110136348821) (lf 6715425586424339398702) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 747672310840082440) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 8560181070686570725444) (lf 1990891) (lf 1990891)) (lf 3211639)) (node (node (lf 1302683) (lf 8265096208204882935862) (lf 1302683) (lf 1302683)) (node (lf 1459212463588810756) (lf 96766955814932) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 69826438324271) (lf 98965710602256))) (node (node (node (lf 110510650499207) (lf 7822203199355556839452) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915728511117) (lf 1130531059885998102) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 127556503011396) (lf 14430150867) (lf 14430150867)) (lf 3293443)) (node (node (lf 1225023080250851336) (lf 116558836432926) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93091568025198314593222676) (lf 1130517868967493702) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827027) (lf 1044926379994841126) (lf 1827027) (lf 1827027)) (lf 3547567)) (node (node (lf 47832447049751) (lf 109962840309806) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 7674728314962298044424) (lf 4362575901) (lf 4362575901)) (node (lf 15906676901) (lf 1044949469739286608) (lf 15906676901) (lf 15906676901)) (lf 3441023)) (node (node (lf 10551960982613777399822) (lf 139651399532616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1468229559387742214) (lf 108861718052886) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 7986913395) (lf 7822320286348798918672)))) (node (node (node (node (lf 1409392645) (lf 6641602569237720039448) (lf 1409392645) (lf 1409392645)) (node (lf 3154436103) (lf 9371909876321398472788) (lf 3154436103) (lf 3154436103)) (node (lf 48933703852101) (lf 936831191771381782) (lf 48933703852101) (lf 48933703852101)) (lf 69826975260727)) (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 16846323828) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098995421161226388) (lf 15972810840) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195157)) (node (node (lf 14161191059) (lf 8264952087519248678956) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 82472499068936) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 936857585956028486) (lf 6510338135) (lf 6510338135)) (lf 3277145)) (node (node (lf 7895918115861830975622) (lf 7896071253637961613364) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309039) (lf 129751768203276) (lf 4228309039) (lf 4228309039)) (lf 15503777959) (lf 9371648630159615164432))) (node (node (node (lf 1543577607) (lf 105563317338136) (lf 1543577607) (lf 1543577607)) (node (lf 3825508361) (lf 1130537656016338952) (lf 3825508361) (lf 3825508361)) (node (lf 128107132035269) (lf 108862791794726) (lf 128107132035269) (lf 128107132035269)) (lf 2023669)) (node (node (lf 774704907479523466) (lf 7822203200455068467230) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106114751766673) (lf 1130531060959739942) (lf 106114751766673) (lf 106114751766673)) (node (lf 999917328870719638) (lf 8707610890496253411364) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195173)) (node (node (lf 117108257235091) (lf 1409068) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543157) (lf 6125057697579801018376) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457315920) (lf 1098986069003108408) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260771)) (node (node (lf 10330573028832560988168) (lf 105565330604086) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9371810785588483047582) (lf 11812372500) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7315742765) (lf 7822194185559232315408))) (node (node (node (lf 11208417415) (lf 9371657643955939688476) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 137998641856532) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 13153894456) (lf 5436416017) (lf 5436416017)) (lf 9408965512754617893054)) (node (node (lf 6420178585566483398790) (lf 105563719991326) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 16845045816) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 1044925280483475492) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3359031)) (node (node (lf 7822230220957885309074) (lf 9371756733043346669614) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564843) (lf 96766150508552) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 936856480538820676) (lf 7047258181) (lf 7047258181)) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 1572928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 891794094777892884) (lf 125908377215173) (lf 125908377215173)) (lf 1144045712696983726) (lf 100065222246416))) (node (node (node (lf 110511187370117) (lf 9371756723147742019612) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 16845684774) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1089988771796639890) (lf 135253084520516) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3449251)) (node (node (lf 114908697059465) (lf 7896161313535881281566) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996881045) (lf 1130534361642156102) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 891803991590617126) (lf 1728715) (lf 1728715)) (lf 3260741)) (node (node (lf 100615582834835) (lf 116559910174766) (lf 100615582834835) (lf 100615582834835)) (node (lf 499765) (lf 8781532959386884407304) (lf 499765) (lf 499765)) (lf 1892455) (lf 5756068777307456864272)) (node (node (lf 999886538786652302) (lf 7896161336625625464904) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 126458200129735) (lf 129752439291926) (lf 126458200129735) (lf 126458200129735)) (lf 16577880243) (lf 139647641436176))))))
set_option maxRecDepth 524288 in
private def p26050 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38ba39dc5830b5a189c39d87569d93005407446e38ee61b8c1a84ec79d763aba346c68d00e5377e2b58dde8d1b1a34375870d07e13b162ab85e09d8700ac0424ec18b2210f42014ebf8c720cba390c1c3011112860158082893f127c27784a08d4f1a9c37587209d7b18e426143f385160fcc75dc0cf0d2a1c2275cc51b03d13ade2a785e09d6b0d9415646a3804a121c08b83db02f21be43af86a29d6700d41f346fb8df6121c3b0871d09c93ac614e8e20896712cc2834eaf8b0a0fca756c18d03993aae0218e9c9d5310d42d4473b8ec21cec2a54ea78b621782752c65b01cd3a8e35686b69d4309541b74e9f803a131274ec587094a0fd274dc29f1c413a661de8535040109de13b826d06dd13162b2848507b5130e26184f7098938060318e009d2f11dc2604e95890e0f6a198c05301110cbe197835d06613a4e01480f91a591a563ac86949d23002c0cf46a58e8a1a92187c05d08050c2e187835506153a3e28b8e8d8a56151a6f6c0631bd93a2e0c3853309813a260a5851b09393a1e1bc8383122d2f060148083002202f20d2c1a5178206e463241a5836e06f45e341a1834a004c0d04e859d0a3a1c618823f18cd3a1e1218245184d3a1659b8b2d04822c9a741c03304253a061cd85231c7d20de1a18337067e20da73fce7f178e31940d68bfa9cff39fc5e081b5177539fe0dd81af17e939f608d815a8b9b145c2a345cb8b9a153c2e54e7b8ed61b4e3a686d285270924149420386b20d4c29782029cf30ecc1944e778236067a73ac54d0a9e177a6d0cda1052539ce08d81609ce3055c1844e6f812a038a696c095017934ae6958d2d0bce34a2732c1431cc939b62ce823089630eb42584e6b8a2e0faa734c77d0dd30d4437b86e88dc31d743704e678af20fac28d84970795399628d83ca83db07540f64e638a5e151a3a8c7070ec21d42730c09501c1397e32d85dc9cbb093c00b4e5b875a0f4272cc58b07e5395e02783f48ea71d143a94e5585a60dba729c03902b939462cc85588e0b1c143af86869c9f004c00a80e094d32b9c1748a688e2b1d7438a4e4d8ab219242fe85068d871b0c105476587320f1233ec7650cfa1cb429d4e4b86f21932724c75f0e09391e6128c57046e30ea2fcc6490bf139162af842107b1390e2f0824d06dd17e62fc85069c83046c0ae40c3830e14cc10240bf817e003406145e5876a179271fce350a7538f60e983a102d207d271dc3990e3d38e61bc850d0a3e38de29e8e3587921ae639987350de508060eb82008963093415c82b282cb12c433f86b882bf074429d848903c102360af800f02c9022e046800b011519be01c83e48cdb0024337866c9c6716d422b4e31812e02f2714c0611c5138be29e8e2d8cb238ae6c5872a9b9b0ae46e646a98eba1aa2714c4bb1be5389e1dd865e9c4b15bc1f14e238ae216a224ac59f0459123e24784950a0d38862c9822c9c3f0b6c1b74e1d8c2e191270dc4391c3316442024e1785a60caa70ac03902c11c7e1bc83c88ceb19d438f84e08cbf191c32f469f8076005a003c4351c1d000600380010d3d384e2be803b07cd1a7e09c869f09c11afe3b086be9c2310e4707c5910805210624388408d8b04741b7467b8cf61b1204ec1db0139383614d829706dd382e3a2871e9c13026c0704e078b2e1af62cf82ae85f70bec2bd85fb0c311a1635e853d0d0a1cda6fcc015034d1ad66fc86b49c0b173c1594e038c8e08c42cc859d0cbd38062cf84029bff16741174dfd82360672358c5190d6137ee1c881ea9bf31dcc3954df782aa050c00b4df5827e053c00b41eb8a3607aa6f9c59b080d1c6e38d853c9be3167c2034de38b3e08c2349c7590d251c060ea87008d431d14350469f9bc61a7a6f7c7610df537b62cf822e8e2f1dcc38b4deb8d5a1cb2368c7670da11c6e6ca872c8e331cd438d467f8cfe1c62380c38b03d91b0e38087290d8537a61c48dc69bcf13846f2c6fb1bc71d8438e4de183ae076c0704ddf8b6217222f8c7710be1377636e875d0ed1376e12682ae9bb315542ab85dc9baf15342a785dc9bab1a5c3b64dd3813e16ec6e34dd18eca170c33e87490be91dc63b887730e8d1d2e6dd85c30ed617c4340c6810e9536ee1c08dba9b9f362c3b14dcd87120f426e5c3331b930d9415b4dc7849a0a0a6d4c3971b51371637786ad8ece1ab234dcdb307891a0e341869a9b87037410146db8ece1b6a6e0c473096136fe0948605093936f62e182669b7714542e186509b730b4c6dbc24d071a0dba6dac1d10a2a07826d9cd950ddd36c61c78149079536be1c68dad858e0a0a6d5c1ed03d20e3c0b04da9859a0c726d3c5150c9d36960a881ce8bcb075c0c282008bc715e41f440e78bc6154c2f240e581ca00440734da38efa1ce61e286f58d0a1bd2335c66b0e72152a6d0cd9d0cb1367e0c481cc9b3b1de436bc74d0dad1b563b986d49b37046c00b4d9983ae080a6cbc477093936563b387649b27074c1cd83c903ee36463768d8f8ee61ad26c6c77b0d771cd435d4d8b8ee61dc26c4c09f0505361e1c383d09b0b0e3413f4d83879236063b887730dd91ac61c881ec8d2f1a0c35843cd83a202940f180f581ea1ab43b3869683d707540a581ea879707540f54347879a0d1c1e54d7f83a2143c1bb81e08a83074c291839b03e914fe2a084e70a7d35f619d83970795) (q (ReplayFast.packedGroup 6 0x3d4e01d83e89ea315bc21f8eb29e9f00ec79145e38072178a79fc56f1e7d3d360308e0e9e8716447a14f4b8ad20f627a4c43f0b513d1e2c885a89e8b0b4c1964f4388720c3a7a0c05f1e453cfe21a83e6803300640768f3d807a3abc382c70500e519a6334868f01553cee2058e589e7315ec10c4f3785a60ecc1964f3589da1302799c38d1b8d3cc60c081269e5f00b402a8f229e5b15c410b4f2b89ee151a794c05301053c9e30b849e9e4b070c0414f238b2615c4117822d043236e410b4f218afa086278cc38907a23c5e1af82829db711142d44ed5805e11040434dab8afa085a6d4c273042d336638484a70ceb19d438546a7822e024400f86a70e1130de0168212986b19e438683f6985301540414bbd80ae10f40434ba780ae3b025ccc02f0886021a3a2c051010508c6154859904611d0608d8ee91ced1cce15487448e470ed41964709809a3b52001c003174d1a562538c068c4f14ec372872c8b0f0b4c18245498b3a08b212ac2550ab10f4e30b861507d5000e0018c2e819f125c1f54003800630dc1f6874118522e6461680550812309466c874d0e6630d40d48eaf0e1636a47058bbd03863b6c23084e280071d045cc8c3707da30a41e9844700aa164c1178311045a0a2420480030c8230e2001c0490b0e3a7425287070e121c2c6f786950e46033c31380030a920f62614cdab0e8230a42218c309b572e6402a8c2d0bd636aa6f8c5530b8d36ae61a874d184930de6158b9900aa37c25cccb9918492fc602b808297332e9c6118f171e4230bc6168741008e102472c870b1c163c8c61b87070d2237bc21e8bf11e3201f40818b991b56024401180a90cda0f5c0ee8115090205725f8ccd90e66014c5f88edb08c2138c0da8c269e331d047918c37087a3c645f88edb184e06d43c64c37881230bc72c870b1c161c1c6f78c369b531c1c6f780251b5130de0d48f2503862fc425384e1090a30da792cbbd004a131461bc643186d36ae5de8dab17313c8e2218c289e33014c78c4f218e823c5c21e8c2a9e3f0edc1b74f1d8d5a35fa78dc35703d93c5e78b8c229e33020c007819f03460ed46cc88030f1214bc26888049e2f30c411d8c268df71bec37b4f158b2e101a789c51709353c4637c8e491cb13c3e1de8f0d8a6a3662785c145024d39160118e449e1315941ed4ef79dee033a783c02f1e0b15bc1f34f0387160f2a780c3af03f93bfe16a81269dfb261c0bb89669df701540434ef985b2049a77bc6950ce13bae27c854693f701543a647438a5e07fa3a0ceb70e821d0c4fd8edb985630bc2538bf08bc7125c2f14eb780ae100266bc0571c311d063a0805719ad372e29a82048e831d0470c8cd799ae30b23a0cc2d1b96015c3a04dcb985a10043a04dc38766372a3a1c74313e533562b585a88e87014c66a8e191b8600bc3a18c2c99ab370c616802f19aa27ca66ccba701de2e6266ac0530802336466e842119a9370e6138c2d1b86014c2008c2f174e335c615804913f6129461c858f010e37fc0758c231cb21c24612869502062e6404880cf05120a2c61a8eb70e51370e02984010e8230bc6158c3113f6129411d8c391bfe308a66cc415081633626dec301093136ae00f8da9890e0f5a66dc57507cd335e617841318551dce2c685a90cc2375a3b3c0ad002d1d866ca8dba8ebf0ed43aec52f1b311d6e28c838f03d91d6628c81e88e831d0466d841519bd1d3614f87458b3208b23a1c74319b6102c66b4743883e104c66a46a18d4200223a0c42b0826337239fc59f08091a8e0d786a282bf143c0af473d83aa36aa1e6c38107991cd61c18dbc8e6700a477547298b1a16a20f0c1d103c107de0e981f683c707440f141df83a2077a393c3351b5107e60e981f883eb074c0fa41f383a607ca392c3b91b851bde2128eda8d671bdc359469d8dee1a72373c7350dcd1bae39a87328cf31bac33c46cd8e521b3233bc7290ced1b263a686c88d331d3434c46dd8eba1b72372c7670dc91b2e3b386ca89d71dcc27546df8ee61b7a168c74505a11c8e3a2875a8db31d6436c46738eb219ca348c7610d2119a63af86688a971d0c2a547138e82152a388c73f0a951c3e39e854a89d71c8c27546e78e4e13aa372c72509d5114e38984528db31c3c22946cd8e22114a1a8c6e706a11b2e372835085a31b64168424b8d9a092a339c6cb0495002633980088ce319c400446698cd2002233bc677001119e633c80089d73075475c4ef58b2e0ffa757c0491d5d3bce28c8e629d57106c7554e59809e3962061c1d7018537361d68dcc9de3164c71146b183aa1ac2093c1d9024d180e324860283cf07540f341e983aa07a20f7c1d503dd16e632585b883ff075c0ff420583ae08120fec1d703f9369e1c28da69bff017c6ff4ecd8b363b32758c05b1d61378e0318de29ddf0d941af832a9ddb05f400b4eeb8206020a774c0d1002d3b9e17e836e850f015414e822c85030a041ab82869dcb015c2034edb804a3b6a771c0571dc3165c2014edf8aea3aca6dcc3b31b711b1e37586c69dbb14c47134dff864e37fa353c66d0e0d05e635381789db7157c74a4ed99b8a0f0a76bc0631be139b602f83271cd93b5625383f49da7025c2834ed180ba101a72fc5b11cbd3b3e2d98506896f16c42e344b3896e12ca766c06109761012765c5911c5f015c20147578a42) (ReplayFast.packedGroup 6 0x7da857d08f061942b61b782510ab142ae1008d9900b2038a854c01503453b962278ee5088d429e02a8228a14b14d41de865ea14704a4302849ea143149c0fb509f876a0dba84ec1670391426e12885b89b5300cc6d44f93871e3e4a84cc177212f149c0fa509582a2127a801cdbb0a2a37548015093868a0d1a848c5590c6e0894195508f86ca0a12846c2f90509422e1408285049a0b1a31bc62d0c6e1562391c2d30e4540ee1c783ca9f430e147d04fd7a0e63f5a810c44520412106213884086c340ec1b04ec780923b1a37dc4250df539c630b8e709fa70e9c7e950618a3e41827f9c3b71fe53ffe23b8ffe9f3b14a47ce4f9986fa3e627a4c56f1e913d2e0108f4a9d2b009474a507b8a5241ea7c7c3a31f1d416e1c2905aa0b3015c82c5089804e3d2a7ecc5111fb13a7e2138e9e9e13009478444b98b2e12e27b9c0531ee53e0e1c88f829f27146c7c95087875e1d72392c1d70e4942161c581ea819f15e40674dab807636aa783c4431e0d1cfe031873ea1030ea46c78d8b2101420e1d7900ea10314a483d81f50c36059c260507f82aa07ba738c2d31ce141f637a8e3aa0f70ea432b4faf870a14543568d9503c23ebc6d350798a2204c41c281e09f1f14947c7507786ea0f0a83ac51320053f161c88fc4a0e702dc7f65071876a0b4c0c2906f8c660cb2836c51f0a1e14ea0b2c16503e941ae19c8346a0d30e3c0f541398122007c09c50678a4e05ac0fa44b18a4614f43ab872b0b9e363c25880c503ed419629d90639c56195a830c4c91b81417e27684f71f8f185c7e3505d830a0ed41944fa9855e0acc04a8fa8a0b714540f14dcb877a372a82cc43b2071033e01c80cea0af110c765505580a6046c0e181a2a077017481d4a4d8b2e1772521ca4301da2932829c00b0805414629b8666a09f0164074504d8b26102466a4841837221023bfc77f0f0a04c43ca477f826e04cc3bf504b8866384a38dc71b0ca1412601d8feaa08f09d42e5504580620432821c18d0391410622380869dfb0a2c77e88bca07f00b47f5503d887a12f27a3c56b1e8d3fae13a8feaa07704046f05039820a40de0148086a06b07640ed8063002d40ce15180e4a06314a40fb502f801603a2816c515070a1942815cd91078d0fce02483f2892b018c24a46a18da61bc209cc6a1027140a62ba802f08820f9a813c5b10ad6171a336c59319a90f5e6f7866d025a0f5a754c5911d511af62c685dc86c30da41b081db03ae03a435e830e9cbf165472f5025807239f2811c5b11ca140862c985a8a03f15bc2d443498a460d2280ec39b078d19d625286751d39406e2ba857309313c9e32585b50a0d05660ac8f26a03306440cb8016a02f0ed429981990401405622784490b22101a809c3b5030a07f2808c533030e07fa807c533030e0802806c3b5032a07f2805c50f200637ac29d50098a1e400c803cdeb0a791a7634e8736a00b13fc27c84c0869307dc134c6b50a750996134834904c9400e1c080a503c537762d9845685ef377417b42f58aae186215ac34f05e90ac615a835f056140060a58eb89fdb0e3c7f64ff38c763fca7ffc14b09353ff60c581cc9ff714646d84ff99b02195a115c59d04553fde02d8228851f092410e828e891b12343b44ff58baa3fc27f9c18d06593fc61d485290cb13fbe1d682bd07a13fb60a481e69fd715dc10b4fe98a2a170c7f186509f5f04a47d74fe1875a3f827b2c2491ec917f62fe847e9c0b031470246cf8dc61b3c1314fe780be08a27f2c21d05193f8e12487630ed61b543698681051e098c11b85ee9fc30af46c342678492099a38ac60b1f2d123638a848c9fbf088c73c4fdd873a195a7edc33f0ec93f661bf860b0c9d3f5e1c880b703ce04ec0a38f8309e201d400b8e5d1f6e03f404e4fd1816a3f427eac33f07893f4e2ea86589fa302bc00b4fcf85a60c227e6c61b02ce0cba7e5c3c51f9336cc3284fc782a212727e2c5190d620f2c01880b10276005a7cbc37f1f2e193a7e1c51907953eee1c88fba9f8314b42a34fbf88f2049a7dec23519d93eee28c8f829f6f02dc0f38fb705053ee67da827c9f6f09f40a38fb58aee08627d9c3850a2a16ec3284fb188ee12fa7d7c60506110c6e10e831a9f5b02dc0f34fab82a20c227d4c05b002d17c62ea85f09efb15447be4fa78eda1bac29c45f18be219627d2c3ab07a13e8e29785e49f43170c6dd8f9f9cf6098a1a8c2cd043a0d4436b828e9f1b0ee47c64f9d8752195c6c681f69f37166c1ff4f99825e07827cbcddd05e53e561af827e9f27055c1e54f919b9e193a7c7c6250cad3e3606c875c9f17375c3944f898b2608aa38cc7190ef53e1e2cd8e2e9f0b115c2834f83816e07b27c0c27d04a2171a7bfc03919b53df62ab85c69ef700dc1094f7982ce186c19642158ae208527bbc51903d93dd603084009ee7070c73b4f718376121c0128de707b53dbe2b88f6d805a085a7b5ccd7087a06340444cd7887a335a6cdc0591b353da608e82dc8463016c1184ec980b23b240d34f6780ba3b82784c48b1e111cce02d87329ecb1b8c36782669d8b15547624f638066085a7b0c57b04293d7e1e7836e9d5315bc7544f538afa3d4a7aec5331b3117ee2fd82dc9eb708b46dc822e9eb300dc2bd830304313d5e01a83e4897312e42034f558afa00ec1f545b7812e38ca12cc5b704b1))) (q (q (ReplayFast.packedGroup 6 0x476e7ec8a16a0ff146c1c880b920fd42c61d390b0869b0ecc1a6425d86f6097417582e123b547f61048c24a0bb417414e901286a31754124835085e70dcc179491f86e60dd448f51fb86e60f228fccb6516ce10645b14e4d8b3639328fbc24906f61b2a8facdd7096d42de1a090b71f31471e19a902a9b6b471c6da51f389ce07828f8c0150026038a8f7c6311d2d47b62dd82808d5f0df409786af1f3147ae31d8e96a3d300c40ad51e78c0211f416e512f875244ba8cec39d2339479621d80848c27126c24e861307cd02ee00a800f01753e5e305851102663e5a6eac5131baa3f628f1c3411db23e6239cd1cb0e7147861d783d0a3bf00a405d51dd85b20cb2895c3b722550b962c8855883330ed40cc426185ca09828e5c38523950a9e1b78259854e09628edc6e90ede19325a8d013030a2d4482e51d984fa15dc70251d78ae208628eac2971ddd38160168218869b363c6c58f7906ca381214ac24d1ba61dd435b8e0485230a541a68290a3a718e40c691d19d7e125426151cf8ae20a028e6c5e90ca1472e3568d951b6a0bb46d351c98c26183c88951c785de369a289c37d0a2604dc0f04dd3870a14543568d951ba538161d48e04a38b00ac0ad5099874242626e9d05b1ba619428e1c03b1e411abe35786dd05e1470602880e2a37f003c0098082a37b184c2ac51bb887612fa8a9d15318cd46e60788b2aa2ff45fc37651b786ea098a8a0d1b1228202f28dac00b02b946ce15982af00b639828d8c011001602f28d7c529075207d28d6c0291df540c61d49030a3530ee48d451ab871e46928d4d16101ba014c0fe51a79d26073a8cad195005a0c128d2c1491ec63fb2897c3c71b2244ba1e1c3970785468e2b8856d061546862e780c5056108460a982110615467e02f82b0a33b368c32c519b8d0217ba8ccc3830b861cd48cbce7b0c9946561829185042d17262bb85c8a3270b4c30a861121213a863258ea0832b06540c78016a323463c02f82aca1671924859518f85660ab48c6c599045d462e1de90e8a313002c0714259813209628c3c375079144ce1da913282af185c28d81569ec746147b183049ef314a41d48d8f1b163de28c2c3050af60c228c1c5cb18b1427e169909e82cb149c266816482af055c6cb5181805605728bfcd8b20f52d665ac8650a2fb0e741e4517b80b206728bcc533040945de6d983c8a2e736cc6d3513185a644c2887c3af1b312d662738658833314cc0cc820496a3443c1964b3f96a22cfc1208b58a29f459c2a4832ca2771404279849a9f7b453c5968c3d047a319a662c51322e532ce8ad802922752d065a08cc51f7a2d9a5a0cb41047a090c65951758a260ddc8b9c13103c1454e11b8c3c840f081c8a9517180a20154156516f88d6314a7efc1891fbd2d065a08237169d45b62cc85dea2d713e4058809ca2d30e146da50cd88f618ac30890cc82cb11cc0b25119875214a488c8ff0a2cf0b4c194430d870a0c328b2c20100b236628b1c38d02a602e40f351618106456c01581e6a2bf1d8c6c58f8ea2bb30ec5d4828b18b5456e0148082a2b328b4563824515a1455e029819ca2ab2b1c55a82391459443e2ce910ea2a704a41824e6f80a239ba8a8c6bb0ef641ea6c6c52707523e3c0bb911898470e946c64b2994fe2a1c11d8a94964f2c9c11f823918452c9e5948233164d453e8a7823b04722cda8a7cc45048a2ca28a6c2f906dd452e09481caa2930904611514785a618cc195514580a6068a881c3852205450e014827c8e9b017c3a65141801e068a89fc0550a9144f602a822e9a6734d469885e71a6544ee00880ba9b1b17548588d8d1fe144e6244864ea26f14947e95135877236da6e0c4cd1b8144ce31c913183320cb2897c5291c7908ae1158de30452017c261512785a644246dc8649224d0c366da8da702520c32896c3790c9d44ae31d865ea253186c83d512785a636e41d9864b212144960c381c8a247185c0a8830a8b2b165431e508f871a423c1824e03877a14d4701512186be0a1288fc21b018a0a3288ecded0985446e0c583fb098544666c681f49ef341ec7bc81f49c0b3fc47029030a22f375482d511582ce0cb2889c5db0bb21562888ca831b71440e6ca86ad071a14547d7905b0ca20d94881510f80b608b2886c5091b61442e325825106dd44261c6820f0c2a0c1a858c52921611a0e34180f69ddb060c776510780a2021a882c5c30492098a881c09f0b7636b2880d0e11b6943fe1078615061543f60be8fbea1f736440fa431b8dbe1b5410e8339063543e623b8e88a1ef145432850f5874a07da879c1d905aa36da878c5a72185434e06e90d2a1df08340a6830aa1db032c1d290a0a1d743a47f6431b86360d3c14650e99b32025485550e78a6a1792872c0992155438e0a08153002d43866e283c8a1bf36441e450dd861636ac24f50db87320e6c4604f0da0320802701ce0300b63c3286cc59921af017c11650d586ca0d5c18350d381b6005a868c13d002d433e2888650a19b0b5c30150cb806e085a864c5c312893b763188edca18f0b5400b50c58ae615ac32250c38c2a1912186c60506191a0e34186f2a183094c15b50bf992230b411b8c40a1770f2c85d81eca17b09541b7403380663cb285dc031017942e60f683cb006234b285bcdc5068d42d60798b9aa1670b5c1b750b18196) (ReplayFast.packedGroup 6 0xd9c28082ad148e2a542c7858d0666131c56a8a51156a3bf45374a478c9619242ac857115a1011e204802d010e0dac2828047159a40e407f809c808f00b420480890352021c51a836b06b60d8c1b38501002e04545768acd207203fc58382df162a049c0bf9195231e0a0c9049029159e2bbc55d8a4714a62bac5308047090e04e2577c40d15912b36204802d011228d42798501159a470c7e38f5295db28d4204810915a7384c566cacd15a62be42058b0095a7107c2068af6959b2bac576841315dd28d62048ad3146a2dbc94b8acd0212384c9454acd88122b4c51a802d00ae02245b7836b0a0a2b3482c80ff013a005c5838f311d6d2c1e1b5835b042608642bb8282959b4a645449297250e165c5664ad3a5320b942048ad31c262bc23a7c66b0e9d2b4e94c843125364a1c2cb8b070afa179c569904916094a6e9478af50bce412e57985c9159128d694c8a31250e165c51e82e5147217ac8258a34a5334a5c2148409084a108451b8b6f1602042456746c78bee0c642a582218d8e088294bca9505cb15c417252958516259a920c64b0c9249021f7c4a507dd2b4e32585c715a54a4e32486470b3a0c9c31e42e58c96192417252918bce32b22e4c64b0b914a3e32586471499172613a85c8a5174a2c577842116014a3656f841915b94a2e212842b15d94a2631a84bc959b2b542f58acca50f192c324857d0ab10f562b0848507a92c5e02a8b169c6738cc28352858af2365a941c38b03cd4a0624285650c1949fe17c8f68a08b00ac822527d8baa1d5a93bc461019649da93dc39b0a4638da93cc3830b861c6a93bc5230a1a488293ac5230e3549ce37786f324e31ab46ca86eb02bf057c6d3526f8a5e0ebc100526d803a158c1ed46c38ad21b0a880c38d1b6e442c2f0472180a600ac3904e5784e636aa270c1b3094e1382019c2730065334e2c58e56964f2c9c6138c3d046a2cb2105c027041533266698cc9090a33327fcc379220133e68708d7e99a30b4c8844cbf873a14947fc922a96e71ab48b44b6b96d612145b94b7196c210345b14b5b8a4614f4715907a969732fc5a58b7104662d6a65fccd1047e08e465f4cd199a208d467c526b847e331a831c52120c51b0e36183dca4d3116c23087f2a36b004c8da4d978a2e365a80dc00d001601fc8f64ecfa036171c3258ecea4cf45a4751cea303e93eae1698faaa4cb0ee429a8f0f24c708040be90d2a4c30de42e18fc9230d497e287879a9cd309247348fd2891b3f64305848ca4bb0ea40fc525b874e419292cc6f5068d0d867b38360a35b040c8d650fd827e43f2738c38f1ce112e603084b889630ea42584fb787223eda353c0490d4d1d0602c87408e37143438d525787462582716c5211c5a14ea766c61707c23b3424e496b873a0e641cb896a9a6b2de42108b8e976b2ed469a8ceaa4ab0e0c32752538702078a928c18d1d79493e31e864491cf23547c788e6a49b004400580c09e6304f4798524b8a42148c28f8904a49315e41f5521f8196487a923c39b20cd4916356905b013e0e3414183651f5d36267d7905b06ca362287ac0cb21e9490e1df836e8d6b1ad429e52418b3e15623c3c9231b1a24da26dc4db0f0d48fe6ff84bc84af095c2dc50afa15e0f9291ec4ff09e21272831d0630a7948ee1ae8353060d48e60a481cea46f14841ce8e36a46b1ae41a35233802a003c05e5231823e057272dc3871cb53c2e04c836e88f311e4785509f8852357a3fbc1d7213d1e1e3fb8786a1c7438c1e5522f8a162782916c50b12fd48ae1bc917c89b7136c26a878a9e6311f479852298a161ff2913ce1307c619bc2bc830aa37315b42b88306a2a70e748bb50d19eaa0c1a857c03b215d1e063c084d70f59419629090649e170b547854f3185aa3cc285ac39b07913c7e7098f1ea15b454c6134f1f89360c0c24c4ecd828a005a67bd0a5077a3b341004ccf871a42b265ecc9b188608ec6324cb5806243425d4cd6b1aee10745c54b978aea0f8a58ac02b21a20222079c0f3162a2e740768b32962b03bc0788b1496df015c58bc02d010d1ad635a81f481e72eac5cb80f3162d2d265d491b918a509a6291826903e92d0e0528858967f191c1698f1e84872d245b78b43046e090c59f4b6f9692091411d8b3e96872d0c11e8cb496932d245b78233047e2cfa5b7ccf7046a2dba5a4cccf197a08e45a450af871a00d401c90ae96bf314c85a8b2a969f2d7c6728ced048a2d3a5afd22716ce08ec5af5227847a08e4686522580ae0442911cdb3068d34d61458d34a2ef0de48bb912ca44314f435a81f6a43f0e941a4521d89de049a90dc6eb0a7d1fde26b87f68d071a0c1a350a9802242a28dec0130016058a307c60f2379466e8cd877886a30e8c1bd8350a4330a0c01b8fb4a42f17541474fe98baa0e047f451ed9bea073a87bc3850d5a365482d90f7013e47b290acdcf0ca10bd617a85c6a4270624111832e9c1b3a0c7bd81e686430c847065211829607ba6c9c3791b253ffe28d8ffea2f7146c0f640df81be45ea907c0b9028e079a8c4c00d23114836006800b01c1482e016808281bf005400980de8bff17fc16e52098452429c02f81c4a40f15cc30c52059b463e3a901c379066a3f646d987648523367414852018c2e3eaa8afd15f1b7547fe0c5805103993c362998f0c852b0e241d682b90529)) (q (ReplayFast.packedGroup 6 0xa9a566c29f178d2b2e1248fa095870e1c7e74ac1877a403a55dc2d3076e41ba55bc411166d1a6e1bf869b1fb12ad604081ce953b37140f04a8585a60eac1944a7f9bd614fa53dc3a71c5929e6230853c94eb328463282eb185d29ce3968a679b2a3f62532c33f068d298e1db914694bb059c2a04a438c824292512cde11486289252cc2b91bd1294e29584bc949f14ac25f4a4d875e3d72525c3b9201d291e27683ca947b345c2088d208d87009c36146b58a460e8435a4a398772366251ac3a524ed28ce5e281bb18c5287e1dc820093fb0e1c4bbc2d31f5d1c2634b812922d11af61ce83c68d4b16ec04f85c9a22e40b21eec48b07b9163e2c9901e88670e0c2e1850d0ca108f611e8c9b191e105464143f387e62fdc2548c8c87e7129c2528c02853f0a7c5e1848517990a7e244848718f908f611e8c910832320211ec42b08263212023c4430ade1ca2000c29f151e00048e180470c2e1722023c0011eaa000494391c305be011c24083f3088210fc21986a5145e2b8456f8ae715ba1574021858f15d2167411e8ab68d4b00041f9843f08824a1c352859d152a091411d8a2a8d4b00041f9843f0d790b960de8a92853f0b9414f8001250e25dc2ce86a520921c224bbc5c905ca168435e80008ea30e1434d902c8e132ad411d8ac68d4b2b0411d8ae28d3f10dc75b45c99eaa00022c7c5f71d3a1d4430642e585ca00041f9844315290fce709800085cb0a7c000928705ca412451d8ae3149e08e4584859315810b96000928722aa164c8ac429f85ca0fcc2c780011b5616ec1b5835b0b920a0c14f869f0d490a7e1f9829e8d3f00048e1803b06ce140402880f9012a3984041869f1dda049e65a812687e700042e492870b420fca2e4c2e500024a1c70985c9088616342f48a3c8b93000422c8f551cae384c8e1836b0a0a13cc28085c90e12113407e8077013a3b32384c5c90002470c22c8f551c2600ec1ad8367089a48046148b288d7b38748e145c980023d548e1857d0c9614141b684fb09e6393470e43f38bd22b442c68ad485cb019c22c8001250e384c2f482e5089a165c14f42e58b1a164c572823915850a7e2f685e91615000600083f305ca2b2c1f9800105ca0a7c32586470b922bf42f486bc87e70fcc54a85ed053d163e2f68a38853f000454783f30b760a7c4fe858f15f61c2451c458f8ae20b9451984451ede1ca42c7897715fd27f614f800113fa2bec0008a1f0b4a15c4511c64b0c92156250fce2315ba164c11c8aba93fb0b9454a829f93fa2a3c14f8a1e9443014c7924a1f80022a2c3258647143e293451e4a1f88763b8c54e429f93fa000450f8aff00022b2c14f8abb04722b7250fc9fd251e2a724fec5e707e525de01685cf008e0dac1b18b17220e2aec52982b7051625da384c17b15091af635e8afe87e728d4542417b887604245b7400182f6192c32383f30d7a00041f68047088e27ca352c64b06d60d8c32385dd01ce166415643f3953a0fcc2f48a470bd62c22262c0f922b50fce32586490ae2156402385a513e50fbe4fe897682f72a3c000ca9307e60fb40238001089605ec5788a3900860fbc7ac913b14c621040dc8487039619d45708b0f047237fc55f43ef87e605ec578800114722a4c0238b0d090a3a7c37c86ff1c92382c75584e1161e29dc6ff8abf04722b820bdc17b07e600048ac8a2f0b9208f45278ab70bce0a7c572417b8b020fcc54983ed0002112c0238245047628c4515817b1eb244ec510848713e905ee5188a3f090a29845118dff0c8900061f9817b1eb22a541f7800114be08ec52c8a5d0b9227ec53285e714cd0fbe1f98a9515b6412c11d8ab9159227ec2f38af48003011c1f98a9302f62a542c086f70df23924000863f07de2ba2000c04707e62a4c016817b1e720b7c54a84870376000437d85370c7e2b64084846a800306ec25280010ce905ee1f98a9502f62b9c11d8ac515ae17244fd8b110bce2c4a0bdc17b050f29fc11d8a8682f71404279849902f60fcc322417b8b022a4c023859d1bfe05ec3848a6f13f60a1c53d8eaf149505ee2ce913d062214041f684fb152637fc25f861b08b2011c32387070e1637bc3528e0b143e0134539904b090a1314002817a94e716042f38a73090a2bd44fd8ac894e729845434a1f9bfe29cc53785e713f629ea0bdc4a7143e13740bd850d16b529ce53785c914f129860da8cd894a346fc0b0429f8c96191c14f916c949f2b8c1228a3a946b172454c43f38c9619242b88a3507e611a24fec5d513f90fce1f9810115090fce07585710e52011c5428e23020e3bc42bf8a9d149e291453f809107e5291e2e48a848b1f0dac1ad858e946b16942ac4047808e28d45458a2708362a4a2c7c10502120a0a023ca3508122b4c51a840906d60d6c523808b020a04245458047081e2a246d590290505011e51a804700a201540298a470812022c082810915160dac1ad858f14ee3dbc141902914e6103453a458f94fe29441b1836b055a0d8c27d82050c9619241b38501152a15c42ac858f0b1a0ccc2638efd1539291e51a8a47159a2bec5308aca959b011c51a8055157608ec5664a47808e01545238419159a08ec55e4acd946a4a32523ca47152a2986023807500aa0144204836b06c615c439482b708da19941634a47808e0d8c02884fb00a6081402a8a3506d6) (ReplayFast.packedGroup 6 0x4976376922a95af0ecc1aa82d905b63f4456b5253810207328f5c53123d5485e19a8a9ca1bf0de486f521586ee1bb43778d8f0d5a15040d781e09fd30e9c7f4431b873e0c6a7dbd0731f6d295e3248a56895f13242574fa186e63e8251bc001146d44d60eb913487bb00941ee43d5883e0f528f5c18d23d53d3e0008f4e9e8300047a04f2380023c8a510c02b14412bce2998af2a4130eac70b420b8ad2082a8f7c52924b90d8602e83609e5f000479751418ae23812580c35b16013b8e21d8ee2955f00045574aad80022ab2552c0011549097612f825ca1230ecc84843d7804a0f5a854d0a92281464e1d99192a15f2e5c85750e3871e438a8f1c39f242d44161c1910499ef14d467b460385b6180a8e3d0e9200146b68918dab15a91ae635c853a9cf30b640bf8e78a3430eec1b74c7d872231f28cdc39b238e4262179c335059a0bca8b9c52317de11843424adb8a1e2b6a67cc37719f145b61b98f52a2ab118493e515388c22bb287ac5d5223142c626482689f2f087462443c7a3363fc219cc339078d30563028c149db30e6c9304c25a14a0a8c6e54b9f871a0a125cdd0b1173e30945cd4e579cae0d2c7cb4d97a2e60f1a688c3771db245d2672d03123423fc260ac1291b2d3046290865894bf135c52f4aa98a1a45da18bcc15062e2aa4608431786320c5c6724c159a220c5c60a509d8a1a49525f7c52321e92f9632c85e90a792f4e5f28bef05d62f4a070c0e101e536d63568d95239636d461345afa13a46ba125c5af0495395e7ec8db31cad451e288860b22a512b61f98c83194612b45fd512f831a3afa88bc37d23c5438629891eea1633164612c25f184942562c88ed08feb116c3fa50878b861eea837c4610f111a7607b869d0a7940ae81581f4a0b32b547099122962f00440058b16a04b14443724fc98736437c87a4f1d87721d72734c39b06ee360a708c3b901b207f26dfc11b079533be1dc8ab8962f14bc77680d503fd2c46268853a95cf0e2c28c8f7715ce0f2a582c51f14bd2bce23e819109812b9e9378a8b210d2b761bc8fc907912b6e1bb80a521c2494a56cc5210a1619f633e8fd895af093473482bb055a371c78e827c953b0ddc54e86bc959f127481284989593363c2a04ac5873a2af61b9851523c52ae6297875d1b360802559c6ad1b2a45a46df864e82cb05ac0b24aab8a5a039a18bc317062633ba554cc15062a302a553c07f00f2005a54ac02307b52a2e04a80311b3529f66cc8a6f86a607b2536c55305a615542a690908bf3017420045b18b62165c2ac448f8bf2123c30c40f199322ebc0788b3c94d30de485a4a5f8a1614ea09cd1690272416a257c4730a3e12ba52bc36706b600041828618948314ac23b9288947f16cc04bc09708ad1d3e708800b1e7d18363a7860c947703fc8834a37806e3c8a518c50d0a422c5a517c473091b14442464a2d805e0f92515c00115ba09045554a298002128c25284a715664a4c53645678ace407c1208a86935f14843b1876d1b161bac32c85eb0a79265619a83c28b533e1c25f4567952a190c2b3901f14d22a1a2b3ca950ace3c1c54a89950ace190432185a914521404279849900020d9c1ad8307135d28a65548a29145612145738233158928ae56f8233157928a656d8233157116a6000836706b60c1c1b5836309e614042c991ad227a19b42d48285065a15bc390849914ae269c57989af160a121458849a78b8624622b3ca950002269c5178a29146e19043218a41147e0bac51585930cda16a451d856f0ace28c2515c001145228bc1198a2a934f000453e823f150d265654a899514de190c2798501151615bc24c8acf15ae297c5168ac9090a109c4d34a8b8c92192c2ac859322a929be000835b06ce29ba4caca9500020d6c1b3899514df190c1834995952a265478380530c862a9c28084f309322a2454f8a93090a269c2068e0f1515265655386410a0213ec260836706c60cb45638a6f159e265456c504b867644ba558c02b00a6046c0d18e8f02c12a9e3218a5e94d30bac54f4a5f80022b1c55282eb15ad265618b84a91329295e0008a5f154e2ac41768a5694bf29a417582ef14bd41162c9913ca04708942ee501f800229f23aaca1b0baa261a2b3c5f70ace4a043aa867b0b86082a7e3c02b00a6070c0424fa186822bba7aece3b1b2242c27a9c4611c6d3c8601d8dab1e663c82763c0911d8d099610482648ecf02cc3b34f25a08a005c056815a9e3b15dc8114e91801e3a4277ec45b13e53bc606c901295e30e74290850d15e13b36230853e9d3b3c743964e69849a0aec1594e5786e60d041e34e4d86f23a0270ec53314711af61bb86bc9bd30afc8f04de1857e2be2687c3ab1e8933662908fd299870e9c93e4cb5989632bc1458bae98fb02dc13e4b699a1e49ac5b44bf78752419a5e6c3a71cd12f0e1c58fa4955300045568aa9090a2ac25b7c72d16b736542194b178cfa1942580c36b16012c4e000827c961b0e8c3ab4a3981b228e2585d2151fe12c261cd9186960f0e641e44b01800209fa57fc3571fdd2bf66408c8f094e2fe257cc38b07a12bde1cd837707912bd606c8f0e95e30de471f4aefa48e364480e4aed8a1e0ddc93d4aeb8a1a0de493d4ae9872e38e2572c4d102d609a235cc6b9078d2b8e1da81851e892b5630b909495a7082466142a785ba)))) (q (q (ReplayFast.packedGroup 6 0x2eac0798487037200f403986891bde49b48238c92807f01140488ef68033291c1004007800e32a400c8b3d250e317200cc43f000f00646258007187208cc6374007994600fc59e8ba7191a3dbc02180191896001c63f8065179e3d640238cb10946130c2b2848519a6014c08d8a210e0e3f446f780a880cb190c021800718fe31bc65885651ee2128c03240a9952a2e8a032c03f167a00646258ba7191a010c0038c7f008e2f3c3218cb11e223c22023cc6f0032312c01f8b3d174e32342c58f6f22820e34021800718fe2a8c7ac8cb1090a298460190551ee63bbc3fb4043807e2cf40038c7f0812328c2068ecb191900fe01f8c6e8037016400d80de807f1a1c00cc03f167a00642c78c388033317400c803f167a3ac40198baf01da2e8a00cc047008600fc59e800718fe00645e780250b2631747588baf007a01943458e0b18de08fc61c8e23081210e46518c8d090e138479e8c030e9a32ba032c00718fe4a2c039405b80c63c8a023cc5d00322f3c0038c7f007e2cf464c8423008e31bc11f8c39008600947588033175e2e8c01e809100e61a2434883d70151011e94880f0808700fc59e8019251e2f3a01fc00718fe00645e780250b262a84797805518723884144803f17464a445d78091008632640778c5d13f632bc02380ab04be32b43368409087a3b1c64640478d261bf42f48f4b209a32b2021c44519aa32b412f800718fe3b6c2b68c6f19620ba424586c2807f001c63f8aa11e5e30e42b480551c42164c89e83b3062200645e78029008e00fc7588733054a03e47d48bbd1df6020c646840902fe328c601804d0085011e2229038807f2ebc02a8c99007e011c7608c8c808f300c022800718fe2a847978c390ad2164c89e831100322f3c1f6840b1946010e1f986a2807f00a40038c7f15423cbc61c85690b2644f402a8019179e3dac646840b19463a5437c8e4918ba3abc4fd8cae8033164c0038aa1154600642518043007e2cf402a913d0056335c6518e2107660fcc08d81c314423dcc18f80170e82366412984f709da13e41b7809d03ca3c946de8e40807f010c64c800718fe2a84033801d0846011c601803f0b1e30e451b8f5918de016c65881b101e2159403986891bde0f62023cc6f0b26011c86b40438032164c0218b3d02f610e40328ca282f7328c0218b3d0032128c39f859300cb0fcc03290d680870064251844519ae328c39083f28033010c00c8b3d18de164c11f8e23187101960238c6e8087006459e8c6f0086323424a804795422a8c11f8c3918ba00dc79691d705360be46db404380322cf4021840918de001c63f8ca307e21c1c6f78e9f047e32c47ac8c38803301540158e2105120064390811b1442102421e801701d6034c646808f175e012475d83f0803301547108593227a0ecc5508f2f1872300c79b832d0032102421e8c8d009a001c63f83f10e0e37bc8444019805601542c9913d05b2005c7108aa11e5e30e4651800718fe3bec0698ad700320fb420684c31352082449e40079542001c01c8065167a05ec64681fb195215bc2218ca30bc632c40238c4b0b263cbc8108055045a44f461c8c9918de02243908f3724a20bac20983f31351011e00381fb1952328c0328b3d088605ec646821b009e162c3908c0307e631745cc8047196a0fdc637870d062608820fdc065167a16142208c9918ba07ec93e8c4a83f707ec11b8c3883f716140328b3d088232642f68cad209231720bdc065167a415c21b817a80cb001c0fd8ca90b1e30e46378aa1007201946018f410d0f08e46254065800e07ec6548ca30b1e30e463781bd00ce2a840b381cd0472312c51b805b00ca31722c7c23f18dd16162d0817b800e178c322400782f62cf4003843f995207ee1228c6e82f705ec61c800719520904637417b994631740038ca903f610642158c8d02f632620fdcca303f6323421b8e1283f7317481f8cad000e32a40fd85ed193107ee0038ca90b0215f462e8da9174600bc5e78441021228ec0438baf00a61a9c601401b81c607ec78540199c023232003cc5d1e9e2ebc2b78bcf1946001c59e9057005e110c3948c8d195e01242c280191ea204245d18087003e02440298c0307e6045c61a4019975e415c646856f08861ca46578c99082600645d180ef1d8e163c65a4019995e3b7c2f48cac800f328c7a78bcf003606e43468baf0ade001c7a8843f0e523aa45d18caf191a106c00c4007975e019c64c80f1085a001c01e80730d0e392472c8f3d18963a6c657468d979e328c0dc801b1e9e2ebc01e80670d1a300c030805f191a312c20d878d01e21c1472c478d8ade3d4421f872917460064657468d979e328c0dc801b1e9e019c0b381c71946019461c868d046a312a346cbaf007a019c2c980631e9232341f980f108361a32032c00b00ce328c5d78033174603b479f806509860fcc2c9878d1e9204327a7cf4f00a2016c59e929718953d3e550928d18723d3c6259293167a4a5e11c8c6ea5272e6462e528da51a312c948ceb118b94a3e0dc8ca2a51b31745cc82351679001e0038c8c9733014407e8b98a51300bc944528b884e328a944c057086e021a943d287189627ec6578c6f048230e481f9290a50f08ec637527d93f617ac6574a6f83fe07f42768a6ea4ef003c00581a2a4470e0c9118650a4df0e6c935d0df0a81) (q (ReplayFast.packedGroup 6 0xfac6fe85a707f6014c22640e18a6218c46e5811b0c8e0e440ea915500c206747d483b70c76466c0b0843d001a03828aaca2108913fce29b846a9b9713047f990889b5b41443188531214a45546e59131032e3b846d64dcb9b96130a8aad05107223a64898921d03cd178676291550bc1487682886310a6214dc74c8f6708d6065c898839103aa422c06780391e7f3cfc322508b8c622bcc85283bd0c8e466c2d3843d0b62155c86685c70d16422a8cdc44f005639740b0836f05fb0bf43224f67a26236b68cd84bc8b63113c2d389970b62444c1288dac9b9742947b38dcaa43709cc6164b3f8136115a31dc3b70c760e440ea9163167e3d14127819b0326005a907c52311dd47de9288e01225d1fce3fe84d50fe53fce2618f3507f63fcc34351e59f521a1a79ac4ef1e69466e2778686a11b0d94846517b8c7e0c228a6c001229945ae1ce83a724ad459e0cb90191cba0272898c0b12261265e2d285a70ab111ee23d84c089d30cec1a08996826704cc274515585ba442a899c45d13e544c605c9018a25313c404e4f85802a11f47c250fd831a3cda4cac373132941260c590489f5302c47d4461f8c3e1c4a854c18b097e015c0e35089872213bc23e8687079602e40b0505d80ae479282bc9e11fb2266282ac379246d41361af91651cb9412e28588f0a093060400b5047816209f281cc18102760722806d1632019408672e836e9ffb005c5538ffca01b05247988fed0162005c0c581c89fef02c404e84f10d0d3fce05890e29f9b3d24808818709862bcc745805d09de005c04a8686852317541488cd89c5738ac66c4fad8026002c0b04a5180562942339c6730dc5098636883730732092413091f69f5302e400b4adb873a2b6a342c5230d0a2fba7b8c379239640725d1c3b9049a0e447a480191746434c776916b1b3100660be813b00313dae01781ce9ec30d4c8744f4f8a22282a7a5d20313a13d261c8920e8e6b39ec39a4f259e4a0b727a0c38b0586478279eccd91ba7373c7ec46cd8d9a1c4a53ccdd30e5a29e26c4c6ad1b113cbe29188f89dcb3b9447c427184d609c41b74f258aaa155c791c5e121493c6e2e189429e23051c05c92828347068c854811b0eb118362b0860c9c3f192470f4905873a0e6c4824a958a322a52785c33b13a13c261c88e9a9e070e840b4813124cd03d607a905a9dcb032c4c3459b888e166c7724eff9eae19bc3ac4efb8a1a0d146574ef78e5a1cdc8e592589ddf46a42358ee980d62cca76dc3791ea507961bc81e49da711842584ecb9ba61cb2763c52114f13b06169905c9d770b4c5a84eb99fee08a402f8f009d63362c8944eaf8772498c78e4db39b7636cc83b4e9b8a323ddc1e580311d2b0ed40ca80950eb926be90d876c8bdf0e746c18fd281db03b471d458b8b1626bc2f74e67873238da72dc045019a19a635683850a2a45a40f18117003e19a272cc38704270b4c7d78dbc80e7084c7b080729c470ea41b980ed079137de076922a9bd30ae472d4dc986a63de26dec6b70eea41ec8d7861b02ce343a67bc59b19ed36a61888e03062d36861c48de89afb185c5614cf7880e38a402e8dca8c6b18d4315855899df18147e74cd388ee14d42604cb5830e4382102c53320320812658c1eb06a6403a657c5c324452d1e5a384bc995300d47334c0383d640041aa8353016602b46014ca386f20e742908c998a1a3d4a646c1491e623fb43b3818b00ea071a2b6c56d2022051c09d8bce98ff14cc23b851b03aa07fc6cc8a7d20320d8c7694c6f87223eb22b6c187201e40442b6835d06a603541e5921d0ecd31761de863b2261312e0a481c8987311f40c881411dfd30d61c881e6982b05fc0c48766980743f45e78be59dda07f2537ca6f179f03547744bafa0262dcc7744ba38772434c0fe4b9996e60ed428d81fd1b32063c27c87670e422d625b9c0d520192d666fb8eb889c30ebc2708f02968f3c3c7b38cf6967b36543569169182a369a56bc4a920f52a8e2b3850695430ffc200854d00160f9a54ac3910d6202c41e580b919dd29fe2348ef294c33a2c25f8635061d291e0408187039928de28c83910d622a2c1e549a985a644ca49ec2d31fe51e3637a8b088ee314642a3474d895232fa3a4c3850e3513a626b8fd9091a1db427486eb14bd17ce2f987711fe11d1e02e8e188e7f48ec8b347218ece3c6c04e471582761d9a0cac52f032a0802386c5210a46240a382d07909ae29fa361c2af01fa0ada353c1030d47094c04e46918d222db411a8ccc8d2308cc11c8b468d1b005c0ad8161016245ea345c03723ad1a265b986ee8d0f0e440f645e3866e0b3438a458f86ba3722076c6f30dd61bb46c5839d0a4214345f280ec8b171d1c3a48d8b1b2a2d622c2c461201115b60f381e906a613862768200887f18c48524439874e368221bc5191d190fde71e8d911af90fce3be86f524550f665ad86ee87af0dcc8cd42a5872e498212fc52102f508861d3915483f70e9c286915483cb148c7e4417b88c249e2078c50d1f4e3f62077c4c91c7d03b62868adc81bf363c6c591af1f9a41ea054c1b503622cd2039cdab006e127a032c3792095011e6f6923e80870834863403d864a0c7c1b7401d98a6010c6398ba71666323c00e803d1881010e01d8f3e807b08e4631401d966600742138033151a018c51b8eb1178a) (ReplayFast.packedGroup 6 0xc5665a91d30456006c33185371b961904394800708da0c52245cacd1942122c63a431588c22eac6318c41192a0c5494a4dcb8a6e11b465a91d3045611846318c410476324265ac537011632d429b846d011603cc139846118c62ccc6d7c23f18591ca673a87289b5b318c64781bd1665361684180e48d8b07643624cb588da2d22654cf810501328e41680cb1031325e3488b5687bf0f7c2254bef932e11325a3c057097d2986141857704f9297e230916e8337088c0cd8ebe935314048f3836e907314dc230846b01ce03945d58c9512fa032c3a947f3802e3ea404e47538baa23f2360c24f1fed1176000838904d63d7a118c4950b26435c75e41ef8e1a14f43958d8f17de330c4814159886210945bb401d870a1fca00dc01b0fd208c40f78a610a6e199c0ac801c8463006c3f5905103de29848668edd0c62444c8788a6103de3b7486691130c2a083c00d853708ba11b4616863105be096c1188007192e31cc2fb820b0d821d4c9408c8e88bb11744ee47f38eea49c43bd470794be37ac83c46a58fe6237a0f7c01b0fd6118429b846b03dd14fe1cb83990f85006e00d87fa84630f8c2bc90ae818711dc25e80611d2d007629b8a61219a185c23b853121c218c476e84bd08c211ac889806110722a3410783df224e448c6fe849e8037007400d8b4708c22bac42c401b94c2030c29b801b0cce05661dc853308ee191c78790f321a61c1c1f081588037298406185370cce26a429981d708ee0e343238cb521c218c478783bd214a12f42cb801b21d23a9c1b28dae8187030c5a38230862f0e741cb88da85470e5c41340c38a7e08c41bb850f14c20a8c35283171d9a1cb439886ad0d3245d423080c3246e213a18bc9a90d4a0ddc287831708c20f2491b8c99872e275218bc4d70a1e1bbc37886ad1b2a1a646bf831708c2030a352cca314310a8e530838d03ae09347878edd05b6037406d82a300863614352827c986b0e5c1cc8966984b406474c4317862e212a29fc23106ee29844d4853f12d638d429f82310a1e3b1c504453f846214dc00e8f0f08c211ac8c491f1158205745e28a030262211218bc4892259030e1dc8f31030e030c86980c5029a072c03380f6846308c439b86f50e56363c530801d0a7e2adc43a885b062e150416986390766445255bd07d0e6d14fe53087370dea00744d48317a0d62212118c50d0462118400e853d0a46216a118c46114c2007429e853f0a42227c26b88a3135218c478790a5046222144098187062e30941634a618ff6277c00e89ad14c22adc5a3d15311dd2ade42d852306e60e6c64c4a61935a29842878ab70a420e7476d4ab78a1e2adc5048cb5216e211255bcdd51405298600e88989083439c442483988ee11b433385310c62438425e8f4d00c232447708403192a15342a985e70b8e324a3f9c0cb12dd1f6626084bd03163b823cbc1870a6629823c5c5e719291e0639687370dea3dc23bfc02f19b51c1e3188b468d7f1e5c28987d28d1b1a3435f840f156d1afe642842916611a366388c77083a2cba31dc6310ccd136e01c816283df0b1c62941438efe1e743c5812f0fb100761c890510286007428d907f029607bc058904921c10b6e323824d234102161c880171f52051c0f7401d8286414400e9251031a44bc0428223092900760a1900d028641443188ac10a62191c1c881d5003a446c04281811f523d2472e90491fee03941dd8e270bb21a3415185c71b8d007600e82da87f7186432242db8fe6055a0a1d05102860b6a17ec54d07d50b6e16d801d20a214c43188dcb09b50b6e00e905105fa1afc29b846b09b60b6c0a9863b1bfa0fec0298449089a16c62d383ea85b7046c298839103aa38547d6816122aa37f47d4802b07f244ac2d882db0cb91afe34384ef05fa0e440f3801d2452414431881670a62075425e80611f5204843f584db07f21afc93787808d7f197432f839504d21eaa32ec6470cba442c721468d8a9a1a3217ed0510c6242940cb913103220ef429886470722075429b86bf0e0e3d9c235908b0b2e385421a82fd22011c1e00e84db89b6055a35fd13118691a362a8854f05ba390a0abc53708de49a4647401da0a20e4400e851b20fe43840a1814b209202c40f74143a1c218c42988477097a018428d815720fe0e4434381430d191a1e1c883ca8633148c91040e18c6214c47b3401da0a218c41c88537003a0c640c580e088cf032c4c24319a0a218c400e84c3010a017402b83191c023cd429b84670d0e2d24899827318822ccc11a8c2c8633414431883910a6e446c04280e183023ea40f381811f522b0429881470386412472e8ff701ca389c23582a316bd021631885311e6a130423e91e4803b41443188531072214dc6d6801d2266119c64780e10632079c1e58bc501723d5c2778c73097a2104030808516650c662988fc70cde31cc18c80611dc244ac6fe43199666323c003825b097a320427790891d561a1c16f870715161afc5a4820b243503866478631000e14c479a84c109862fe4343847d211238047ab8fa915763104639805706322ccc0d984271071007682886310a620e446e58ff301c2079c1e580b909de12f40308fa9003a32a479f401d832618c429884bd08c2466c00e8047243b318c61682331881466e8df844e81c314c43188dcb0236038470a80390c76))) (q (q (ReplayFast.packedGroup 6 0x84400b830704a632ea530c01b032e332476e85d914c133261a690508ec30e5c1cd88d6832f22640cb806f1b6a06b447790171c79065e00d8db519920ee406c819922f2065c721888306761d8443383d9068d390e00d8cc91b6a03640cc8e431c7b38f41cb89c69c870ee406c9179032e06643b04e3d8a1e498449f476185761d82664cdb5113223bc0d6c3770a1e148c1cd8cc90a761ae40d682689b6b0d344ef4c399f3226623b0c24d231d0d3642286631412006c1a68e1d0a6e1d841c5883d08d6390c8d48ee88ec3387441e8e1d0a421d84037893f201222623b0d27918710d363b08663069a01bc3ff88f5128e3616291817a8ec30d34290883d24f236d21a6cd8500360af41d68af911de1434290801b057a22643b0834d138e38f40b486b722320e146ca91cc869b0d3414a87631b7624fa3b0c5210a7a12c43968761127d293642c8f99119113ae526886688e311c42754cc78412331a721c06f0a6e11ac7214e55873a461a721c5cb210e324a672cd8b1b1e46bc6728167223938d61d98e5494c30e4405b82bb1b8e171c1c8824d016e2982713d0e101863e140ce4e1581a6035c00b4cc986ee3854664901d0d5606d45644e159afe0ddc66481bb203937c61cb9186851f0e7c14744d789ae280a6f5c09f2505372e0b3926698fb0e2c05b8c7d24324a0a00dc97d0a1a006a4d7c461135e10ca526cf991231006e526801b107a330c6c24db580de24fa678c2bf1f4929365268d85003529364be850d0baa0e9c32980e7003633c471687571dfa211447783af0a6608045268191179e01f46cbcb3b037a31aa678c8450baa44640b3816919e2271a6c4c95b1f3221ca6c2c663141133ee29088fc99e318e48e84829905212f2675c45b11d106b60d68e9c912b116c44a46358c6a201a3f9ce5d0fe53326287921499830d0472b458980961622512c391144932ee17f914c996f0e348464b0589922c120cac3b503290c5e1cd8316996b01bc50244c580a2131202dd03500b529b61d98a6c87bb15941ee4ca1870a36d2247c579091d2ac61bb8d968d8f0e6c81545e183862ac22c4c5890d8d10e61c2927287ef031421c40ed87320e741cd88c28037006c77e85e113be25f442288ef0a1a0e641bc80ed07ee437c7408a090c72150426b853102ce3a5c5014c3980de1eea2f0c5e1003620f623087fa8bc3277c2f0897d01da28222f0c53303ae10fc31883bd15e621144be83990a1a38ec93086ef127e1ab441e889917563a641c88f67202e0fe42f0483d8a1a498449f883d22ee18143188af319f241e40948a03093e48f487083e1196d0f0e19d83c2956f04bc933401b99422adc00d850d187220b2650cab712dd30e6291853d0e6e1bd48494ab78036277c2868523156e14f21fbc52307ee271a00dc01b11dd1c16127825108ad197629188de8037277c00d8ca11411006e4be89df0732006c070c93f0a1a498200dc3bd13be075c00d88450cba0e445d58e99087e405c0c885e10b2e038232ec83d073214cc0eb850d1132445c38289ad14060e3423b8631087e185c25e85970cba3a9c84686451d52127a612c399230d0f0e1bb83c2907b02d40578c24906b20f419a88348ecb0dd43b24bab8a6630e45d580b3015a2f3c80c81fe975714cc61c8cb514de40645e78baa996f2f3c8b34cb5871e054c0f34ca18a1a415264bc7c90baa201a618c50d0a792eae6cc835f225229f25b5d0cd0c2a156212bc45504ad2d761bf8e8696a70e140f14b459b2a2d12115d1d304551f967e987e4969b00bc1f54b459f663622037c06f0ff529ee2ea8a7a95ab007466c4acd8bfe4082546c0c9018e19da52fc56b239d28967328fa89353093c04e449b805e00ac24d484380a6015c7d848299cda12fa348c2830d1729842e3463591fa032c4c54205802a003c8f882048523342c698823b19d508fe0e780cf089503ce22380f3089908d611a823f192e0a441198b53090a2d72148cb4d090a2d1211fc23f0472330465d8485196d08d666482910d2208d45b5429199f633d42428cf0846342b40f7c1ef047645220f7cc3104663112079c02f249101be037801b057203ca037c06f003607bc02880e52312420c04141ef80de039480b822b0a6e11ac2308290834b069458e8b2d03762cd2037c06f01e714dc52f406f80de006c3318389079e03cc8e9822b03de039c29b846b08c22eac6478c63151a310464a823304760a2c6168c9104d645043218443229a2b5414f897e83df03cc8e9822b00360f3c1c481cd039e062c7de8b2704d609cc3458a25229903ce03785370c6a03cc0f78c29092a08c40178acc83df006c3318a4d00de18d407985371d7e014c510920b0106210c0178acd0c86111424f8461191e0a7c0f740f38c6a01bc29b80f3092a08c4235844c8c6b006c526806f0cc614dc1158829237e039c8ab89a904ea09ac90580570986190431a8acd88d6111a31ac4c30afa18d42dc8f5509f23ec24d4c06f0a6e210c261864108c211ac85f4843887a10ec23090be83df14340f7897e905308ac29b80f3964e09cc23580f28e5315346f8446d8a0626a218ac24d22e2021c016914280df006c6e6801b062a3614037415f8d6e363c3568d950e56057a148cc63166608e4620406f862a031400d8663011614dc237926902ae2ccc63181bd00de08e441482911085) (ReplayFast.packedGroup 6 0xf042308f530e3614f473383970b761cb443782c7248918de1cb850f06ee3d4a151c4950c6e143483882a30f6614fc93042a3892a41c41e082c5054618dc230874b140a147c71c817b072e24223a5c93d030e18c421f8da90b9e24243a5886e8c6f0f04162849506f20e6428692610c6e281428f8f530f7918de49e81870c6236a449343d9871a075c1da82d315c644248858636838b05247f6903b017202c42768eed03fe47040e242a382923fb48d38f0e837f06b43c481ad08c20f644128df7105e209c40e8cb5037e0a8c71c48279bee20bc286926102f60e5c28f882718ba28121ecc3d9196a3b6e1cc84611c710f6641183d918490ede31983b69d9b0dec1d2825c95ff0ebc7788afe9c1b0e2c70642f79fb2182c09b82f68d5f0df41248dbb0412170c7cf434b86961aba72dc17f23b91b3e1cd8e3b0dda1bbc6c781f71cb607d2171c39b0a2a4982170c5ed18cd097612485c305c60b8412e8f6485c71b3c1718263a32e098a69ac1591a693b1e007800b034d2f1e0808f0e97770e4c1b74b7b81fa3c3a0accb7b02b2256a5bdc41f085610b45bd4b1d978e2eec0d98b1c971b2e345d48419170134d669a8b8a995700e41f349fb93f632aa75dc061033d3ac6006902e9d5701f403b80169d53046c7294965972e2592382c7050a0d3a760c4817f1fa139ee02f81cc9ceb40447988bce824f3bb427784ed040207fc1ae80d5024e2f3a338c6d90ce136768ca81c4851f36741474e6d85b204fc7df46bda2fe1af2732c4590219395e80a80610891390e86a82b69c7b38a432246a186ea1a82713c3b51d751e5e3cb90109c3b32ec0e24dcf857609347db43f78bca404c28e83f68e230aec126871094df02dc5e78a6f03061fca6d1c14703d1362603a81cc9afb0e749024d77982a0732672ceb119c93586800814b182a0722678c33f0d351c46778871099ab0e6c56e4cc980ea005a660c2d32355197e82c80811b490ede1db8e171e8a436432f4cbb827a053400b4c3982ce452a168cdcf1fa50836106801680130b4400446a18d42099a3b2c5d516151a8635087648673145c24e431b86361bb41cc833895670e14559426b825209aa531c35704a642ea52cc38f20760504526c76703d925b66d18fdc92cb3d54142495b9ac235dc2138b8c861f100c18792248fef2d9c68c84271a611eee2cb8e0105611cbe2b585c70aa6335208bc11702710b6e0ea839105b51c1e7d486b08d531bb453445998866242a275c16d02d6235a26bc4610f8d06b60d6801b140a135c39b86f52126277a26bc50d162109962e184331cf60992186d2332362067a0dfc633214a298c2cc82d303ae0edc3239100835b198c0abc1571411063e23087a882af143429b8667061a006c0d68a0516221cac6c58f8f0e5a3654268853702ae10cc4928cc1107a33220abc30d035a0e2c00d8a0516221cbc354872d1b2a1cac6c584d10a6e3364219818f037e055c48587bb08c23bba0dfc4330a6e06fc3dd891908c211ac1a18c62837f0e2c3fb895b0f8e01ac1a181be831f32ec0c7890a82af37a40ab430d803606b45028b110e56362c7c7872d09ae0c346fb89bc861b365435681d719b210cc6fb888b187225b449882d31b720e34000830c89af006c5028b110e56362c7c7872d1b2a1ab426b888320b636ec8168cd9013e24942dd8a5912c9135e00d81ad140a2c443968d950e56362c0eb8cd90866135c1c3897710ce449c43944d79b2a10cc35684eb1b9a36220d6c50d035a1c1c26b8a4d1bee2372526c4d716221cac6c58cd911761cb46ca843311560e447c787f711ad1c1e00d8a04835b14340d68cf109ae2c44395872d1b161ab46ca8f8f149a36ec46b88ab071a25da0d6c50d0a42006c44d88f3070a1c1c0d68a0b13c637047cc9169136204a46be81a11cfd370629086ab0d5a1acc6c5872d0ede3fc48e6853c8dd31ddc33f8dc085e30e9c92d86e90c3a18841784de18fbe02944924db584a6005a61ccc39111533c644e84d710b123560b6816b11a92c4628f8b10962714d41de90e51e1d2b9684c8922861b3654356830c8e47094c71a471187722b92362c38d049a2c4c89a44958782414222ec625124d0d3e1b2835706110bc6168871084d70dcc10491b7069e0bc20e0c6c502c106fe0df81c082af0e2c7d283af03aa3e4c169826b22c6442c884845d0c6e0fac18387232412190c51084950896055a664c46b191d06fe0df812902ce138252bc05f1c411fde15c8fa484d70b4c8848389061235f41828a5704d61fda34ec0c50d3933061d78de0831f0af406c818e99770e2c6784aff95fe2b9264ccf8f12cd2e6666c8874831f0ed46cc81fd09da063a572c0d9232238420c7cb731732063c3b3873d021600ac0f44a619f1e26fa26bc3a915c9065e28f8a1a82ab1bb48c3401b908a36d426b806f003605541cb80e082ab3bec492401b8036332426b806f1b6a065c80b81548ec30e7464c44d79b6a065c00d8e1d14c2332476e83790bb2483c0aa87611976143426b833b24c2249265dc6310a62191c0ea851b1c4d0556907819b02aa32ec1cd88f11982232265dc50d06f21ae41a084d68d73498448c41558c623b7429884770a36472424e84bd0932055479f44d789ae1ae2108c39d073623d20cdc639076607541c78a6d05a6433479b819b1d4215640c99193230a)) (q (ReplayFast.packedGroup 6 0x1ace93087bc8d3b46e4322465d803a3fd230fc7630eda363c34b81f5187245a22bfc5c307061d92024c5230091155e32e817a895f0b8c367431988c21eb2109c3751f91077609c895c82e713543524139903a008409c855702e60e1c28689830a4222f41d481dd20e60afc43a8b450d6e1cb48d790310a7a059c06284590392073408783d900ea02bc58a41dd917a260c2868173070e32d40ee82131b1a12bc3e141dd996a36341c381dd06321acc43b83b785a6480218cd0850d3a25a20eecd8d07521324134906502ce186c687896682e722ec0b991ad12fd05ce0b9852303ba0c6448583a90a460edc22d897507b32ad404081291b9607321dbc52324f10c6648982671b7625ec3b687091569077636b8523003a0f647f8907b0b060ea41c281dd0a1a1ecc2308dc10ba214f418c927520b645a42bf85c1003e04b41db8a8d0c3d1b5e3e485af8a4616120b9c17310ea05244c185af0ce32ad477e41738a4605cc1ec814909ae16be291850d0a7a1cac6c785ae8aaf198c09c454188c2155a1dbc90920061f0a0b9c67110c104e68288021103a1b5c45e896f076e41cc1cd83790a4614340d487cf0f9604e443790df0a8207dc41281168273008445e896f02720e6c86f9099130104e640e80210dae22f44b787cb076e41cc1cd85230352437c2a081f702ce05bc0b990e110ee04e4412c6ad0dde29a23e7c39b1576059c93547cb876e41cc1cd83790a4621cc3bcc43907910ede65a839b06f2148c2868e8109921de482f83b70f8a3d4c3e147c587361e4e86f90988ef33d4c3e5474b8742148c286853b04d20d2439681730d5a19a4048905a8b7f0b4c1c781491fda30546ce40c78a1a148c1d481d3099211cc51890650692189c2e285bf0c3a188406386cc8daf008445e896f07361434930890c8d6b04b401f46b390f2363443746a58a1a10cc22d8fa68d3b36c4279814903aa0e1c1d582d3178609c42c3467182f61e4a08bc045022e07822e9c1bb036a499a2bfc72d0e560e1c1d582d312ee3de443c455782ee1ad21ecc7cf02f6244a0e2c50d1c9906fe35287c4804306fc01081c507b225740938e270aae25bc1d786631b0e0afc43a8987121a259c8af898a87b306fc01081c512ba25bc8418a050cc629bc1ec87c7095f143428f84610a7a1cac6c58c9913050fde359876f0865071601088250cc600840df896e804319c401089bb0ba612bc6d08021038a246c2ea8cd904921de41fb86d723c6264a257c0210fae15fc2578021037e1a744cd838921ce3a640be83bd0a6a4594787864703ae2c4c8c4836f159a3c9238bc1d71e920e4400c85e522ca462c8268acd03ce0dbc8528ec51ed11a7601081fb13750bc617881cc8cff3c443608eed1e0115fe01087d70ce215fa300c60105b915fe25785d321060084502851f1e8211842bf850f2012088449046718cc6174e01081bf133512be01081bf095e07122bfc17b10c5152e805891a895f198c4cd4451a4aa369c43142f19cde3c02146ce47186e2d3a0e2c02102ae20ca010c021051a1d2c0e242cf99ee3c54852421f9976073a0e2c0210cc6087c0df8021051a1fac1c681c503d62b04502851f08c22234287853d22061cb20e2cac1140a071444689e722061cb4582421f8042198c1468021037e2b0410f8a04851b00840df866305e1099e22d9278843f147c024c7eb02f624ca010c719043e389c82884511056059c1d78d87057e420c09391ad1146143450d89d5073e147c0e8894f1432170c1c08249043a36ec23987630ed61db47f186e70daa1c5c37186d30ba60a3425782cf220a099c0498049004219c2228c3a70a4220ac0b383af1b0e389c15f9083024e46b42a5865708a21ddc3bc867f0dae418434e857e90570ebc6c38f0101a2035407e8e1c8d3b478c4a4454b824e0ebc6c382bf1c4e152c31288851fd2249a2bfc8871fd224a22a5c3af1b0e0afc841812708a320ac7f4894a85af13244f3421f837e1c6449e895f18ba201c62e83af2106281428f83870a1e29bc1ec8eb908c20b5c073821f14310b5e82f8da51b32019c34e421f8a3e13242398c430a1e118429e872d1b2a1ab40e887491f5e416c8b48da7204a16ec2de85c106ca0b5c05180a1025204b430384510b7243fc2ac857f0a96087c33c4c5d8a1e20f46614ae38992402a4afc719037e27b449e87eb0a1e088249ec93d12be2262537c3af0586361a4afcdb102923fb40e2895789da469c887493d911a052481d84ed071e0714875835d234920be3958d8b14c120ae1d388690baf17542e183831fc610ca178c1ad107d04661d382490702143c0e8906d1c5a496c518872b0e5a1cdc2eb86250b8a1b8c35682f1023207820dfc1bf1359209e6378f831e9204ec2788a6e904b055c416481d835a20aa3a5c3bd0a6a1d2a24ac521114506fe0df84950a6a0ef438c874b9e1e3a648b280d119763bb438dc07b039d1c660d688448d7349844a546299142132444f41279b623fb405980ad024d155e73a814d1cea061c03d81c68a7f18947c7871920c10a8e04d850708fe15542ab86291e4506fe0df82a30a7e32d43ea84611db637dc71c895f072e439c4ab453f837e0a8c4ae83990a1a1ae2151c2a307b2071438d853f103a1e4c1bc83c90e961bba40ec1c51c761bbc3cd874b871a0f041638b448e370de42868cb50a3e) (ReplayFast.packedGroup 6 0x85c49c861f075241946c682690c3605bc491421782924a0c8d892331982069c625404980921c64022819b02920e3c29b8db125060eb462584ef09da3d8c0e7804706ca3a4c01482b71bae20f4235821724391d26291853b0e56363c84c89be8e7713246c689288dc7254426489548c3f24d4264893684971e1c49c41e391ba3f843d4416f82ce3cda022c04502de02fc456416f849601140b781e30f2221b47f0886483c7092c02281e30c3e37dc4a841e3870a092c291804502de1434144873b1fc224e449a8dc11056057c0f181350dc51cee0b780450f791b8e09687b28d6b2b9449b424b808a21a4022824b1292187e1cd83850a461de2244c3850d5a365489c81e0849701140b7824b09123f8449a84c909aa24dc425892e8913198c3dc424b870a148c022816f0a1a14ec39686ad1b2a078432781290c0a092c7f0893284971ee43a58ac30f6d011605f824b091205bc3d58fe111be143416587190a3e23e448982a511b10026291853b0e56074c13483490dc6011400445dba19a18c476e85db0bb2444c5b591a30c89122612584398a1a148c165cb6f0a75092e05f824b10b6092c0b780bf04be0b2c36987ad12061dbc7f086f51caa2382165c0bf02de092c12f84c90f563f84165924b11c610e4482918685971c647f080bf122633ec21c887711bd097e47b84c909aa23e442588ea8497092c12f816f0a6e20443cd424b8cc6143476c824a84bf05bc244825f05120b2c30f82e313cd187e38c84c909aa187c48982e313d1187e2918dbb05c61e344ee83a10c3d12260b7825f1fc20a24165c8010a46057c2e188070b9220ac81891af014e1ad212fc66305c6092e4f384c909aa277442589e882df1f2c43487cb04be148c28684890a761cb4395915310ba05bc502824b05a627f41d98f791271092e291853b0e56363c84c872d1b2a24b423087491b4e1584049416f90ba097c3e5850d09121c6414484a3122641441c385230a761cb46ca86ad1b4e40b41c2905b1f5e158405180a1059605bc49689290752419471686070e7505be291853b0e56074c1d0826906921b8c0b78a8d0495217612f87cb22a62172244c25f0a1a1f2c434915309122176331893289130b7c38c81a90a460e14230853d0e561cb46c786ad1b2a45a46d3848912a246bc08b90308f97361412fc0bf115a03ac3e580bf2006217412f87b0927b0c5c1e449138c7243f242ec85d09921354502885710974334318884b1db91f2e05f87ca909743c488947b3a35e00fc8184723a0da2c1443546a7968622aa31ec1770d8d18be6f6884b045d12ae1698fdf03b632ea02cc059233d0ee62918cfa83b7076c39140bf817e2bd4255434f9c22060c0be8a3909f23bc406c83b900f63bb435387b2817f02fc1dc87190956439c32e8f0f01b6037465d830b069e18f47b786450c5e196c89e82c9055d18f6255863d1e1d1b66164918e8c7b1c6406d80dd043d12ae05f905086030c0477341fd94c2279205fc3b90e32361c76086630e3202fc6d88fed0292255a05fc7191fc2420c1dc8a050a3e0e1c0eb853703fa42cc286883d08d602fc29e8b9d0e5a365431e84ab1bc2220a31ec433128d12ae50286250746418c003845924d2190431e859d0b3636ac11841fd8772361c1c3836504a60a640fe8183197646540e7409383a614ec3958d8f075238b48329031235e16b42c1861d09561c3c31380930db11e36219876f0f1a26fa3f0c17b0fc1226e1cd90df248d21966fb8864905714341c2882a912b2c244934887914a36344434877862e461a439c51f1e5d21866f6913d1097167426148499b5e318a0cbc521032d20ee7038ed09053105c6b746118c2242f240dcea12325197630a86110c7e1972408cfe10ccd1ece6da918e8ed70e0428781e084ab3b5c12a82b08cbb444c8524255855a37646eb859704a90b3e03082ce876315442a6863c86bb00840ee80e1076206b4331835d0cba205c1c388491b7a25dc409465d86ba39c428688490cba29ea1aec35d102d1d3665187888da710cc45746cf8866229a32fc399184a1d3487d43b181c2077401081ad107e0ec440b83990a3e0714264850d06f238ec86f86ef214207d4356811710210ec641f8f930762071432ec4c910950ec61cc851f0a1a206c1bc80ee86bb20ec6c6884881c3077401080e10cba23e432f86cf070e32d415f8d8706ba0ec490087b30a1a148c4378a1115aa282a32fc02103ba038432e88f90cbe0e1c4a1850d0e6a081c04f8fed1135197e32e86ce840f0e0412483a503a636ec3b1876b0eda1b8c36986970596441410381e08cbb038400d882903ba218432f8663191a1972437c89d0baa330c88c889502ce494a32ec5231132282432e8a0290c320a40ee850d22e61fea423c50d22e61e7440587bf0baa0e142e18b0a905737040f04829804223ba147c3a7051e3042412cdd10865207603d8cc88f9f2a2c0e647cb8f5626bc45647b18f62217c80188b48e6b092439a84328f87378c41447b3a0e632d20afc38502bd1d961248fe48e13143c285885c81c3038450246cf835a211a30fc0810c3d1a161bb8cf915da0f240948efd0dda02046c78a5d039503860ee802113be23bc34280e08d67421c8c140e18a460e64286917301c2096c36788988d0b006c646806f11de0e6441e850d0d0a1aca36bc18f0a79))))) (q (q (q (ReplayFast.packedGroup 6 0x3be07780211baa226210bc60b22ed03be2858a4b069e03640cb889901de085c15e824b0222144c22c900681df226452581971de200244ef850b0ec203bc50889b1139604dc90b40ef86ee142c07742a78cc6279a134cd8b1f1e273a12fc3351af9092e8418009136d085e10b813702a9085e00480211c223bc40b382070a7e264a103c0091365066e00487d682ef13245024173830a07345a8807b05b22eba0b8cdd31fa505be4348fd90ec61b54442839f0ec905562648a2e82333b1415341178a3e27a2063c77d0dea3f52060c51f02e502fe763924d1bf20302053c14d008b01fc0e740098a1a0b7c02280bf0272029c004802111ba0e6493040bf814e002416f804501c2008409c87190cc646b408b84c912061b4c2e185d5074e0e0c2c540a780120b7c02280211155002638c8009221a0b7c38c8009008a038405384cf099202fc8349239010227d205fc0a702aa046416f8009008a038425180bf05be038409c83a524c213248b987ec814f031c0aa8119014d031e0aa811905be1c640048149071e0114070851f094604e40b784cf235a031c2df923906ea020432f89f6818f132428f831921da1adc6c78d950dda30940638cef24a905be0aa811905be1c640048149071e011409c83a501c2147c251921f04d214ec0bb872d0e6e365437a8c2502de41a42df837482df1f74677909c82ab046400482df0e3201140708155099e13240b790692472020449d416f85be011407084c90012128c09c816f017f39c405f416f8c3e07943df415582aa0b7c0228139074a0384134816702ee2aec493415580120b7c02280e10e3205540b790690b7e097a0b7c2df008a03840aa84c902320024251813902de39c412581e50f8236343db416f8dc6187c7ae87be82ab046416f8719001205241c7804502720e9490f826902ce05547f68d9d015a02cc0b741558f822bc43dc411985be1c640048149008a04e43319283013e330439a819a822f147c16540098a1a0b7c0228139074a1c64070821700120e842648117235a4984447411785be011407084c902721c6428f8385074a06a40f18dba814f0b7c0228139074a038428f82690a76059c0bb873715761bd461289be8013198c10b82df008a04e4070851f0e3206a4103811906220024053888d0cbe2272053c2df008a038426481390e3206a41c281550e3246b44f340098a3e14ec39b86f5184a002444983831462171404940098a3e14ec3968d950d5a1cac1d2826902e20d240668249070a2d4c08b80a71b4e181c00443199016197c3f6411985be01140708139042e081c08c84c90e3206a41b28385235a0c640aacc251b8a055208cc3a50a3e09a429d81770e6e1bd461289c502322202103c21705be011407082070756133c264838705be1c641699201008a04e41d2884707b2175c45243d985be1c641c382d32402011409c83a501c2147c72c83d914010eae1d582d3070e0b7c09c83a50e32038428f921f04d214ec0b3872b0e5a343c5428f790a9225dc3cf45499b121522103c2df008a03841d084c9042e1c6409c91ad070e081c44343a185be0114070851f0a761cb45ad821785be011409c83a50e32038428f84a3042e0e8455d816704d207d46c786ed0cc61c7c2c743a1842e0e84828458fa35a187a2abcdc912ed0e8616982df0e32011407084a3070e48041d08723160a1b8c72c886a87430eac1c382d30e561cb47bc897710d9085e0cd82df008a04e41d280e10e32198c10b91ad0992128c30f87931251085e1d2851f04d214ec0bb873720fa248a0cdc2df008a038409c8719235a0e94251825f0336085a1b2c2df008a038438c91ad110d0c661d089c084bf128c39d86e2842f29ec4964117870a045a0fbc17b0f1d078e3b1876d1b1e1a5c0f141558a1a0e6c2918155022e2b220f1c1f5022f363c08b81f6817f148c41e8c31140a1cac39b8d8f0dea426444a8a052132148c3f086b4809300042c340458e3246b405f80490e3201141b28217191a078c455850d16de0c6412f88730a750c66286831724c1078e10b80eb017e01240f14217842e02fc0248719008a14341b281490aae163c502851f0bb62c1418c853c8bb71cb439b8d950dea461c1cb86ce8b1f02fc38c8045029201241b282170aae14342ed883d10ee1bcc3758cfb0a79155e3d088a708c20e5c6fb8e39116a176c4584217817e012438c80450a1a0d940a4838f0aae36c4331928309de13b410b8f63039e072474980470b1e173c3a48b6f19f61b5a3a4c7a1114e22d42308b0c8aaf22a42ab87a686eb278c1ba83a11389031e1d089c10fba27141c180c687430e846c68177216227c21bacd8d105e2c144e0419b9b1a05dc371826880931c64022804903360d941ba87191b62142476c437592861f14492436582920e3c0ea82d30766206c7e7419b80921c640228c8d033614341ba883d24f5066e02483c10e3201140a485db191a066c1cd85230a1a0b241b28ce50e56184641e853c86cb0de47a987c080931c640228149071e01247f680ad016646940b7d0c700ea073a024c719008a443429181490092198c2ed8a0502de0d943a484c902f61fb21b2c7b90a82248a0b7c3bb0c8e05241c781d505a629b47e791850c21012638c8045017e44342918049140a05bc10b8b6f160a14f423087ec82df011450280bf0e32) (q (ReplayFast.packedGroup 6 0xeae09b85e286eb00242e589a7193903061cf80c10a1a0dd41d5838b0cc628447f7857f13010eae004839f075614341c583d90cc6283c7f784398afe25fa1ecc52302aa03c40948670875714341c5866313663fbc2bf81dc86eb006400488c911e223cc0aa851f02520dd407840c188720e7c33180dd01820e7c28680190012492c1d583af156a020409481cd02fe058c01884330ec61db46c586eb11e614e40aa84591206044c7e982bd117d0eae00c83aa81830e7c00c8009074603041d7866307550ebe42b8dd511d90eae92586a48183233c46680c1118d0e8e55a8081237a073408d81a6851f1754147434987520d242548f9c873f277c1cf893e874314f418e872c873f143400c8ed911dd0e1e18c87ac86eb2ad46754365960a280a1a7c51f0fce1434267853a863b365448d8fd912910c665398b048623234c678890285b31d4c45e42cd87520e944b942a78b462092152c17f1cd909ae2388ab28257400c3d5401f803e04ac3b18d8f0f65072e0c481ca84d325f42f78a08840f0ddc103425f8c660262103c6c709521af2102c0191159066e6c78d8b15ae46ba0bbc009123505ce19f8ad282330cd431e40ef867e09aa071c01910b5037600c80091195026690983b31cb6005a00cc16f0cc605bc1de853501de006406e91c701ba05bc1de85350c8e03bc00c81d700120464787818723d611dc25f820519a601742ff80e301322eea08cc0ef107a2814004839301de03740b783bd0c8e075c29b846b0b960b146938f0f23e205cc32d81191a5e06142548c1282e7290c69540dd82e6037400c80db1bea05bc0bb9265005e127c31f91c9214905de06e801901b647b20b9cf0f02df05bc0b9801902de28146588a0902ee277c44c8adb127d05de00c816f01de2814286800916ba14cc0c38e970c362824290900f072a195c3ba8d95210e19420b9d083140905be00c853702de4214333416f81de20f429b846b0a3e002428685cb02de14f46318c930e5a472c4d3416f8a1a03bc41e851f0a7a1cb45ad886681df03bc74c8f0f01a23bb403d8019077a14d48b291ec81df03bc0b889c681df006406c816f01de300c4508a11128614840e8802106fe0b345e6898081df14dc077866682df05bc0108a091f1e1dd41d182cd00420dfc00c8c031b2a05cc0e886cb0b32092449f41738866219a0b7c16f141105c6778817281b3291c06c416f82de0b347c787770dc218941d18e1102ce0cdc18e416f9f1e1df437a83a300120084077891b230e266a077c2bd15fd036623b87968033006456080ef01b2439c5028663107a272457489e081df03bc00c8e9902fa3c3c5e781470e35036606c801921ce2b043318a050992147c28589df06f230d471f40d980322b0457a8a050992147c285883d0a721cb46ca80d901e200643318ac1140a147c004899b1d0e10cc18840d9907a132428f80f1033500665018019141203640b78a0501de40448078353217213bc80b908322d600842908e8b0c36374c32b416f89922b6401040d9941200645258a050992148406c883d01e1036600489ac803303bc2b6801912922854077801902ee286421982690ec5006607780d9004215b40cb8019040e05c450d401981de05dc00c89c70992142c504862524b50066077817701b2259c0b780ef01b225bc1c583af0032262c29f816709c23c040a38bce82df03bc0b7856d141605dc06c82cb004109661b9898d04be25a20b7c0ef02ee0364010856d02de3d2c103c0d90ada261a0b7c17701b200840b79203138d05be0bb80d902de00820ccc2f312cd05de06c85e516e60ed42768b5106aa0b64526416f86e6262c12f896681b328e470880d909da13e40c1817d0ece1c846d1801681df05bc0bb82a702de002407781991e1d03be502851f02ee05bc07790e7040e09642c28637125109660bd886a840f497c3df82a50fc505de0bb816f1e1e00240ccd083077a18c421f83931d160964873846c82ef05bc07781770332281428f8b050e5a1ab42898663040d06660b78663111a05de0bb850b02de281428f84c9160a1cb435681990a260ddc80583118012439c48a83971ea506665028b050e6e1bd40cc8995108205ba0ccca05160a1cdc37a816f0012218c8c3839721ce21ea0bbc16f01de00244018b050e5a1ab40bb86630d7d05de0778803160a1cdc37a872d1b2a1ab40b7800902ee144c3da8df121ce1f420bbcfd90f2905be18c908302ee05bc0cc8a190622279a18cc17702de06640cb858512910c4656d8948833305bc077880082ef227c0b7c0ef02de06640bb85130d5a1cb45828a052106277a0bbc17706220024841899a862300243eb89b70a420024264854a840f002450287d315c6245a0bbc177210627b20bbc00902ee1ab43968b05140906660b7850b01de06641038137067e2a72103c00903362b6c48d4199801205dc10386ad0dde29920bbc5130fb641d4490416f833205dc010850b092a2234841816e833305dc18c802106e6142c0778495062238fc1e484c90dda228443a8869225e1b540cc8249223d0c661cc839d10f10c463cd849506e6142c4b58f5282ef002443e850b1496065c0b7c1770cf903be50180ef15ea00846ea80ef1e1e031457a802121ce05bc43a42dd84b23b1416e8bba82e70ed40b940ef81de280a165ca19139e092e7c78d811329) (ReplayFast.packedGroup 6 0x9cc09c821903ce154493f41819d6e100402ec05d021505de0bf8ef882ab198c41f41379dee14f208bc0d50e3103c609680211029035600f8041057e0e241e8839523c2198c0aa850f077203540788081156a0734094816703ea1adc6c786ad0e56077c0f1853c81e3010400f82bf0a6e119477e8c5281ab007c02082bf07124784477404193be01041cd868502a9010602089de80e717544f64041808223bc00f82bb00e602040788f0f1d322b045e380d101aa05dc80a8039156903c60b8801f02aa0ddc15d896b19f204a40c0819704d101ce00f807302aa0aec287853708ca3bf407881171582439c09b4117803e0aec0aa817103ee25ac8088cf901fa04a40c040f1803e0aec06c81f71e1e2dec06880d523d9010600f80410e2223ba020d05111de007c0398f0f1d322b048738e03018a034406a82cf02fa3bb47e8807b0226010408b845923da085c07889e6808301ec0208112826f04dc1cc81e10a7a147c6ea8a14826f143c131872d03c21ab41cb851312d101060aa8459003e01cc1be850f035214dc2328409040a399c1cc8cf918aa30ec6288b2b0a3e04dc020867506362742102c1550a1e0814131c53d0a3e261a10bc2d713d108160aa872d0d5a35fc0948ab483ef039c64a83ef0eaa133c64741f3a386428a0f1c09f08b2044a0f0c37d0e5a1ce439b41ad8baa25ba0c0c187038d05de776904e82af0dcc7ed415582aa007c0bb82bf20e62be41af815682ef007c0aa8389057e4784331817710b21434437417790ea007c6e6815593be226400f8f830a1237ec8398155135a0e6c10b8a0282ab226400f80b70722079c0948dfb1b9e41cc4138fd7119222ec4788155240623cc75688d682bf3d5c4b24157857e31f2064c011019104e60008270826b0e6c166401984b60062096c2df06b9038616f80e0824b0494300412b85be04e2071c1a902ad03760d481ac8193005439040738e22008200fc019127d00762249095089d006600c801d0a4607da00ec01d0702143c00f8ab502520fdc0f0401d873e00748428898803f006400f85af00e6006429187f524f101ce15a8009035200742408019003e032406e839f00e60824613833723fa0af407183a9030203f4084800323ee2b2c4b140e383a63b344bd40dd8702143c29189ab08660ea40f140c983e6006200fc39f003a421444b845b054d006600c801f02560e7c00e908501c5007e15a839f003a421400c8009051e007c040901b156a073409f80c9164e295c74240c9857a3854088845919f649e200fc0c923fa0af400f852104ce215c7f488b88193234c463852104cd00fe5538d9f002d007e42f86af1185007600e801f1291007600e801f01ba148c28580090f7a11841d0401d803e007401f8177073e0e2c7f78f3d121500fe00f839f0cc6253a00ec01f01ba00746ea8868803b148c004886302be0e140e9850b073e00743da84610a7a49d439685bd0d5a3654244905b03c2114405180a1025a120c313803f2062114c0648678803b00241cf80eb003a00fe3318920803b148c00e815f070a142c4158fd31b8240c48d7812d026a00fc82d40dd840a007e00f801901ba0e7c331870d02f5007e06e801f1001037606e8523003e07de0bd87fa81bb07dc1cf80dd0c163f642e187690dba098c0948deb04c907de0fb8d850012007c3eb8dd50f3507de0fb82b58cc60e7a0fbc00900320e7c00f82b506a2375417b81f6856b1e3c6ea87a284c70e0c10482b504c50d4642985850a42198c46942f78a42148c3d8428f9ef630dc0e740c18f9e073a00fc019073e007c33180c10a1a0e2c7f782f68183007c1cf828f156a051c09d80810b960e2c7f7800901823ff475680ad0e0213bc27687c31c1a170c5a540c18182007c1cf850d051e1324331838b1fde0d441ba83a306f63c6c3aa8b0a87470e7c55a8147027602042e5838b1fde00242e183a31ffa3ab4056870109de13b43e18e0d16950e8e1cf866314350dd61cf801f0cc60e2c7f7801908661d8c6c588fd19b222f21a8c081039a059c00c800903ba232487a89ba851f00641cf801f0cc603041c58fef051e143417bc8f10872283a147c4d50a1a23a44fb857f12e9060629181cf039a04a40b38ea30ed5007e0c0828f05ee0e7c07586630a1a227c00f8ab502520fdc3b5401f83e628042e18433105615fc00f85c883e7148c133418181820a3c0f982f7073e0024331835106ea2ad4929812902ce06040b180311baa020428583a3086615fc3b18d8f23de031408582bd10e90e8e2f1888886eb13546ea8896851f006447b8019073e07cc331870905ee0d4406084d5075e020455a8009039a06040b1803707b20a3c15e85cb0b862da20f9c37505ee0dec0608019001218a46ea850d0a4607cc1d1826713fd0e8e26789f883e7020429183a3156a0734094816702fe058c01881e10d561ab46c7872d03e614f40628e6486eb0e7c331801905ee030421987631b16170c1cf800906ea23fc48184cf226e0ebc45f8081156a0af47bd85cb16d10dd626488f285ef006400488cb10fa148c21982670eda1a5c3b58129156a2692060c0c106ea11c411582f688e30e7c15e8c5486a33ab489792510102380217bc009041232f410a8c2e851f0a3c17b8fe9116d0bde0e8820906f60cdc1a882f7117d0a3e428828f10a90f6642f890311b6))) (q (q (ReplayFast.packedGroup 6 0x4cc02480211065006e00f8049003601040424021996a134406a401f8266012400c801f07120ae401091e101ba0a5446440dd809204cc00f838900320ae401091e10a1a006c3ca8ed310a50086010851f0266006400f82b907121434024801b00821f6c53c887e819b01243eb408581c6203a024c1170e32012428780210a3e007c00c8085019a04ca042c049010a007c00c813305720e2414a91e10f51033615c838914f1012600f80190092373406e850d026e0332024c019003e3734020801b11261434010851f009209c206ec01b0f35035600c8cb505720e24765906c819b006c4464049808211843cf401b8082038c422801b009203540668019003e2e8c01080dd0a1a0e7423090630c4a235a06ec0f10032007c126839101ba075407040f1819a008428f850d024903860a48587000238d2066c019003e2e8c0788461019a0382078d04b210a2372070c0210a3e006400f8ba3008214f43958d8b1b9a239a066c019003e2e8c06688de81ab01040248019003e2e8c47e404980361434024801f0032010429b84610962199a024c0210092150402089cc8093035400c801f0722075402080e1136605240248db881c30e6c010851f22d9035600f80191b9a04aa066c2b91785006e08b87890042021400c81d5003e2e8c6e6801b1bee1f4c3d391271b1a1f72042c0411411006e0788019003e2e8c010801b073a092c066850d010a1e9400d8e2301e1021600f839103c602c483f814b0a3600641528099010a186c0e5906300f249a2066c0211c460e1a00dc0f10032007c5d1802104c603343d340198082038c00d8019105a008600f80d5196900660b7811701c20554230851f0032008429b846b025a318c395872d1b16472c5cc416f8266045c28f801b105a006400d802105be14dc00f90850cfe3c4441e846b245a031429e87310d321f2463180f7109209148eb8c9082ab006c3e441378a4204961ce916c8037010407180e103f6006c08b87888037006c07083a70082035492f883d192e1d5a00dc01b108a00640aa8a0501c242147158364803704dc42280eb003628140708019004204941b287370dea055c9178220826f045c00c8021026e0c6440081250f110556841834c826f32d4020816f0f11038602080e301c2006401082df022e006c5028319026e147c1bf850d02aa05d4230853d0e5a1ab46ca8ca122d207cc3274175808222720aac11701e104de0208a0e825701044f240e182560494070412b8032008402081170036281418c8a0e8033045c00c40e18082213a049cd950d5a416c6d38093205903366c6839103c602c40a587dd054a3ea40e58aa700aa0d3c06f872a812702842b086cc8033010441c87a9003204ac51a80e1012603c46c680cc8267010482840cd80121c641c683b70fbd024e004825b01c204ac38c852301e23f4c2ea87750ef6446435d86eb02ce05d48188b05019a19a4625879c8033148c00d8019146a077426b850d06fe281429e872b0e5a365432786510c1204cc0cd8092826701044c140198f8e148c078850d0036200c020828f003204cc3ea8c9706323f4c88c87fd0eea0d240ba9085019a19a43cc41338a461fa41bc85ef01e301043ff406f87223ea46e3404181e201bc004871902660102096c83d18610106078806f0e32085c3238009077643cc0968663008232d441e8ae915d6235a099c65d03cd04b61c681db09560b4c2c38fdf0419037606e88c9174620ca037c06f135903c608b80dd00de0084099812d03ba03c400f8cb50a3e0e642868379031e38da096c06f03ba04cc0f2806f03ba04cc09b8155071a04b465a806f03ba04cc1cc90df038a2aa484c84c90c0a1f7c7d587fc82ab04cc03781dd03ca1f5a09bc5230012007c40f82130f0904ce037866302660354096899a8267198c03780210a1a237c03781dd22e6099a037c0dd026e01bc57a8132826f07dc09b813320de3c3c062850d02aa097c1e6817b0a3e32d4411406f822e055409983bd03ae01bc16f86630c8e3a6478781f704be09945028cb5087e405c0c882dc84cb147c0bd425f826e1e220fbc13703ed05560aa81378266085c12f850f0cc6010400f8cb50a3e20f409b425fa1ce198c020801f196a14341b9851f00de1e6c7a98397110504ce08b813283ef01bc4094133842e097c65a801f026607da12fc2170a3e097c3d4817b00de216212fc51f0a1a0dcc1cd8f530a3e143412f806f0f35097e3c0861082f71434230813680df045c06e806f00362812037c51f00de099412f82a702f62082153c06f04ca0a3e06e878884bf01bc1328217196a097c42242718a7a1cdc37a8a6484bf14341a09235162104966fd801e80df01bc0924133a0de2baa092c01f0e3101be099821706e60b7c037839120fe281406e851f107a143429e872d0e6e365437a864f0c0a09c440b8b0703c622ec0588e8905b6097c0924271907a143429e87370dea0dcc19f901c826709c403782170a1a0a3c0fb8133068232bc457428f8a1a0dcc291839b1ea61434930801f0f0604cc3df4271940a147c10b850d063223c41cd83731ea61ff2133c6630fd509961de853505be191c00f8ba30e2d098e18c87ec842f198c4ef42059b2a415a00dc01b00de007a0fbc01f1031079e877926483c7146c90841e180a6067a0efce831ef607a20cbc39103aa) (ReplayFast.packedGroup 6 0x173c09982b101e20aba099c22f208a15542a6859d07f5016600f81cf039a051c09d8149073a128c09281a70b9e0162095c0210cc200fc063801f0a32298c07980dd025601fc09981578a5e3aba099c37311fa04662938119026504ae251801f004200fc06385190cc2073c0e681470276055c8d8812a82af069c0a4d0d31e3903ce0f5900120360d4c8d88d2d0db1031e010803f0cc2007c54a8dfb01e6031c09bc24b02670dcc49e86ef14ce2722092c52502ad031e18b80c681e700846fd803f0cc2037682b87631b1607f2063c31107ae275201fc01f00420374292803f2002052c0e4816703d60dc428c8dfb14c60ecc7d182c92366173c079839d018e1962079d11911bd00fe0108fa30cc2146400f803f08d203cc2e58a6303be0b24092920d1a5a441c5af908716d104961d98125055a0acc6ec8dd71f1618643228327039207340a3808681e703742928021003e0ecc1268fc50446062490981cd0c36014415b85cf0caa1dd43be8d950dea415c1b9917c807f03742928021003e0ecc7d186610a32128c0ea813314c605243ac8f77028e04ec1aa835b007e3f7c0ef82c902de0314704883b01e604dc5af81c3065a186c0b9839d02aa3f720b9c8df20f608143ba41378766150c28385fd065a059c09b8d9311dd04de46f91ef040a1ada079cfdf1f463824164803f0b960ecc843813702e6151c27b80f302ea05ec2d386450c363f743ba8d951fb21ff20bdc3b321220fac12b84490552070c19441758c5a180a079c64301e505ce2a185070bfa0cb47b98b6882df0ecc04e82ad056616d481141498042146400f813314c6037429283b31f46198425181d5246646c473081df059246cc15682550b9e37642db8dd71ca211fc30c864b0a0e150c0a4839d02af19640aac77d0dea47ea0a4c5cb02aa05240a383eb088e16841e388de82ab04b47ec87631b163fc446e4149839e2f4c00182ef05d2354209bc2c9198e1ee2099cfc50d623d240588013007d03760108fa30cc203740a581eb03920dc40b388fd13da149c19f86c681c705cc45a40dd8042038c06e86610a3204ae2e581df05922e6c4a341258766088c75a8fde81c7008406e8fa30cc214648d88e61024a11a40ef82c901c640dc5a4412580423e8c06e91b11cc248cc28c801f14c60ecc33084a303aa077c16491b3055a09546ec8dd71ca211fc30c8f270a3a150c1bf88fd01c627b453a8b49169a000c2238641000e12a425286c705d6322a071c7f102e61f0206ec01f07660e447e286b11e9202c400982230312484c01f81cd0c820c541398230819b00243b786f51612253200fc01f00423fec4ae80210cca00847fd801f01ba149406680e31de611641d389a70be1033606680dd00423fec00f81251eba232a092cffb1335037601086611ff6007c4dd40cd80423fec00f87d680430024503401f8042007c7d18ae701ba049433080cd029609644b8412581ba007c0108ae71f46182c3308fd90ec61da46c586dd019a04a40cc89611f1e25ca06ec01f00423e8c25180dd024a04ac066814b059504b62e18940825704942518021003e03747d18fd924061d8c6c5913713a9049600f802115ce277a08bc743040203c61a990b8819b146429787591ec20f2a00fc009003e2622021c0091299007e010801f0782199c1cc90e71d323c3c0b380c501e2480c4ca86ed0daa1b7c393861b214a173c1498009141a37ec4a2401f8012008408b8667210a007c06680431f1e1dd46ca91da819b00244ec80cd13ad007e0c2801e822f002433189ea81e300244e940e39de63f1435880b108d2004c0c18aa70399037674c817d077a3c3c32385190a5e075487490ab20020a8a06ac47309961232042c00911f5008604280210782035406e8dfb058a22ec0a58759013e19846fd8e3b15022efc37686ef1b16098489b88b481bb00240a583c106fe436c4608dfb200222cc162809f0492170c8cc86a105da296c12e40d5810a22f4010808501aa19840ab86ed0dde362c6ca8fd9226e240a06ac00921b633c44804085810a00841e0837f01aa19846fd82c518aa0e6c1e486ed1b1e066c31a90a081ab00244c48085004203746fd83c1058a052c3ac809f06fe0354330839b03a631545df83c90dda1bbc0cd82610f810376293837f1f920122042c37f0042021406a839b07921bbc6ca8fd9130902163e4808501ba20047ec87631b1600841cd852701c61a6c0e98fd31d9a1f02071cfd90ed21b743b18d8b0c1611cc28c852706fe0e447e28f49079600440098129091a0bcc26580e3007e1f92071c5ef0ff10216004802110121f347ec80850edd0376004866110090086010866512de008433288dd0042199406e80210cc2308c4f640e18b8624c206ec0210cca1fa2010c0090042239446090850cc6240448380cd9fb214941684021819a0024010908513d5008606e802101c2002450640e18012198c1d280cb0a4e11cc7ec87631b1e362c0fc8167039204a424684a920f6284a06ec00906fe1fbc3e687af210a149c3318809101a182c2888f911fa503562938fc8819b00244c440858dea055a024c0091009010e0048a1c808327b43308021801227aa00fc5e509da0bc4380401b86a6080200cc24d071a1b14021827c8013006c00480191bd204ca00dc117003e006c06680492006246200fc01b003e)) (q (ReplayFast.packedGroup 6 0x115434842178a2a0744376826b0ddd05f67fd884482c30e744b6413388ee11f40b040d9804227cc09980f90cc23e340738b1701b2085c10e8401043e080c0be810702123ddc09592270d1a3884111823d048a17543aa84cb143109166ad841b16fd08f667e8d6705162ee2111c223047a10445c98b5705162c6a11ecb831a8208e467f4223884e10345c48b5505162c620bec21d043e1d741af874302fa03647798e63025613c49138223020608a604e881c8447043406380330c8648ea10fcb1701a2040407e8ef3043e04aa10ed0110f2e04042778e62842f04cc06c821700f60f947c68fa3214e27cc07c866101ce08741118eb71f0e40445798bce8447088c6908bb5081603fc693421d9a3a339c2ea821d13a9088e20f840d1a3e33a469280ff05162eca10bc13301b22c5c4f982171c1e3894110c22116e22d92110ca3d084e106c68940d99806036482c812a842f27cc08c8b171f463e343fb82291c262d020f8d1f903e234842188d2283e3106c20e8d30826719944ef4127962e14bc28c8715028e2f3c53e41198b4627ca07cc1f10231010e32983c1008621a41c78133042e049c7c988450442199c7c68e9b121224440b680f884430de41ce85ef09ce149435c40f992122444487862501f1085e1c783790ca60f0450285250bde199c28c890b21723c72099c8ab008621a41bc839d07920de429485ef073a1bb46c78d8b03ea3f740b3861b12163cdc0998ffb128613ac422404386f20e740218217115a0f2416986ed0aae1bba10bc94b08ba32fa021c3f3042e08847c680428443243489b894a842f0e741f98a05226e14947ee86590c3a18842e8890d0a2a0e741e082c9245645dc56e86ef0c0a16ec2e086ad0cd645a482d86f90252027c1ee830b1e42313a07cc5250dd23f72060c0f90181084e89e8e7b045d08366198c6904823292103c641207908160ec8e790642396a0fec5c3128d07ee2e1886683f3170c45541f786ce000418241f3807a2c9a0f5cc69167206f464e41e795ce00820f2c03907d5078e1bc8fca83bb110c01783e883b706ec00441cb884a379c37b400980121bea0e2c00909bd066e00484e28333002426e4197801213920c1c009134105ee004884c82eb05d40bd8183046e305c2538d428323341467182331a9d063e51484a7048229c20c2ca771606129c57d418399e6129c606417b9a9608dc67a4175999a1a546654095812a03e48ef40598a3236c402c4173868a0cf43ee417186a63c5a0b7c057080905661af824f17c905566328b2d17ea07340d988448293146481d413782560082099c009125618944a9412b8cc204960788899024a04ac6dd876f0dea26cc4ca88f502e22732095c0f105c62262092c0f111320494171839d1b6623e44db8171066a272a092c2e31b761d8c6c59137023325f47c688ee81e303c450240f3a2a246ba078ca09113203c44d681711f1a03cc89b8c9881e70e740aa40f1927e23bc4d6852501c60aec19f820718a9038e1bb8268819b385408840859d5a10ec928405980b2277a037c01f010a281202cc01f140a016428c804500de021680880f1201d01be022801f140a016429585191d1a11a4042806f11dd0216022801f140a075487c81eb20023ffc1f0835b1c62123a037c379073601bc1e4831d0ddd01be1cd91870dde36544d68fd914050166022801f140a01bc5608059010a033487c408581c60212037c01f140a03cc5258cb1202e01ba079c045003e281408c80f321f1046600480e3120e23448a3890081e700244f58379019b002430290c9010a033432640e3819a00248ed89b8818f34d40ac80c712b6108c6b140c7885e427a02cc009123d011601f8665003e281401f8dcd23a640e4788839103aa031c1e7819700b2159c022870109de13b4071818b168e0732071ce5d159a0dbc14284bd0bf63d1c3224045a072075405882770bfe011202cc01f140a00fc6e690391e22420c02c8ffc818f002401f8dcd003e281411590390cc63c441c88af906be038c23780c701623ea482491ff01ce01140e6864100ae08f48ae897881c740e47888ffd01c602c47da8f1881c73c441c8903915f23ff41af9046818f3ee478c405981ca1b0201fc01f140a3d2402c803e8133313461d823b18ad00fe00f8a050c7600fc3334045a092005c7fe84c3039a0ff4717403f803e281401f8099174609347a483910a620eec76e846d0fb2130488d9049008a1b0204ccf49072218e40c680991e6a02c40f6406f801226244dc8a172406274a01fc01f140a00fc3188f490cce016628c8e8d1f8a00440098ffd08d100fe00f8a051f9a039400f8a051e920e4436090490986401479a83cb007e446c02b801f140a11a41638e8d16920122022c24d0722007c5028edd1c9e39842ec90330d1601ba01fc14702761fca00fc009003e3fec503401f8042199401f8059018e008400f866101c6232c0ab8a7f028e0112071c9a70b9626cc64e819b24b9031e010801f152a00fc46586b101623d2433089b31b1a264404c861b197d01664cd803f80421994010803f0cc2128c063805914fe03cc071813701b903ce0a59001236203ca071c02100b229fc063803f0cc214644f281df05920dcc08c80e281e71d640e49233034d01660108519003e031c531803f0cc203cc06e82c902560e7402c8079024a) (ReplayFast.packedGroup 6 0x14ac203426b80a645143af819e84d310047ba81cd2369099e0e781a51089047e08f8123038d08368da820c838f071c10642658a0613fc25984b50665026e51f84570136042a044c00f00260222087c0031fa23854087424f849e315a131c2d902d61d52074c015002603a2063c0c7089e27ca130cc5918ae097e2f68c52843b00b402b8eb704be0e3404380891e62087400b425f9c5e1534702425d825e04c448e425980be0caa038c07113e5095e1d890c2803b113400e89f284ab1a344f9424f98a617ac62d40bb817647a2125cc5504f63272124cd91235d08b61638a950591030619d839d06f22af4060422b8d4e1ea2106c0a71089079619e898e83070d141a18182807f3eec7fd803e839714ac0398046835f0f9c94283e483573e3401041618106022c02b844681832ac4688919d02c21d442fb85ad0c461832057c463015d02ae0d786c681231eec71740238182211200ec01d0122008c0558b8282a3054427589ca818302340d240af815e02040608110827b34dc2f48d388273121c0e540af8102118c08940ab812210545c74091803a008c21584131709008e217842d105100765c68ba90862106c6b640038042198415d81ad0cc20aec073800303ca31ec057801d192a04240d5401d98d62a6c15d825b003a2cec11c8c491fce017c18f83251c4204e4742401d81d6040c07e805317422eb4011809101561a3c3498e490dfa39146538ba71c420072057c2bb01ce05fc0f2401d98923cec64440039f76007409e8003015e17340678f551ca6023408e838d060d057e64f8b3b03663002057c15f05762aac295852d000604f405781e51f7608340d582d90eaa05ac58f8bfb037a2fd2106c039003a068475487411cfa125c086838d05a609cc18341ab9b2e327a0bfcc01193e06d4635415f827a000c0678f070206091407e89a90a5602bc7b982bb0a5a13b401c80731f760074322913f02be0e340bf815d1d563c7c1f3873f076105fe067811d08f243420afcf07238608c2039c4ef1e55000e0af8f0700060aec0d591c302be191489f8230800704f433081ab2386057c01780fd03ca0aec15f85790c8639ac746800307ce01dc118822d0e52039c106817f04820d140398ca682ff05fc63341ab82be04f487f81ab0c2e2d320d5c02f1cd6151c27b849d1699057e0d281e4827b118c7098107021207947dd801d02be029c01c866f1efe12441f385170a9e150c2b3813d050a0d641c6850702b6005422b415f88c6041c08481e51f76007412483e50a2e336c70985430ace06942488e7d027a2e7a057c01d03ae14bc05781070202118c3ae81ff0406384c1af81ab076a057c66d851724ee065623b8ece815f08ac29781e50b9a092c2ba8195015e03440d5875c84972d341f58249807206920cac1e50492092c0ca424983ca0924125c039005e0692124c5790ade15d411586610c8a0ec480c8f0d0e8603ec0d5422b8afa00ec7358e6283cb007442241d9906a20dc41841ab86a644820bfc5ed0f1505562ba81e482a313ac0b488f281e30d14076c33d1379038e1cd8ff881bb05540548b1f01b306f45fd40a7963a029c0d581b917f5029e59a81af163d00760a880e3071a037401080d908c6091407882bb057e198407383bf039e073408d801d09ea029c136827b1fa242cc2dc806117dd029e15d80d9004203740a880f101c6073400e850909ea13cc05381cf057e118c33083bf03b203b41c6810d1b36093c1b78cb70b762b720a8c0f1039a3a7407182bb01ba008406c846301e20434758815123a60b4c0bf401d81c6037406c802108c6054407882bb1d1a029c0e6822b021a00747648cd107d508ae078802101c6036423182bf039a073c08d82bb0a8e2aac27e8fc1071a0374122826d04f63a747e885b9077e01848598bee82ff44241f5801c81c7037401080d908c63eec0a880f105760afc33082490456474c7468509049625ac0bf88bd130614a4071887482ff0de46c1817f067e1a6c47b8ff5141d05fe0bf887c8497039c039824b1f2e26f2125c87112e225641d5896084930afc0108fbb0491037601080d908c609147dd815101e20afc7d18b170cc2092c523813701ba27a2125cab5014e073408d8cbb179e3f444d4417f839e04a47fc40d9804203640bf88ee84473d340e641ad941217544be417f83b20aec7dd80eb12fa226425785290cc22822039c1ad00e625ca0accbcf0e8505460788021039a0aec15f866102a2116423180d902b227744f681ad11ba168c2f9415985760564094814b0042059c06c866101da23bc50490f50a52499c43a415182b20544010814b1d1e04dc0ec415981e2073a00ec01d021904f61b4870481ab276c4f089e301aa2662078c0810206008407e8109048a26a440e81590236047c09e821f1fae096c0ec817f01e1076615f89de82ff14ac2d484c082b3040c07e8109004209144d4881d03b2087c03d82bb057e088c0e4815902fe04841df8139211e03f40108109057e3f5c08181c900f609144d49049049304dc4ef424589e23baa0acc1591cc644a4776423d9e6a3a32111c21f039209e413780810ace03f4081807b05760afc11e84f109ea26a440e8eed044508f613c826f0102159c01080fd0206042415d82bf1cc6151c27c84fd13522074111c17f0242490a10fc6610041087612780af013a)))) (q (q (ReplayFast.packedGroup 6 0x404320828f0766198475681251f1607348ea82b70cda0e4c1bd8567152e00f2008c02106fe0ccc00185191ac2027400885a102ee3ddc3ac812b06aa0d4c1b88357028e0a3c2e58fdf0512385400b86611d5a043404780c908c6386c27f84551dfe1dcc320818b0c860adc301837b134e07e40fe821b044a156419f81d3073614a42ad82f1078a1bb43788d8b0d92196432b82470b5a17dc2c182e7041219cc3874177813a35da008c09d004235840088463018e00746bb8437021a1d64768814705f90046010851903aa0ccc77f80c704aa041c0808e011eee0a3c1aa835306ae0d6c15b8ee11dea004429582651c65027601080fd0206042403d80751eee04ac122801706ae02720a6c0bf108a053403a8109020603f4010800300e609140be881d197605da0bec2d3013a1a8c1af8357232a070c8a7414d908a02fc010817d039a099c6d28167031a062410982231dae05340948003003a172c09d83270315088e133812902ce000c01084631eea172c09d818a842700840e6818d1b4a0ccc1098463244e3dd4111825484270ccc109801d04470a3c1d986411c2d084e0e6818904ce05340c68da50006088c80a821307d5088e001822284df0dec0c54235846a09bc16382cd172109be5c382af1ae1011e2958ded008e293a11acb951af60b2c6b94223880217e419a42138a9a101c76883348397072c5c88b7d05be2e520e5c1cb1aca0abc6b441cb85c20b8c6bd418b8cde03520a5c5c3127d04ee1bf800306f607e40fd837907360f2437686ef1b1e1ab48f981f481ab03545c38b9105722df206ac0d51aca0b2c6ac40d585c60af46b840bf8042211400180bf01aa118c0409253156a09dc0e5813a81ab00842958333051e035474780730706052c32082230979052e133866f018d0356010852b06660a3c08481cd04ce062c06a8213053637b41a68297008e15542a68a410b26191428085030602186206ac10904ce000c06a813b84de2c9a06ac1091f79033e32084bc817f2114010837f0006033c0838103039a099c05f851902fa077c0a5871500c2017c00e864301aa169c13c40d58206000c7ab80d5046a04b206ac0030b962d2a067c84500420ccc14780cf01fa042412286a3103a0354095c13b0eb1035600180210212198409f808100ea01cc199828f01fa091435183871d6e03540d3812b0616190c16041a78666277a09fcc371ede095c7b640d581020ccc14780fd0042042412286a3103a01d40948b15027e04dc06a40cf908a0ccc010828f06fe000c0e682671d8e046c0d38e1500c2017c08684630cc20e3c06783950ee63cb41c4812b2476390a1cac64507620f9c18b40cf84ce190c0678316871f05f40a58f7706a60d5c15b8f8b1bae37642ca83fa8717375c15b43898006172c1bd8b4a870f28b46fa83148707008412280fd0206020403d86a320920c421c0c1cd04ce031c08d84da86ff06ac199828e86fb0ccc446437b8666000c0704375966a0b1c5984349966e0d2459a42ad9eae28b408940ab873a0ddc05541e38a8a0ab40f14373831a0d9631c8f3485830d941608c77056a3212160c2d7058231c21b2cc8118e60aec64841c1849a0ecc6dc81c082f7213c330817a86bb2d9415e8d1686a30b2c15c8b60860b0c1417bc2f705760b7c690434f876609348b8434d9bfe18ba0f2c1d9106e07921a4c2df165d0cf659882b9165d007e00f8a04866f0c5c01c8f6a82f305e40cd4319805e0f9c2a68e2e832f121474f8de5032d078e63b83191935046675b85f9022103be19b8003127e03e4108833d01de0cfc4d640ef804241dc0f186ef0de2144436886db1b2a1a0472581190c0a280c28c8073093a03bc4d6433d804214641c78f9302fa3ddc0838e8d068a0de40f185111e9e2bbc47b433786660a241474335a49a0432199c665004106ce5968c6503662fd20b0c161018d046622c846302310c9e2d89014864b0e141c1886886432c9c7c48e84863f130c21d823c863b0d7c8ec817086370a7c2454317862e321464d82b918ed0ab615682d705be323a156cc75055a31ca18cc15d1921046608c85f4835f00bc0d74317862e0b1c16f8c70862f320c15d8c74862b00bc1f285170c250a0e1c68282862314ac03985a904790c1668c8d23057234c217bcd17058e344a179c21f0ccd0bc66a68d3f057235120e2c4090389066e204819a85db10241ed4199881206620cbc409032d0bae20483f485d310241f842e3884e27ca170c42913e50b7e21289f285bb117c4f942db884627ca16bc42113e50b4621689f2859f134c4f942cd883a27ca165c41b13e50b1e20c89f2858b105c4f942c1882a27ca15fc41313e50af620889f28577103c4f942b9881a27ca15ac40b13e50abe21889f2855b10ac4f941278276049a02cc0eb00b107de1ad81f683bb15bc0ee40f981f20082154c00315050a9e28a8ab2854b06ac8d442a39446333a110c5190eb200ac39e40ab8a5214542e980ab153907c64f982211c4a07c20aec41f13e503a675880e902b90a5630a869c8527318c1708c68851f0b0400182c684f713644f9427988c601cc04084371d12051c1f58e5684ef118c04081cd156a007422780cf1c7909c6315847a84df15c486540f383fa03cc0fc419d8236067431c8e7680db01b44f9413d9a5604f469585eb0bda34ea136c59f00c6) (q (ReplayFast.packedGroup 6 0xcbc75f83290c8228141b381c10902211408b8125144a0124045834f00ae09cc12d812718ea043461741278882092c64d85ed191d01260568048822f00847dd8045108a045c06e41258d62008208bc0211f760cbc32086610766011412681170e8a0e2c10c411780423eec75f8a05008a0e448b08057024a045c6038c0904763012092c1b502e9045e0ba82410466303a086c0270ad20bb4381867b04160d0c0ba410981721ac2081c59700bb100c001805700b9010e021810306a2344a083c0031899040e021835105c62d8a080cc3b189a08e459540fd8006315207cc0030b220c3a01ac003005e00d2075c4c504f90036006800b00522d62024c049164503660e191ba81670b9454340ad80ce06cc0d880d8815315d45a640a588fa293a037c2d1057e05745ba4035806a044a028c93f014a2262022cffb008901260548b6c807f14941ce8d831fb900c688482a28037079c0188021007e14bc28c806f024e1d641e580b3015a3bb400d40318042012442281490cc205040a98051000600c45d58bcf02b22814135811108c60b3c0d580e700be000c5da80f880a303f4028884501a331340808b2a80e3040c0844049908a0124075807101a203f46268101837a315207ec1e704590346075805103ce2cac0688f090591034659680b7868a0792038c1e7009203ac0388845030631340358b2d17820e44152828e809301c402480b70041012603881e7009202e408440498092014428c8071108a3a5406891b101fa34b40d1820318fe39cc1e540d18092079c54a8173064209cc62640b7816e3a0c05981ab0a323a54080832080e3041c06886b100e2079c084c2c90d65041e06886b100e2014442281e702070b240358b2a81a3079c17940718042000c422852f0a323ddc3ac8a7d06a6034455c802b0226118c0388b2a8203131408282030e8617841e540fd8a3214bc08b405180a2014c510915b0eb101462978743040201441a9916081f70b2c16382b91656315c7838c4e81df31e465282bb190d038e717854d000608747b640d78006044a069c3531f2903260648b3518ea0af464140c9867a0b8c1658c70813b02746af8b770596354a04ec09d05c60af46b5409d97020ae45c5404386ba348200bc5451545004662a8c53057e3142001c01700220d1400185cb029631a200bc017066627a401080c90a12146428b80430666277c01085170a321424008837f06f2027447b86510eda1a5c662885a813b142466a404380220dfc00181f903f60dec021809c8193000c0a580210a56151c08484630006172c64e8b39055e0b8c1658ca518f21d3c64340bf94124204477409d86fe000c47b812d19a9010e09880e28067145444540318a32296200bc0430062000c2e58c9d0006172c008801702d6128c1bf8bff1ee631a40dd8bca8063004404e80210066118c018801706fe0ccc00180430b9605ac25180bf164a06f460c40bf83523a4405f80611d7639dc09180c9018e0f4c18583391ea9032621a9014817f06a40d082d31d22112400e856f1e5a0fac147861707660c2c73b805f0c820caa04ec0210066118c0018031043e004400b816b094606a41bf809d01923a4405f8449003a15bc79683eb0c2e0c2c3a0810c817f128c1bf8017002205ac10f80210066118c05f80c88087087c018801709460044001837b03fa491c0218d8f0dda3952064c0030b96307c0778c20813b00441bf809d17f602fe0d480611cee069204ec02108c600440d4837f0006112400e856f006a3cb432183eb06163e4c0a28bfb249a067a019c0310022005c0b584a303520dfc16780c901a6007405f81a105a6027401981a50c86190473b923b04b1027601880210eb6128c008801702d6087c16780c901a6000c2e580d7013a03be0fe85e92231027604e8b9081af000c2e580111716351c6bc81b70275034e008801702d600c416780030b960084083875b034a04a409d8c9c81933dd45fd40bf9836307c1628b22811f190425640318022005c44d816b00620dec04780030b9502761628d70811f0084251801106fe2ffc0f581031ee61d62018c0030022005c1928031007b0d145774031843e000c1998011002e05ac2938031002205ac293833300060ea45fb86b71b2a0df455b8dbb122d00c6018893911260d0c104851506962ada018c333043e268a00bc03106fe216c1bf8003002e07e401e865301dd00f61bf821f11f900c60188017007a00441a28689068d00f6008837f000604a409888f70c2e4372018c21f00220dfc19988df11962b1447e401786fe0ccc46f40118666008442280bf029a004400b803108c60424080828f1d5a04dc01e837b013a3804047409d84aa336c11a408f9f363bd47ba8dc2807b002c20082550072099a018c021048a005c008833300060a3c1c983b3006200f407e80d301ae47b41c0403d876604343518081103a159c10240318042000c07d8103249a0e0400e81cd04ce37d42e684b904da430200bc01100420ccc0018215002e0a3c1d9803d0206190475691d5039a099c72d83930b9604dc018816306f6173454b84fb03e500f61998017051e00441d98021048a190490991d51cb6023c0868ead04ce00f470a80392029023e07e8228807b000c2e583b30c82396c0868ead04ce1d1c70a8137029e09ba00bc01100420ccc00184630212) (ReplayFast.packedGroup 6 0x190426140819a920b7c6a3405b825e04b40ca403782b204dc040815500e600dc06381c306ca0704040813702aa00dc0638577015100de2e5808100e604bc320817d097a070c0dc8275006e016c08041b98c8205f40c68081038601cc0238b268103020432181b9208601cc0e0c047046106e60408573039e02a681f84b7049d020604081cf039204dc054812f00f601cc854830b037200b432284bb208106e609781b88103073c0978073010206e63208ba70979020609b8159039e02a40db81cf039204dc05484470976191486282f480eb31d464182b5191d004600181b900ea020403d812f080200420dcc0b300f500e616f8038808b2edc16f8bb0804301140104017802e0082023c047004106de0f18020835f06bc01041a3863e00820d0c3150041067e7898020833b09b4010418f844200820c5c26b004106261888020830b0ce40104183886e0082057c0af004105f611e802082ef1dc4010407380e600820bac245004105260a4802082af055c010405980b200820b9cb3d004105b678e802082bb3fec01041599d1a00820a7cfa3004105367dd8020828f1d0c01041438eb2008209dcef3004104de747802082671734010412f8a560082096c517004104ae2968020822f14bc01040e388c60082061c547004102ee2a280208167150c01040b18a32008203dc0fd00f6000c6288081000603ea052c0a519020ae463940a5857e0574638407b974e0084040807b000602942e68547055a078a052c003147638040718e46813714a450d405580aa345c1708b6480ab0abc16f8b6080a316cc04d403980063b8c18c8d1b0bce3472018c7730041004e52980208003008433280210062004c27d836d0a0a1404279801708c6014402283cb0002192c1b58649051e265c01c827f22b23b3c52840318042014400984fb06da1414280801708c6192c324800b1b9a00e44cb803080a30084279801303da13ec1b685050a02005c231864b06d619241b1864706ce42e48d8805106660b248c782b31bae4242028c64b0c920b0c4cb8ac7154a09045684039804213ec279836d0a0a140400b801303da118c000864b06ce3fec1838615108a171c0288b01178100c627981ed0c920db41b1836705920a3c058800b21c600c41138b288027008400984fb06da141428084f3002e00e4052843b088244ec02a8498814b19243258997000202cc052824281670734324864b132e00043228dff0485029611f859f0c1d00e6010801309f60db42828501002e0004325864906ce265c05281cd00720184714864501660a549208242816719243258997000218642a684071d5a37b41214039839e073408d8109047e00e41838162814b008427d836d0a0a140400b86490c96265c0098463000210ec22080b30c8a02945029251008e08c2052c0bb0186029456f40c394560a1c6ff818e81772abc57081851bfe08cc55f40b389f6140431f84bd140a02cc5818afb094a2c3a059c4fb0a0212f450281a9095a28845498a5500122a22052ca2b050e09045148aac80ab070c0594013804213ec1b685050a02005c00083670026015421d81f7060e00ac0528e41016712fc06140a580020d9c30b830680ab2114028c0b3144d004e010850506da140427d84f3108a005c231800106d6015400980a514aa02ec0468ecf050a014452240a5952606e45134013804214141b6850109f6211400b84630c9210ec22080132276029408b92071526407c52a8a9f053e0bbc4da4117804213ec1b685050a02005c231800106d632cc14240a58b962a644d381fb025e2952009c021108a13ec279800106d60db41b18501017602348e2802b1d9e005408d80a5050a2ae45028013045607e45244055804214141b6850109f6211400b846300aa0694000836b06da13ec2798501017602347678285210e2a6202ac02109f613cc282836d0a02005c231843b0882015452a808d238a126408d80a5018718fc031c4ad14090156094913b0285004e0b58a6a8017008428c83910796008454a800b1f7601140098e77072245840108fbb008a02e2024cfa90249004e0108fbb008a2114024805500be0372005c021072214641e5802100923eec02280130016018c02f8133149d004e01087070092004c23e811b018608bc31c80210a561302061c0210a5616742cf84c68173037442240b7816e06ca024c021025604b4295811700923eec0228391152a14640f683cb017203746fe8e73018619047de412d80422a540248fbb008a06841998117108a04b40108fbb008a211454a804903420ccc502811702da05ac46a88c5068206ca096c0ad016e2c82095c0211f7601144224117804201247dd80450722045c095916100ae04b205bc0b703b104b60108fbb008a0ccc0248a05108a087c256861b025a04c66328bf5094e3182096c1e5197e13a2095c0210092045c7dd80450a3214ac093802b026612fc82e8e8c824f00841c88fc2822f00847dd804507222a5428c8dbf22ad012601083910a3201241e5410d85ba1fea084c44b04a90126010810900423eec02280491ce604348eb80211f762884593410d80423eec51083b3008a0e441268a950a320754086832b0c8a0d9c24b849302c2150c0f68a370a0e16dc15b410d8766387c191819d1d420dbc848806107be159a024c02103aa0ecc1c88fbb008a))) (q (q (ReplayFast.packedGroup 6 0x176037821f00b901be1e0821f13be0de422c8a09073a48ac37686ef1b1604ec6ca86ad113245a481681290bd219642928a0502e6280c662912510890176108889911de282428a852915ba39a42f4865880b700bc51683e70a9a04dc0b78a05006201cc0d0810d1f8e2bf2028c687017a050a025c29d02d9011e023821f0c6a032c19981bf009604bc23b90810d51012e02580cb043e18d41d48d8d12ce01443a6801f10ea2bdc1bb86ed007e363c06f861b212e3b5c0b384ac80a32fdc7d08d8f12ba1bb47c98af710e9012e7728802808f119c47b403586120c2c1c68f6e806300c401a8eb7008d01161bc919c80870ddc8ce4027804e3c1c018403988ee48c201ac031004e28b400b81368063009c00b803501ae00e40188f05003900e60968f56804f005c013801701f20c5c0db8031802e000c061812f0231005e01c812d00b6038c001801700960fb40c08f87000a04bc23b8e9709360cc200bc05b01c6000c0858031008600e402d80e3000601740c083610aa62cfc00b40318062038c00180510a9a15bc2ba805d008901460718cab04cd01160288075046900c602d80030216038c0188733008a384c121404580de038c0188254807300e4022804b81c6011e0018c5101f603f2022c05b00062e9c7a1810a8073038c0238e0107da00e403c83e3000601740258ced1a62165c07f8eb7000a011469c8091108a0a2c13d897e808f038c03c83e3062d00e6071807907c6011c01c80e3000601bc17b403981c6000c01c85e71a3a0b7c699403981c6000c07781cb007234ca03cc54d00b6038c001804700ba01e4182857114be052c06a8011011221140c78b9b230221a48d1825d17d22f9c15c8bec80f328b40f8406f80b6038c081405d80b6038c02e4017825e11dc00b405b80de016c08280e301923d340e680b880df016c08280e300dd016e071800300f2041402d810501c63d440018079166e326c1658c8480f33acc2a780970a9a3b7c7098f5708062a840978477002e07541ac836904fe493203ac5cf1a66179c69182cb16cd01560c58bcf03c1012e02a8d191a620b8c5b34047808e1ca471780470efe012a023c72904ce3dfc02380c7004a19041ff8f4d02f9011e023846880df0d2403782af05c231d2037cc9b05c631da02dc375055e0b346414051994e327c1578b3a808f3df40238003150602cc03c8051002e01d403d805b08fe01bc13384910101016e0018a8300f201bc02d8b9701031cbc0844079808e01bc03c407b816600540918ddd002d01d6023806f00ea01e6814804a80eb011c03780b300062a0c7be8051002e047c03a847f038e01e4248856b021101e60e38cab019101d603780031506016c2618b970c820422037c0031506172c0a687291c5e0ffc201805b00c20734106404780061ca4187804680a70d4c18e4047808e012e3978316808f00d466d40378c82004a016ce2507c628b41f2854d20a60072012c09d00de02740128b79056a2e0a013c0a500e9009604e82c505b63552002c12f00f604040298005004a16840138037010e0b5c0168081048230b201bc5a1006e0a4c2d0844707f204bc06184a30352011c6478139178a070c11d8c4106ca44f2023c0370b4208ec2f585ed04c227ec6234027804a014c0028037020231cc2f68c78804b04040128c77174e04bc029800500e6033a012c12f00a60014080807300f2081c012844707f201fc09780c309ea13cc0ba803701b201ec01391250392412425d80470c8a15ec79c82fb1eda36dc5b5909b0542315a023c17501ca011c09e821f01cd011e16182731351009e01b81c30346009c7528333051e04f2013c1c3004a01cc0138047088e0fe403f818301b2128c0d4808502c604545fe8c4518ce326c025831302f102160e1812f018613d42798175006e01ec65d82ff05f2094c1b783ad04e20214107855921360a840398047013102161648260804f04bc1b980c2804b04bc0618373006e021403984a30352011c01290bf02aa02a424281c50e3a37bc17683d5004e3382054c073008e02a20aac63f032100960398047006e021409780c3094606a479a81c301522f24243802505da1bfc70581c50153352c66f82331a0502162b4856319c101e60298005020204bc0618079174e06da03cc073025e12f4320831680a70404029805700f202a418b4005820206a4002807f005602140aa8bdf17ba2f845d382df17c50556251815518be04e4632415598ce2e9c6304085800a01fc8fb802d010a37b45d38230810b00b4615807f23ee02148228233187d021603f8336800b04bc03d8087087611140028c85020231c40d484a30202070c042818d190604e411d8bd5231a2fac2f3824117d22f647f58bd0810b34f46a08d4302722f7a002c101025e01ec0438445087606a40e481551eb20654042800518c10216097807b010a021a0cac1951aae15946ba41958abe15746ae4005894630fc11d8d571ade30746ba804b062612140cd81790e3a00146f782ec82ab04bc03d8087087611140aa81951a8608cc0428d00832b10ec0428241046e33ca0aac43b088a3374665823b19720216042886081b304bc03d812d026e11dc421849b033e03640434101825e01ec080813710863b52080cf55025e01ec9448c2b020204bc03d928918c104060ee812f00f64a241208c848153) (ReplayFast.packedGroup 6 0x363c0fa801182ce0082003c0030022001c009812f09da13dc00a8eb70d3e10ec24d81608023004c422812f0b222e9c203806101b9001e0098845025e045c00380111d2200ac73f4007802e001c00e8013108a04bc0d28269236a101c6f98030803b045c09780130292050475d884502a60374008c00317e1001e001801700260674422812f022e001c0a481411d76037475b8ba70d3e10ec2cd832f00ba05445fc4007802e004c422812f140a045c0038e911c820042003c0dd033a04bc75b8ba7087639fc003830303dd005e422801d108a005c0d280030026015c0078082802f005c009812f1f5a101c2aa854d0c31005e009812f0046005c7d684071be61004018c5a50c89005e0098845025e13b434381e9002e029c75b8ba70d3e10ec2cd86448047211400ec12f022e023473f801180220692009c013025e2814059800300ba2bf2009c0b300262114018864300460072018c003025e045c27b81851ee601746d64013822e004c0978e91108a390401181a4805328cc6474023825e045c0084017800604bc08b830c8027004c00ac00300ba21140598dac8027000c097811709da3a447b981e1002a0142008c003237e0782001c003007200445f98c55108a06d462640118006315462680030052004401c803d16563dcc5df81bb1089004600b812f02ee04dc0148039000600440098111006a03a40e340138062005c0398013087a00da009c01100461ca475380170006093a008c0230022087c8fa40118062008c02180350e5201dc00b85cb00fa043c0c9913d024200e40978177026e3904126807300061b0c00883531f6a45ec009843d049d010e00b802302b23cd472f80030c82093a01ec03d007202b4422403d80ce00d600b80030222044c54582668047005c0018c5318b200d462b85e90046316a01ac00318b2005c12f4029843e00a40d58003005f06b462d4029843e00d2007c00f0052063a008c24d1bb60ac41a980ea801346d47614005807201740228011000a00f40228011000a06a40048d0a800b00142208c52800b01140088005009a349c6948043058e00bc1f38d1f0a9a05ba026c03908d100160228011000a06bc1f68304808b00e40228c53088a11a2022c03900b9010e6938d151a5234240ed8bda8023070c00840099a0e34340048bd6804300440e64007800e3192008c04500fe00440108bbd0c82068c0314021809a186c0088333008602c400f815d004218e40ef82c910c2391a021c21f039204a4021833300a6222c42c889d06f245fc0274053a2d20e1435586ad1b161bbc02789e520f62372027c211079101360088045034607243228f59140a12b421d8ed700ba42fa022c04507da001475b4045802211a4022864100b60c5a022c18900c5010e0088147022e08041a980430162008485c4043808607240159107028d010e1998e990392051c04a8117143e08040a7828f214e01342518043008901360d48a0503460014320804d05d21c2c705819b05210136027804d181501168538333051e011412b805306a605c46548f7d0e523d649274053827e391a022d0a706660a3c029828c8087281466b808e807b31545df8c5703b6313a01cc003015e00c2019c107036600cc0d48e7f005600e401e84a302624174003403d97ea010c222843b18ce318402685810079010e0398a05025e12fc02b84a0807339fc08381b3006606a401c802b088a110462f848518da30a47ac8230807b0bac3858e0b0331001e5fa813109522e9c34f80068073017463140078b36001a019c1a90062022c0d94027802e11a2000c35b0001008e0118ddf002e00cc3208027016205dc09d815903f2001c64e8a05095201d2013c0230066087c01381f9006b06ac07340278046377c3208035108a009c64e8c69036a06f40dd8bff16722f2c08d843d00fa015401c80128067087c1998023006a21146ef85cf0c8200cc03c803d03fa07ec1a28529008500f601e806f223214a40b38045098606c40da8ba7172101be1bc807b0ca21dbc37a8345203900f61bc806f007a286a03cc0170b9e05dc0978007140a05ac88c81fd00ea3272019c0170b9e0384656803302ee04bc6348c9d140a06d403ac4a517fe12e46434033864a27940198b0a80df14a41a2919c806b009c00180ae8047087c0738035010205342c680270b4e288c00b800301ae044405a82ab1c2a02bc8798022806b02042c69027004e087c00b800300fa1904321806f0bba039c2d58073004e10f400888450666000c0098035189a0d0c1a280fd133e13344ce403583560a24013843d002201dc42282a9029a169c5118333043e000c01a8f5b22223dcc256800700f201d4785809b11c501e66368c3d18d22fd42b0858880eb3c2c03c406f8b1a0a0403a914100de177a040c027025a020404384430109021e0138017204e0204043844907c20ccc10f80030c82190c0c280af0112051400b8003019a039a044c845030a04b40a6800323862b3c0ad80d3023a0cb405b4087825a009c21a80858c861262040c01700e501ee28a889c80f3238c4f788911e06270a03ac2811e66475a037c2510505009601280c7039a018470c4035861600d47b782d51fa101760d387fb07820de402e8059108a01bc477839b216a1bb43778d8f1b1636548338a05025e087c50480bf1fe211dc2f490cf1405)) (q (ReplayFast.packedGroup 5 0x211400d83330006237c46c833b00663192001c023000a0054422800900020ccc0038bf5000603b2003c023000200544228169138d000e1a28bf48003001c00180230012005442280b10186009c00d821f00420004199800d00160394073800f1d7a2814256861b02fe0b641318135174a0594023400f800e008c058821f00420004061801b004e00544228009001a002c073843b035a057a006c333001a10ec007400d8b963af450284ad0c360034079816b03f100366438c9d094e2ffa004c00300460054004800d1e5100260118015108a0ccc004800f800601c2005c1d5001500260118015024a049c08d804900be21140688273164d001619980130082004c01b801300220014010833300120a3c01181d700020ccc0b680c50532087c28a9003216e251c4d9838d1c6a03c403586828013001c0118021043e00740b68725018a036c28a900301ea42dc4a3809f003226ca002c0230022004c0048377066605ec0a78005002e3154595821f003a055c3b08515200645dc1e48947001e1bbc87b803b189d0076073802e802f0ccc1478333000a053c1bb81570096087c3b0807b22ee0f2430286ef0d5a45a4593812900760c6c24f8a0e800b01fc0028157051d0026010800902f6005c00f801d004a04b40158027145a0292012c007004e030a004c0210352009c0118007000601b4099802900122cca009c89900220ccc00989de803b001c4228027002e04cc01680248027008c1bb917d0dde1ab41ce81d10dda362c010851522d204a4018801d0392061c5028525197e3e3c30e86590b06174404980130dca11cc4e74031800e008c1bb917d0dde36548168da70ac21ab482d80a1014614543788699073a07443768d8b202e0ed45028d990a4a32fc30e80c50cb2160c07b85d101261c4c03486e508ea19da00ec6ad108a0ddc66289c7003a280a010c00300b900461998011111a00c4008885b006a00841bc8167049245f2008c031006a23bc00891af1b1e1bb457b81a6806f087c45140358062211444c80230666400c4ef893f11de3d740558065158a25f454889c7224e26b2018c21f1411007e003801e805702ec647402380061fea005cdb90015007e2fc8f7503fd00761e180c10dde14940b98a04802f061c010400f832e0b8a006c00d001d00060008a8e802b0ccc02c4013825a085a003c3330006004c0978007003e045c42d80030026045c3d58013022e237c0978a050a3a0ddc00a839d22fa00fc37686ef0de6188430e8d8b0cb217440e88013025e281408b851d09da13dc28a8093054e1b9c23988f6802b04ac08b88fd002704ac50489df0752001c28e922b0dda) (ReplayFast.packedGroup 0 0x4600140008009002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26050 : (runProg 6 (evenMask 217) (s26050,get4 s26050 0) p26050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h24 h38 h39 h56 h62 h80 h84 h92 h102 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4589 u38 38) u39 39) u102 102) u103 103)
  have u81 := (R (R (R (R Z4590 u38 38) u39 39) u102 102) u103 103)
  have u33 := (R (R (R (R Z4591 u38 38) u39 39) u102 102) u103 103)
  have u97 := (R (R (R (R Z4592 u38 38) u39 39) u102 102) u103 103)
  have u20 := (R (R (R (R (R Z5382 u38 38) u39 39) u84 84) u102 102) u103 103)
  have good : Claims4 f s26050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4876 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z5773,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7303 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z185,Z5127,Z185,Z185⟩,⟨Z1144,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1144,Z1144⟩,⟨Z2136,(R (R Z7453 u16 16) u80 80),Z2136,Z2136⟩,Z3335⟩,⟨⟨Z389,Z5293,Z389,Z389⟩,⟨Z1352,(R Z6604 u108 108),Z1352,Z1352⟩,⟨(R u109 Z2323 109),Z7599,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3639⟩,⟨⟨Z542,(R (R Z5553 u38 38) u102 102),Z542,Z542⟩,⟨(R u29 Z1508 29),Z6848,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2578 49),Z4734⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4957 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z962 u17 17),Z5964,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1830,(R Z7378 u108 108),Z1830,Z1830⟩,Z3016⟩,⟨⟨Z249,(R (R Z5166 u39 39) u103 103),Z249,Z249⟩,⟨Z1183,(R (R Z6342 u16 16) u80 80),Z1183,Z1183⟩,⟨(R Z2188 u108 108),(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3417⟩,⟨⟨(R u65 Z446 65),Z5442,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z6768 u92 92),Z1401,Z1401⟩,⟨(R u45 Z2385 45),(R (R Z7653 u24 24) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3732⟩,⟨⟨Z561,Z5603,Z561,Z561⟩,⟨(R u29 Z1565 29),(R (R Z6942 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2628,Z4769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5014,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1004 20),Z6024,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1857,(R (R Z7415 u16 16) u80 80),Z1857,Z1857⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R Z298 u102 102),Z5230,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6432,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2238 u108 108),Z7498,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3493⟩,⟨⟨Z491,(R (R Z5474 u38 38) u102 102),Z491,Z491⟩,⟨Z1425,(R Z6794 u24 24),Z1425,Z1425⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7698 u92 92) u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3773⟩,⟨⟨(R Z591 u16 16),Z5656,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1606,(R (R (R Z7191 u16 16) u80 80) u92 92),Z1606,Z1606⟩,(R u62 (R u56 Z2745 56) 62),Z4812⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5088,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1116 u24 24),Z6200,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u56 Z2050 56),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R Z348 u103 103),Z5261,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1309,(R Z6512 u92 92),Z1309,Z1309⟩,⟨(R Z2266 u60 60),Z7552,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3575⟩,⟨⟨Z509,Z5521,Z509,Z509⟩,⟨(R u93 Z1491 93),(R Z6819 u24 24),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2527 49),Z7742,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3868⟩,⟨⟨(R Z694 u16 16),(R (R Z5718 u38 38) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1753,(R (R Z7241 u92 92) u108 108),Z1753,Z1753⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4841 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4884,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z894 20),(R (R (R (R Z5795 u38 38) u39 39) u102 102) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1818,Z7314,Z1818,Z1818⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z191 u84 84),Z5137,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1148,(R (R Z6312 u16 16) u80 80),Z1148,Z1148⟩,⟨Z2152,(R (R Z7457 u16 16) u80 80),Z2152,Z2152⟩,Z3352⟩,⟨⟨Z398,Z5419,Z398,Z398⟩,⟨(R Z1356 u92 92),Z6656,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2329,(R (R Z7635 u24 24) u92 92),Z2329,Z2329⟩,Z3645⟩,⟨⟨Z546,(R (R Z5561 u39 39) u103 103),Z546,Z546⟩,⟨(R u93 Z1528 93),Z6852,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2590 49),(R (R Z4743 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4969,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z5976,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1834,(R (R Z7401 u16 16) u80 80),Z1834,Z1834⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z269 u38 38),Z5211,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1193,Z6364,Z1193,Z1193⟩,⟨Z2199,(R (R Z7477 u16 16) u80 80),Z2199,Z2199⟩,Z3434⟩,⟨⟨Z459,Z5447,Z459,Z459⟩,⟨(R Z1407 u92 92),(R (R Z6780 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2398 45),(R Z7661 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3756⟩,⟨⟨Z565,Z5611,Z565,Z565⟩,⟨(R u29 Z1569 29),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5028 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z6084,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),(R (R Z7419 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z305,(R (R Z5238 u38 38) u102 102),Z305,Z305⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z6456 u24 24),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2243,(R Z7512 u92 92),Z2243,Z2243⟩,Z3512⟩,⟨⟨Z497,(R (R Z5481 u39 39) u103 103),Z497,Z497⟩,⟨(R u29 Z1470 29),Z6800,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2492 49),(R Z7706 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3827⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z5673 u38 38) u102 102),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7196 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z5094 u39 39) u103 103),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1121 u24 24),Z6224,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z7439 u16 16) u80 80) u92 92),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,Z3317⟩,⟨⟨(R Z352 u103 103),(R (R Z5268 u38 38) u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1321,(R Z6528 u92 92),Z1321,Z1321⟩,⟨(R u45 Z2302 45),(R Z7569 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3596⟩,⟨⟨Z518,Z5525,Z518,Z518⟩,⟨(R u93 Z1496 93),(R Z6824 u24 24),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),Z7754,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3876⟩,⟨⟨(R Z719 u80 80),(R (R Z5726 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1762 u97 97),Z7260,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u56 Z2843 56),(R (R Z4850 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4912 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,(R (R Z5806 u38 38) u102 102),Z929,Z929⟩,⟨Z1822,(R (R Z7332 u24 24) u92 92),Z1822,Z1822⟩,(R u124 Z2976 124)⟩,⟨⟨(R u1 Z195 1),Z5142,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2171,(R (R Z7462 u16 16) u80 80),Z2171,Z2171⟩,Z3373⟩,⟨⟨(R Z404 u80 80),Z5425,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1360,Z6680,Z1360,Z1360⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7641 u24 24) u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3668⟩,⟨⟨Z551,(R (R Z5589 u38 38) u102 102),Z551,Z551⟩,⟨(R u93 Z1534 93),(R Z6864 u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2604 113),Z4753⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4980,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u81 81),Z5992,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1838,(R (R Z7405 u16 16) u80 80),Z1838,Z1838⟩,(R u124 Z3031 124)⟩,⟨⟨Z281,Z5216,Z281,Z281⟩,⟨Z1197,Z6392,Z1197,Z1197⟩,⟨Z2212,(R (R Z7486 u16 16) u80 80),Z2212,Z2212⟩,Z3456⟩,⟨⟨Z472,(R (R Z5455 u38 38) u102 102),Z472,Z472⟩,⟨(R Z1411 u92 92),(R (R Z6784 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2420 109),(R (R Z7667 u24 24) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3761⟩,⟨⟨Z573,(R (R Z5619 u38 38) u102 102),Z573,Z573⟩,⟨(R u93 Z1583 93),(R Z7108 u24 24),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2708 113),Z4783⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5059,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R Z6124 u24 24),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1871,Z1871⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z328,Z5242,Z328,Z328⟩,⟨(R Z1278 u17 17),(R Z6472 u24 24),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2249,(R Z7517 u92 92),Z2249,Z2249⟩,Z3528⟩,⟨⟨Z501,Z5493,Z501,Z501⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6807 u92 92),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2508 113),(R Z7724 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3843⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5681 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1653 u80 80) u92 92),Z7206,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u56 Z2789 56),Z4826⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5104,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1132,(R Z6252 u92 92),Z1132,Z1132⟩,⟨Z2083,(R (R Z7444 u16 16) u80 80),Z2083,Z2083⟩,Z3321⟩,⟨⟨Z360,(R (R Z5278 u38 38) u102 102),Z360,Z360⟩,⟨Z1328,Z6548,Z1328,Z1328⟩,⟨(R u109 Z2315 109),(R Z7578 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3617⟩,⟨⟨Z525,Z5535,Z525,Z525⟩,⟨Z1500,(R Z6834 u92 92),Z1500,Z1500⟩,⟨(R u113 Z2552 113),(R Z7777 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3880⟩,⟨⟨Z724,Z5737,Z724,Z724⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7293 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4929 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5822 u39 39) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1826,(R Z7348 u92 92),Z1826,Z1826⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5157 u38 38) u39 39) u102 102) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1177,(R (R Z6332 u16 16) u80 80),Z1177,Z1177⟩,⟨(R Z2183 u108 108),(R (R Z7466 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3395⟩,⟨⟨(R u1 Z414 1),(R (R Z5434 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1380,Z6739,Z1380,Z1380⟩,⟨(R u109 Z2359 109),(R Z7646 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3719⟩,⟨⟨Z557,(R (R Z5599 u38 38) u102 102),Z557,Z557⟩,⟨(R u29 Z1555 29),(R (R Z6932 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4992,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z997 20),Z6008,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1850,(R (R Z7409 u16 16) u80 80),Z1850,Z1850⟩,(R u124 Z3035 124)⟩,⟨⟨Z290,Z5225,Z290,Z290⟩,⟨Z1229,Z6412,Z1229,Z1229⟩,⟨Z2233,Z7492,Z2233,Z2233⟩,Z3463⟩,⟨⟨Z483,Z5463,Z483,Z483⟩,⟨(R u20 Z1418 20),(R (R Z6788 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2456 u64 64),(R Z7674 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3765⟩,⟨⟨Z580,(R (R Z5627 u39 39) u103 103),Z580,Z580⟩,⟨(R u93 Z1593 93),(R Z7130 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2731,Z4802⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5064 u38 38) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u81 81),Z6184,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2030,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2030,Z2030⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z334,(R (R Z5250 u39 39) u103 103),Z334,Z334⟩,⟨(R u93 Z1292 93),(R Z6488 u24 24),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2257,Z7525,Z2257,Z2257⟩,Z3559⟩,⟨⟨Z505,Z5510,Z505,Z505⟩,⟨(R u93 Z1487 93),Z6812,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7736,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3854⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5701,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z7229 u24 24),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,Z2828,Z4831⟩⟩,⟨⟨⟨Z176,Z5114,Z176,Z176⟩,⟨Z1136,Z6276,Z1136,Z1136⟩,⟨(R u109 Z2116 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3327⟩,⟨⟨Z380,(R (R Z5286 u39 39) u103 103),Z380,Z380⟩,⟨Z1341,(R Z6576 u108 108),Z1341,Z1341⟩,⟨(R u109 Z2319 109),(R Z7583 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3632⟩,⟨⟨Z536,Z5546,Z536,Z536⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6841 u108 108),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2556 113),(R Z7798 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3884⟩,⟨⟨Z750,(R (R Z5761 u39 39) u103 103),Z750,Z750⟩,⟨Z1799,(R (R Z7299 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2927 113),Z4867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4877 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z774 u80 80),(R (R (R (R Z5789 u38 38) u39 39) u102 102) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7305 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2942⟩,⟨⟨(R Z188 u84 84),(R (R Z5129 u38 38) u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1145,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1145,Z1145⟩,⟨Z2146,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2146,Z2146⟩,Z3337⟩,⟨⟨Z391,Z5297,Z391,Z391⟩,⟨Z1353,(R Z6632 u108 108),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z7612 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3641⟩,⟨⟨Z543,(R (R Z5558 u38 38) u102 102),Z543,Z543⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6849 u108 108),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2586 49),Z4736⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4958 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z5968,Z979,Z979⟩,⟨Z1831,(R (R Z7398 u16 16) u80 80),Z1831,Z1831⟩,Z3017⟩,⟨⟨Z258,(R (R Z5171 u39 39) u103 103),Z258,Z258⟩,⟨Z1184,(R (R Z6344 u16 16) u80 80),Z1184,Z1184⟩,⟨Z2189,(R (R (R Z7472 u16 16) u80 80) u108 108),Z2189,Z2189⟩,Z3422⟩,⟨⟨(R u65 Z447 65),Z5443,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R Z6772 u108 108),Z1402,Z1402⟩,⟨(R u45 Z2386 45),(R Z7654 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3733⟩,⟨⟨Z562,Z5607,Z562,Z562⟩,⟨(R u29 Z1566 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u56 (R u20 Z2647 20) 56),Z4771⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5020,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1005 20),(R (R Z6042 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1860,(R (R (R Z7416 u16 16) u80 80) u108 108),Z1860,Z1860⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R Z299 u102 102),Z5234,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1250 u84 84) u120 120),Z6436,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2239 u108 108),(R (R Z7501 u24 24) u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3495⟩,⟨⟨Z492,(R (R Z5475 u38 38) u102 102),Z492,Z492⟩,⟨(R u20 Z1427 20),(R Z6795 u92 92),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u128 Z2469 128),(R Z7699 u92 92),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3774⟩,⟨⟨Z593,Z5657,Z593,Z593⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7192 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u62 (R u56 Z2749 56) 62),Z4814⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5089,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1117 u24 24),Z6212,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2074,(R (R (R Z7436 u16 16) u80 80) u92 92),Z2074,Z2074⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R Z349 u103 103),Z5262,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1311,(R Z6516 u92 92),Z1311,Z1311⟩,⟨(R Z2267 u60 60),Z7554,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3589⟩,⟨⟨Z510,Z5522,Z510,Z510⟩,⟨(R u93 Z1492 93),(R Z6820 u24 24),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R Z7748 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3873⟩,⟨⟨(R Z695 u16 16),(R (R Z5719 u38 38) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z7242 u92 92),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R (R Z2837 u103 103) u120 120),Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4888,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z908 u17 17),(R (R Z5796 u38 38) u102 102),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1819,(R Z7320 u24 24),Z1819,Z1819⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z192 u84 84),(R (R Z5139 u38 38) u102 102),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1167,(R (R Z6316 u16 16) u80 80),Z1167,Z1167⟩,⟨Z2156,(R (R Z7458 u16 16) u80 80),Z2156,Z2156⟩,Z3355⟩,⟨⟨(R Z400 u80 80),(R (R Z5422 u38 38) u102 102),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1357 u92 92),Z6660,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2330 45),(R (R (R Z7636 u24 24) u92 92) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3647⟩,⟨⟨Z547,(R (R Z5565 u39 39) u103 103),Z547,Z547⟩,⟨(R u93 Z1529 93),(R Z6856 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2591 49),Z4744⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4970 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5980,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1835,(R (R Z7402 u16 16) u80 80),Z1835,Z1835⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z270 u38 38),(R (R Z5213 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1194,Z6368,Z1194,Z1194⟩,⟨Z2205,(R (R Z7479 u16 16) u80 80),Z2205,Z2205⟩,Z3451⟩,⟨⟨Z465,Z5449,Z465,Z465⟩,⟨(R Z1408 u92 92),(R (R (R Z6781 u16 16) u24 24) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2409 109),(R Z7662 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3758⟩,⟨⟨Z567,Z5616,Z567,Z567⟩,⟨(R u93 Z1580 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2681,(R (R Z4776 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5029 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1065 u17 17),Z6108,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R Z1868 u108 108),(R (R Z7421 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z308,(R (R Z5239 u39 39) u103 103),Z308,Z308⟩,⟨Z1254,(R Z6460 u24 24),Z1254,Z1254⟩,⟨Z2244,(R Z7513 u92 92),Z2244,Z2244⟩,Z3521⟩,⟨⟨Z498,(R (R Z5482 u39 39) u103 103),Z498,Z498⟩,⟨(R u29 Z1473 29),Z6801,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7712 u92 92) u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3829⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5674 u38 38) u102 102),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7197 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),Z4819⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5095,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1122,(R (R Z6236 u16 16) u80 80),Z1122,Z1122⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z7440 u16 16) u80 80) u92 92),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,Z3318⟩,⟨⟨Z353,(R (R Z5269 u39 39) u103 103),Z353,Z353⟩,⟨Z1322,Z6536,Z1322,Z1322⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7571 u24 24) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3613⟩,⟨⟨Z519,Z5531,Z519,Z519⟩,⟨(R u93 Z1497 93),(R Z6829 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2549 113),(R Z7769 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3877⟩,⟨⟨(R Z720 u80 80),(R (R Z5727 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7261,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u56 Z2846 56),(R (R Z4851 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4913 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5810 u38 38) u102 102),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1823,(R Z7335 u24 24),Z1823,Z1823⟩,(R u124 Z2986 124)⟩,⟨⟨(R u1 Z207 1),Z5147,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2172,(R (R Z7463 u16 16) u80 80),Z2172,Z2172⟩,Z3375⟩,⟨⟨(R Z405 u80 80),Z5430,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1368,Z6692,Z1368,Z1368⟩,⟨(R u45 Z2336 45),(R Z7643 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3670⟩,⟨⟨Z554,(R (R Z5590 u39 39) u103 103),Z554,Z554⟩,⟨(R Z1552 u126 126),(R Z6865 u108 108),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2605 113),Z4754⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4982 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z991 20),Z5996,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1845,(R (R Z7406 u16 16) u80 80),Z1845,Z1845⟩,(R u124 Z3032 124)⟩,⟨⟨Z284,Z5217,Z284,Z284⟩,⟨Z1198,Z6396,Z1198,Z1198⟩,⟨Z2229,(R Z7489 u24 24),Z2229,Z2229⟩,Z3458⟩,⟨⟨Z475,(R (R Z5456 u39 39) u103 103),Z475,Z475⟩,⟨Z1412,(R (R Z6785 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u109 Z2421 109),(R (R Z7668 u24 24) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3762⟩,⟨⟨Z574,(R (R Z5624 u38 38) u102 102),Z574,Z574⟩,⟨(R u93 Z1590 93),(R Z7109 u24 24),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2713 113),Z4799⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5060,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z6136,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,Z3211⟩,⟨⟨Z329,Z5246,Z329,Z329⟩,⟨(R u93 Z1281 93),(R Z6476 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2251,(R Z7519 u92 92),Z2251,Z2251⟩,Z3531⟩,⟨⟨Z502,Z5494,Z502,Z502⟩,⟨(R u93 Z1484 93),Z6808,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z7733,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3847⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5682 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,Z7210,Z1712,Z1712⟩,(R u56 Z2791 56),Z4827⟩⟩,⟨⟨⟨Z163,(R (R Z5106 u38 38) u102 102),Z163,Z163⟩,⟨Z1133,Z6256,Z1133,Z1133⟩,⟨(R u45 Z2084 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3323⟩,⟨⟨Z366,(R (R Z5279 u38 38) u102 102),Z366,Z366⟩,⟨Z1330,Z6552,Z1330,Z1330⟩,⟨(R u109 Z2316 109),(R Z7579 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3618⟩,⟨⟨Z529,Z5541,Z529,Z529⟩,⟨(R u29 Z1501 29),(R Z6836 u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2553 113),Z7782,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3881⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5753 u38 38) u39 39) u102 102) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R (R Z7295 u16 16) u24 24) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z4859 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4930,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R Z5827 u39 39) u103 103),Z936,Z936⟩,⟨Z1827,(R Z7363 u108 108),Z1827,Z1827⟩,Z2999⟩,⟨⟨(R u65 Z233 65),(R (R Z5159 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1179,(R (R Z6334 u16 16) u80 80),Z1179,Z1179⟩,⟨(R Z2184 u108 108),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3397⟩,⟨⟨(R u65 Z434 65),(R (R Z5435 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z6741 u108 108),Z1382,Z1382⟩,⟨(R u109 Z2362 109),(R Z7647 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3722⟩,⟨⟨Z558,(R (R Z5600 u39 39) u103 103),Z558,Z558⟩,⟨(R u29 Z1556 29),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2615 113),(R (R Z4760 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4993 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z998 20),Z6012,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1851,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1851,Z1851⟩,Z3044⟩,⟨⟨(R Z295 u102 102),(R (R Z5226 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1230,Z6416,Z1230,Z1230⟩,⟨Z2235,(R Z7494 u108 108),Z2235,Z2235⟩,Z3465⟩,⟨⟨Z486,Z5466,Z486,Z486⟩,⟨Z1419,(R (R Z6789 u16 16) u80 80),Z1419,Z1419⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7678 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3767⟩,⟨⟨Z581,(R (R Z5631 u39 39) u103 103),Z581,Z581⟩,⟨(R u93 Z1594 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2734,(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5065 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R Z6185 u24 24),Z1095,Z1095⟩,⟨(R u56 Z2047 56),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u128 Z3242 128)⟩,⟨⟨Z340,Z5257,Z340,Z340⟩,⟨(R u93 Z1293 93),(R Z6496 u92 92),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2260,(R Z7532 u108 108),Z2260,Z2260⟩,Z3564⟩,⟨⟨Z506,(R (R Z5512 u38 38) u102 102),Z506,Z506⟩,⟨(R u93 Z1488 93),Z6813,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,Z7737,Z2522,Z2522⟩,Z3855⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5708 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1736 u33 33),(R Z7230 u24 24),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2831,Z4837⟩⟩,⟨⟨⟨Z178,Z5115,Z178,Z178⟩,⟨Z1137,Z6280,Z1137,Z1137⟩,⟨(R u109 Z2121 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3328⟩,⟨⟨Z382,(R (R Z5287 u39 39) u103 103),Z382,Z382⟩,⟨Z1342,Z6580,Z1342,Z1342⟩,⟨(R u109 Z2320 109),(R Z7585 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3633⟩,⟨⟨Z538,Z5550,Z538,Z538⟩,⟨(R u29 Z1505 29),Z6842,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2557 113),(R Z7818 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3885⟩,⟨⟨Z767,(R (R Z5762 u39 39) u103 103),Z767,Z767⟩,⟨Z1800,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1800,Z1800⟩,(R u113 Z2928 113),(R (R (R (R Z4868 u38 38) u39 39) u102 102) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4878 u39 39) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,(R (R (R (R Z5790 u38 38) u39 39) u102 102) u103 103),Z776,Z776⟩,⟨(R Z1815 u97 97),Z7307,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2946⟩,⟨⟨Z189,(R (R Z5130 u39 39) u103 103),Z189,Z189⟩,⟨Z1146,(R (R (R Z6304 u16 16) u24 24) u80 80),Z1146,Z1146⟩,⟨Z2150,(R (R Z7455 u16 16) u80 80),Z2150,Z2150⟩,Z3339⟩,⟨⟨Z392,Z5302,Z392,Z392⟩,⟨(R Z1354 u92 92),(R Z6636 u108 108),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2325 109),Z7620,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3642⟩,⟨⟨Z544,(R (R Z5559 u39 39) u103 103),Z544,Z544⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6850,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2587 49),Z4738⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4966,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R (R Z5970 u16 16) u80 80),Z980,Z980⟩,⟨Z1832,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1832,Z1832⟩,Z3018⟩,⟨⟨Z261,Z5177,Z261,Z261⟩,⟨Z1186,(R Z6356 u24 24),Z1186,Z1186⟩,⟨Z2197,(R (R Z7474 u16 16) u80 80),Z2197,Z2197⟩,Z3427⟩,⟨⟨(R u65 Z452 65),(R (R Z5445 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,Z6774,Z1403,Z1403⟩,⟨(R u45 Z2394 45),(R Z7656 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3735⟩,⟨⟨Z563,(R (R Z5609 u39 39) u103 103),Z563,Z563⟩,⟨(R u29 Z1567 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u124 Z2662 124),Z4772⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z5021 u38 38) u39 39) u102 102) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),(R (R Z6044 u16 16) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1863,(R (R Z7417 u16 16) u80 80),Z1863,Z1863⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z300,Z5235,Z300,Z300⟩,⟨(R Z1251 u120 120),Z6440,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2240 u108 108),(R Z7506 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3496⟩,⟨⟨Z495,(R (R Z5476 u38 38) u102 102),Z495,Z495⟩,⟨(R u20 Z1430 20),Z6796,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u128 Z2475 128),(R Z7702 u92 92),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3823⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5662,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7194 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u62 Z2752 62),Z4815⟩⟩,⟨⟨⟨Z139,Z5091,Z139,Z139⟩,⟨(R Z1118 u24 24),Z6216,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R Z350 u103 103),Z5263,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1315,(R Z6520 u92 92),Z1315,Z1315⟩,⟨(R Z2268 u60 60),(R (R Z7567 u24 24) u92 92),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3591⟩,⟨⟨Z511,(R (R Z5523 u38 38) u102 102),Z511,Z511⟩,⟨(R u93 Z1493 93),(R (R Z6822 u24 24) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),(R Z7749 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3874⟩,⟨⟨Z714,(R (R Z5724 u38 38) u102 102),Z714,Z714⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z7243 u92 92),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R (R Z2838 u103 103) u120 120),Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4897,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5797 u38 38) u102 102),Z926,Z926⟩,⟨Z1820,(R Z7321 u92 92),Z1820,Z1820⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z193 u84 84),(R (R Z5140 u39 39) u103 103),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1169 u24 24),(R (R Z6318 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2159,(R (R Z7459 u16 16) u80 80),Z2159,Z2159⟩,Z3359⟩,⟨⟨(R Z401 u80 80),(R (R Z5423 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1358,Z6664,Z1358,Z1358⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7637 u24 24) u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3651⟩,⟨⟨Z548,Z5571,Z548,Z548⟩,⟨(R u93 Z1531 93),Z6857,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2602 113),Z4745⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4971 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R Z5984 u24 24),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1836,(R (R Z7403 u16 16) u80 80),Z1836,Z1836⟩,(R u124 Z3029 124)⟩,⟨⟨Z275,(R (R Z5214 u39 39) u103 103),Z275,Z275⟩,⟨Z1195,(R Z6376 u108 108),Z1195,Z1195⟩,⟨Z2209,(R (R Z7481 u16 16) u80 80),Z2209,Z2209⟩,Z3452⟩,⟨⟨Z466,Z5453,Z466,Z466⟩,⟨(R Z1409 u92 92),(R (R (R Z6782 u16 16) u80 80) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2411 109),(R Z7663 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3759⟩,⟨⟨Z568,(R (R (R (R Z5617 u38 38) u39 39) u102 102) u103 103),Z568,Z568⟩,⟨(R u93 Z1581 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2682 49),Z4777⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5031 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z314,Z5240,Z314,Z314⟩,⟨(R u29 Z1255 29),(R Z6464 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2246,(R (R Z7515 u92 92) u108 108),Z2246,Z2246⟩,Z3524⟩,⟨⟨Z499,(R (R Z5483 u39 39) u103 103),Z499,Z499⟩,⟨(R u29 Z1474 29),Z6803,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2506 113),(R (R Z7715 u92 92) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3830⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z5679 u38 38) u102 102),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7199 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),Z4821⟩⟩,⟨⟨⟨Z159,Z5101,Z159,Z159⟩,⟨Z1124,Z6240,Z1124,Z1124⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z7441 u16 16) u80 80) u92 92),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3319⟩,⟨⟨Z354,Z5270,Z354,Z354⟩,⟨Z1323,Z6540,Z1323,Z1323⟩,⟨(R u109 Z2313 109),(R Z7572 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3614⟩,⟨⟨Z522,(R (R Z5533 u38 38) u102 102),Z522,Z522⟩,⟨(R u93 Z1498 93),(R (R Z6832 u92 92) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2550 113),Z7770,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3878⟩,⟨⟨(R Z721 u80 80),(R (R Z5731 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1765,(R Z7273 u108 108),Z1765,Z1765⟩,(R u56 Z2852 56),Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4924,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5817 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1824,(R Z7341 u24 24),Z1824,Z1824⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z5148 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),(R (R Z6328 u16 16) u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2179,(R (R Z7464 u16 16) u80 80),Z2179,Z2179⟩,Z3385⟩,⟨⟨Z406,Z5431,Z406,Z406⟩,⟨Z1369,(R (R Z6716 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7644 u24 24),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3710⟩,⟨⟨Z555,Z5592,Z555,Z555⟩,⟨Z1553,Z6869,Z1553,Z1553⟩,(R u113 Z2612 113),Z4755⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4983 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z992 20),Z6000,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1847,(R (R Z7407 u16 16) u80 80),Z1847,Z1847⟩,(R u124 Z3033 124)⟩,⟨⟨Z285,Z5221,Z285,Z285⟩,⟨Z1199,(R Z6404 u24 24),Z1199,Z1199⟩,⟨Z2230,(R Z7490 u92 92),Z2230,Z2230⟩,Z3460⟩,⟨⟨Z477,Z5457,Z477,Z477⟩,⟨Z1414,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1414,Z1414⟩,⟨(R u109 Z2424 109),(R (R Z7669 u24 24) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3763⟩,⟨⟨Z575,(R (R Z5625 u39 39) u103 103),Z575,Z575⟩,⟨(R u93 Z1591 93),(R (R Z7111 u24 24) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2719 113),Z4800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5061,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z331,Z5247,Z331,Z331⟩,⟨(R u93 Z1286 93),(R Z6480 u24 24),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2253,Z7522,Z2253,Z2253⟩,Z3536⟩,⟨⟨Z503,Z5498,Z503,Z503⟩,⟨(R u93 Z1485 93),Z6809,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),(R Z7734 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3849⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5686 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1733 u33 33) u38 38),Z7218,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R u56 Z2796 56),(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨Z172,(R (R Z5107 u39 39) u103 103),Z172,Z172⟩,⟨Z1134,(R Z6268 u108 108),Z1134,Z1134⟩,⟨(R u45 Z2096 45),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3324⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5284 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1332,Z6556,Z1332,Z1332⟩,⟨(R u109 Z2317 109),(R (R Z7581 u92 92) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3619⟩,⟨⟨Z530,(R (R Z5542 u38 38) u102 102),Z530,Z530⟩,⟨(R u29 Z1502 29),Z6839,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2554 113),Z7784,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3882⟩,⟨⟨(R Z747 u16 16),(R (R Z5754 u38 38) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1789 u33 33),(R (R (R Z7296 u16 16) u80 80) u92 92),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z4860 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4952,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z941 20),(R (R Z5831 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1828,Z7364,Z1828,Z1828⟩,Z3011⟩,⟨⟨Z244,(R (R Z5164 u38 38) u102 102),Z244,Z244⟩,⟨Z1180,(R (R Z6336 u16 16) u80 80),Z1180,Z1180⟩,⟨(R Z2185 u108 108),(R (R (R Z7469 u16 16) u80 80) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3399⟩,⟨⟨(R u65 Z440 65),Z5436,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R (R Z6749 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2382,(R Z7648 u24 24),Z2382,Z2382⟩,Z3726⟩,⟨⟨Z559,Z5601,Z559,Z559⟩,⟨(R u29 Z1557 29),(R (R Z6938 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2616 113),Z4761⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4994 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z999 20),Z6016,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1854,(R (R (R Z7412 u16 16) u80 80) u92 92),Z1854,Z1854⟩,Z3051⟩,⟨⟨(R Z296 u102 102),(R (R Z5227 u39 39) u103 103),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1235,(R Z6424 u108 108),Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z7495,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3467⟩,⟨⟨Z488,Z5467,Z488,Z488⟩,⟨(R u20 Z1421 20),(R (R Z6791 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7688 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3769⟩,⟨⟨Z585,(R (R Z5654 u38 38) u102 102),Z585,Z585⟩,⟨(R u93 Z1595 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u62 (R u56 Z2736 56) 62),(R (R Z4805 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5066,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,(R Z6188 u24 24),Z1101,Z1101⟩,⟨Z2048,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2048,Z2048⟩,(R u128 Z3246 128)⟩,⟨⟨Z343,(R (R Z5259 u38 38) u102 102),Z343,Z343⟩,⟨(R Z1304 u81 81),(R Z6500 u92 92),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2263 u60 60),Z7533,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3566⟩,⟨⟨Z507,(R (R Z5513 u39 39) u103 103),Z507,Z507⟩,⟨(R u93 Z1489 93),Z6815,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),Z7738,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3861⟩,⟨⟨Z671,(R (R Z5709 u39 39) u103 103),Z671,Z671⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z7238 u92 92),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R (R Z2834 u103 103) u120 120),Z4838⟩⟩,⟨⟨⟨Z180,(R (R Z5119 u39 39) u103 103),Z180,Z180⟩,⟨Z1142,(R (R Z6296 u16 16) u80 80),Z1142,Z1142⟩,⟨(R u109 Z2122 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3331⟩,⟨⟨Z385,(R (R Z5291 u39 39) u103 103),Z385,Z385⟩,⟨Z1343,Z6584,Z1343,Z1343⟩,⟨(R u109 Z2321 109),(R Z7590 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3635⟩,⟨⟨Z539,(R (R (R (R Z5551 u38 38) u39 39) u102 102) u103 103),Z539,Z539⟩,⟨(R u29 Z1506 29),Z6843,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2558 113),Z3886⟩,⟨⟨(R Z771 u80 80),(R (R Z5767 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1811,(R (R Z7301 u16 16) u80 80),Z1811,Z1811⟩,(R u113 Z2933 113),(R (R Z4869 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4882 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,(R (R (R (R Z5791 u38 38) u39 39) u102 102) u103 103),Z883,Z883⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7309 u92 92),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u62 Z2952 62)⟩,⟨⟨(R Z190 u84 84),Z5131,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1147,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1147,Z1147⟩,⟨Z2151,(R (R Z7456 u16 16) u80 80),Z2151,Z2151⟩,Z3351⟩,⟨⟨Z395,Z5306,Z395,Z395⟩,⟨(R Z1355 u92 92),(R Z6640 u108 108),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z7633 u24 24) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3644⟩,⟨⟨Z545,(R (R Z5560 u39 39) u103 103),Z545,Z545⟩,⟨(R u93 Z1527 93),Z6851,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2589 49),Z4741⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4967,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z981,(R (R Z5972 u16 16) u80 80),Z981,Z981⟩,⟨Z1833,(R (R (R Z7400 u16 16) u80 80) u92 92),Z1833,Z1833⟩,(R Z3023 u60 60)⟩,⟨⟨Z264,Z5210,Z264,Z264⟩,⟨Z1190,(R Z6360 u92 92),Z1190,Z1190⟩,⟨Z2198,(R (R Z7475 u16 16) u80 80),Z2198,Z2198⟩,Z3430⟩,⟨⟨Z455,(R (R Z5446 u39 39) u103 103),Z455,Z455⟩,⟨Z1406,(R (R Z6779 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u45 Z2395 45),(R (R Z7660 u24 24) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3739⟩,⟨⟨Z564,Z5610,Z564,Z564⟩,⟨(R u29 Z1568 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z2668 124),Z4773⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5023 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u20 Z1011 20) u24 24),Z6068,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z7418 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z302,Z5237,Z302,Z302⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z6452 u24 24) u92 92),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2241,(R Z7507 u24 24),Z2241,Z2241⟩,Z3506⟩,⟨⟨Z496,(R (R Z5480 u38 38) u102 102),Z496,Z496⟩,⟨(R u29 Z1468 29),(R Z6799 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7705 u92 92) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3826⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R (R Z5672 u38 38) u39 39) u102 102) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7195 u16 16) u80 80) u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z4817 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z5093 u38 38) u102 102),Z141,Z141⟩,⟨(R Z1119 u24 24),Z6220,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R (R Z7438 u16 16) u80 80) u92 92),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨(R Z351 u103 103),Z5267,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1316,(R Z6524 u92 92),Z1316,Z1316⟩,⟨(R u45 Z2297 45),(R Z7568 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3594⟩,⟨⟨Z512,(R (R Z5524 u39 39) u103 103),Z512,Z512⟩,⟨(R u93 Z1495 93),(R Z6823 u24 24),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),(R Z7750 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3875⟩,⟨⟨(R Z718 u80 80),(R (R Z5725 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1761 u97 97) u102 102),Z7252,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u56 Z2841 56),Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4908,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z5801 u38 38) u102 102),Z927,Z927⟩,⟨Z1821,Z7326,Z1821,Z1821⟩,(R u124 Z2975 124)⟩,⟨⟨Z194,Z5141,Z194,Z194⟩,⟨(R Z1170 u24 24),(R (R Z6320 u16 16) u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2170,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2170,Z2170⟩,Z3372⟩,⟨⟨(R Z403 u80 80),Z5424,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1359 u92 92),Z6668,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2333 45),(R (R Z7638 u24 24) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3665⟩,⟨⟨Z550,Z5587,Z550,Z550⟩,⟨(R u93 Z1532 93),(R Z6863 u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2603 113),Z4751⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4978,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R Z5988 u92 92),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1837,(R (R (R Z7404 u16 16) u80 80) u108 108),Z1837,Z1837⟩,(R u124 Z3030 124)⟩,⟨⟨Z276,Z5215,Z276,Z276⟩,⟨Z1196,Z6380,Z1196,Z1196⟩,⟨Z2211,(R (R Z7484 u16 16) u80 80),Z2211,Z2211⟩,Z3454⟩,⟨⟨Z471,Z5454,Z471,Z471⟩,⟨(R Z1410 u92 92),(R (R Z6783 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2412 109),(R Z7665 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3760⟩,⟨⟨Z569,(R (R Z5618 u38 38) u102 102),Z569,Z569⟩,⟨(R u93 Z1582 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2688 49),Z4779⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5035 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R Z323 u39 39),Z5241,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1266 29),(R (R Z6468 u24 24) u108 108),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2247,(R Z7516 u92 92),Z2247,Z2247⟩,Z3527⟩,⟨⟨Z500,(R (R Z5487 u39 39) u103 103),Z500,Z500⟩,⟨(R u29 Z1477 29),(R Z6806 u24 24),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R Z7720 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3842⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z5680 u39 39) u103 103),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u128 Z1641 128),(R (R Z7200 u16 16) u80 80),(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2787,Z4825⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5103,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1125,(R Z6248 u24 24),Z1125,Z1125⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z7442 u16 16) u80 80) u92 92),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3320⟩,⟨⟨Z357,(R (R (R (R Z5277 u38 38) u39 39) u102 102) u103 103),Z357,Z357⟩,⟨Z1327,(R Z6544 u108 108),Z1327,Z1327⟩,⟨(R u109 Z2314 109),(R Z7576 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3615⟩,⟨⟨Z524,(R (R Z5534 u39 39) u103 103),Z524,Z524⟩,⟨(R u93 Z1499 93),(R Z6833 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2551 113),(R Z7776 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3879⟩,⟨⟨Z722,Z5732,Z722,Z722⟩,⟨(R (R Z1786 u33 33) u39 39),Z7284,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4928 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5818 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1825,(R Z7347 u92 92),Z1825,Z1825⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5149 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1175,(R (R Z6330 u16 16) u80 80),Z1175,Z1175⟩,⟨Z2182,(R (R Z7465 u16 16) u80 80),Z2182,Z2182⟩,Z3393⟩,⟨⟨(R u1 Z408 1),Z5432,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z6733 u16 16) u80 80),Z1370,Z1370⟩,⟨(R u109 Z2356 109),(R (R Z7645 u24 24) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3716⟩,⟨⟨Z556,Z5597,Z556,Z556⟩,⟨(R u29 Z1554 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2613 113),Z4757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4991,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z993 20),(R Z6004 u108 108),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1848,(R (R Z7408 u16 16) u80 80),Z1848,Z1848⟩,(R u124 Z3034 124)⟩,⟨⟨Z287,Z5223,Z287,Z287⟩,⟨Z1200,(R Z6408 u92 92),Z1200,Z1200⟩,⟨Z2232,Z7491,Z2232,Z2232⟩,Z3462⟩,⟨⟨Z478,Z5458,Z478,Z478⟩,⟨(R u20 Z1415 20),(R (R Z6787 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2435,(R Z7673 u24 24),Z2435,Z2435⟩,Z3764⟩,⟨⟨Z579,(R (R Z5626 u39 39) u103 103),Z579,Z579⟩,⟨(R u93 Z1592 93),(R Z7112 u24 24),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2720 113),Z4801⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5063,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z6180,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z7428 u16 16) u24 24) u80 80),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z332,(R (R Z5249 u38 38) u102 102),Z332,Z332⟩,⟨(R u93 Z1287 93),(R Z6484 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2255,(R Z7524 u108 108),Z2255,Z2255⟩,Z3540⟩,⟨⟨Z504,Z5509,Z504,Z504⟩,⟨(R u93 Z1486 93),(R Z6811 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),Z7735,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3852⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5688,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z7227 u24 24) u92 92),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,Z2802,(R (R Z4830 u39 39) u103 103)⟩⟩,⟨⟨⟨Z174,Z5108,Z174,Z174⟩,⟨Z1135,Z6272,Z1135,Z1135⟩,⟨(R u109 Z2110 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3325⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5285 u39 39) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1333,Z6572,Z1333,Z1333⟩,⟨(R u109 Z2318 109),(R Z7582 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3620⟩,⟨⟨Z531,(R (R Z5543 u39 39) u103 103),Z531,Z531⟩,⟨(R u29 Z1503 29),Z6840,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2555 113),(R Z7797 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3883⟩,⟨⟨(R Z748 u16 16),(R (R Z5760 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7298 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u49 Z2895 49),Z4861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4953,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z942 20),Z5842,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1829,(R Z7370 u108 108),Z1829,Z1829⟩,Z3012⟩,⟨⟨Z247,(R (R Z5165 u39 39) u103 103),Z247,Z247⟩,⟨Z1181,(R (R Z6340 u16 16) u80 80),Z1181,Z1181⟩,⟨(R Z2186 u108 108),(R (R (R Z7470 u16 16) u80 80) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3413⟩,⟨⟨(R u65 Z441 65),Z5438,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R (R Z6764 u16 16) u80 80),Z1400,Z1400⟩,⟨(R u45 Z2383 45),(R Z7652 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3729⟩,⟨⟨Z560,Z5602,Z560,Z560⟩,⟨(R u29 Z1564 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2617 113),Z4767⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5004 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1003 20),Z6020,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1856,(R (R Z7414 u16 16) u80 80),Z1856,Z1856⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R Z297 u102 102),Z5228,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1241,Z6428,Z1241,Z1241⟩,⟨(R Z2237 u108 108),Z7496,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3489⟩,⟨⟨Z489,(R (R (R (R Z5473 u38 38) u39 39) u102 102) u103 103),Z489,Z489⟩,⟨(R u20 Z1424 20),Z6793,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7694 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3771⟩,⟨⟨(R Z590 u16 16),(R (R Z5655 u39 39) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1604,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1604,Z1604⟩,(R u62 Z2743 62),Z4806⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5072,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R Z6192 u92 92),Z1114,Z1114⟩,⟨(R u56 Z2049 56),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3263⟩,⟨⟨Z347,(R (R Z5260 u39 39) u103 103),Z347,Z347⟩,⟨Z1307,(R (R Z6508 u92 92) u108 108),Z1307,Z1307⟩,⟨Z2264,(R Z7546 u108 108),Z2264,Z2264⟩,Z3572⟩,⟨⟨Z508,Z5520,Z508,Z508⟩,⟨(R u93 Z1490 93),(R (R Z6818 u24 24) u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R Z7741 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3866⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z5717 u38 38) u39 39) u102 102) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1752,(R Z7239 u92 92),Z1752,Z1752⟩,(R Z2835 u120 120),(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨Z182,Z5126,Z182,Z182⟩,⟨Z1143,(R (R Z6300 u16 16) u80 80),Z1143,Z1143⟩,⟨(R Z2133 u97 97),(R (R Z7451 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3333⟩,⟨⟨Z386,Z5292,Z386,Z386⟩,⟨Z1350,Z6588,Z1350,Z1350⟩,⟨(R u109 Z2322 109),(R Z7598 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3637⟩,⟨⟨Z541,(R (R Z5552 u38 38) u102 102),Z541,Z541⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6844,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2575,Z4733⟩,⟨⟨(R Z772 u80 80),Z5768,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7302 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2934 113),(R (R Z4875 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26050 ok26050)
