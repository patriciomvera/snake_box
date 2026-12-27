import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s33302 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3342663) (lf 8560181044298291658772) (lf 548875)) (node (lf 6912598055) (lf 702640708586242064) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 963870381587218478) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925349) (lf 1130533259848810532) (lf 1925349) (lf 1925349))) (node (node (lf 900799099506311300) (lf 3162487) (lf 127556503011396) (lf 900799099506311300)) (node (lf 34637904994343) (lf 116557896908816) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147913) (lf 123157516910646) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1044943975603830854) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 548888) (lf 7674674293757002055728) (lf 26939175837705)) (node (lf 103915996881045) (lf 1144030862041055256) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395921) (lf 1130534357481406472) (lf 53331750395921) (lf 53331750395921)) (node (lf 17249001657) (lf 6125057697579801018376) (lf 17249001657) (lf 17249001657))) (node (node (lf 963870386419851410) (lf 963869282075697204) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564861) (lf 98966650126366) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 1044920335634071572) (lf 778315) (lf 778315)) (node (lf 3490065) (lf 8781587004781436207116) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3293523) (lf 7305739397988488773654) (lf 1597587)) (node (lf 3288653833) (lf 6715317483540607893520) (lf 3288653833) (lf 3288653833)) (node (lf 97926090784102505085681668) (lf 14362001454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1130531060959739942) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 3408255) (lf 17181573200) (lf 42334217707533)) (node (lf 4362477615) (lf 954849988058529816) (lf 4362477615) (lf 4362477615)) (node (lf 1679437) (lf 139650862661696) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 1130533264412213352) (lf 8523735143) (lf 8523735143))) (node (node (lf 114910844559501) (lf 13087506460) (lf 8560226100085774745656) (lf 114910844559501)) (node (lf 93694038668630720082395158) (lf 94568469331996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430150867) (lf 1130512367516958732) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 7674638242969750470664) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 12215148598) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 116558836432926) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 1044920335768289302) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 129751902421006) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 129753378816036) (lf 11074117765)) (node (lf 10920940896786848202788) (lf 7527046280379342618640) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 6912925767) (lf 7822320306140008218676) (lf 6912925767) (lf 6912925767)) (node (lf 16443547813) (lf 1130517867491098672) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 954842291477438480) (lf 8560036937906308562980) (lf 112711552868493)) (node (lf 3557187603) (lf 109955994992664) (lf 3557187603) (lf 3557187603)) (node (lf 130306155323589) (lf 123159664394326) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679253) (lf 8707493781512778776584) (lf 7852679253) (lf 7852679253))) (node (node (lf 15944596496403) (lf 1008893184392585246) (lf 8707908146763358076998) (lf 15944596496403)) (node (lf 135801968320663) (lf 100066027552796) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295802005) (lf 1130493675953225742) (lf 14295802005) (lf 14295802005)) (node (lf 9445881521099734106334) (lf 8560181037701221892104) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551816850382935736334) (lf 954875284275494988) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 7527082324569524437036) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 13153894427) (lf 6376054815) (lf 6376054815)) (node (lf 3506479) (lf 8781713106670514438158) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 114361021104176) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 8264952072126085890064) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259986953) (lf 7527136373262611120182) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1130534360702631992) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154370575) (lf 3087294488) (lf 6789194543922755797030) (lf 3154370575)) (node (lf 64324987412501) (lf 12214255640) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449665551) (lf 1130494775062216712) (lf 7449665551) (lf 7449665551)) (node (lf 17114783987) (lf 7231799291609604079624) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087519248530) (lf 11543085091) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825639449) (lf 123155772080156) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 1071941932995690510) (lf 135804116164759) (lf 135804116164759)) (node (lf 3350935) (lf 96766418878476) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 14227767363) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 9371864818334892130348) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 16510050422) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 134150351650836) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 9076897043945958047764) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 810727101253746704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620096901296) (lf 918839882200645678) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925351) (lf 140754334023716) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3449251) (lf 17181474884) (lf 1006739467)) (node (lf 25841409253391) (lf 9371954874934276915216) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012101) (lf 7822320312737077985344) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 1130534361642156102) (lf 7315693613) (lf 7315693613))) (node (node (lf 10035244958226898321416) (lf 711654507528044572) (lf 7674728336952530599984) (lf 10035244958226898321416)) (node (lf 9002857885867424759956) (lf 1144037459110920216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912724066449) (lf 698136016963354636) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248985321) (lf 8560027915313891016712) (lf 17248985321) (lf 17248985321))) (node (node (lf 31337759301653) (lf 12080021539) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 8264961087021922041886) (lf 2056381) (lf 2056381)) (node (lf 1558297153620230170) (lf 1130537656821645332) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3424537) (lf 1153052355886694412) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 7674728322658879438870) (lf 1409359877)) (node (lf 7046750217) (lf 9371648630159615164432) (lf 7046750217) (lf 7046750217)) (node (lf 117111747322053) (lf 17046683694) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1130534359494672422) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 17181769832) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 94561087356952) (lf 3288702993) (lf 3288702993)) (node (lf 59928551710733) (lf 123158724870216) (lf 59928551710733) (lf 59928551710733)) (node (lf 17047609578) (lf 1130538761970434152) (lf 17047609578) (lf 17047609578))) (node (node (lf 936845489248256140) (lf 810734798842003486) (lf 8781695115361749106744) (lf 936845489248256140)) (node (lf 93696104730989123407757334) (lf 864776894657445916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929188018558074372242) (lf 1062934733606715404) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 25502253116) (lf 7305739390291907379208) (lf 25502253116) (lf 25502253116))) (node (node (lf 1279055281468424212) (lf 954868679756505152) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 532541) (lf 123155906297886) (lf 532541) (lf 532541)) (node (lf 15101305037) (lf 1130534358420930582) (lf 15101305037) (lf 15101305037)) (node (lf 3326245) (lf 6789140487533087719438) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 96768163708966) (lf 13221798021)) (node (lf 15772000427) (lf 810727101253926928) (lf 15772000427) (lf 15772000427)) (node (lf 127008023044231) (lf 7896125296833490157620) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 1130533260654116912) (lf 7986815079) (lf 7986815079))) (node (node (lf 6346382602072256233604) (lf 1008913528579162128) (lf 8560081973902582349860) (lf 6346382602072256233604)) (node (lf 92487031301390908245950482) (lf 123151745138712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 138004279394331) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662517) (lf 6493893499862860808200) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801155093) (lf 1144003926154002462) (lf 1153049061915164752) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 7896071240443822080028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130500273023090702) (lf 65426780905495) (lf 65426780905495)) (node (lf 9408965512754617893054) (lf 8560226073697495678984) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86441664369572064459407374) (lf 1008918473160097859) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 9371756731943835041836) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 13288824902) (lf 17114603743) (lf 17114603743)) (node (lf 3391797) (lf 7674521155976508391444) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 135251742343216) (lf 13355901063)) (node (lf 103915728511141) (lf 7822239221555506102288) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874249) (lf 105565330604086) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1130512371275055172) (lf 15503777959) (lf 15503777959))) (node (node (lf 711647915559436422) (lf 100060054863896) (lf 7231952430489609371686) (lf 711647915559436422)) (node (lf 64324987297813) (lf 954868679756480536) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054862) (lf 1130504670667014152) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114783959) (lf 90169080578056) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 1144008874291871788) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 94568603549726) (lf 12953526455) (lf 12953526455)) (node (lf 15101255893) (lf 140754333843470) (lf 15101255893) (lf 15101255893)) (node (lf 3514795) (lf 114358605185036) (lf 3514795) (lf 3514795))) (node (node (lf 3557138469) (lf 14362001475) (lf 3557138469) (lf 3557138469)) (node (lf 11806208975238779568176) (lf 117659287601196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17248821469) (lf 747687708499165220) (lf 17248821469) (lf 17248821469)) (node (lf 3440961) (lf 9002758786880050085908) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 108861718052886) (lf 1138823)) (node (lf 126455045701766) (lf 954842291477086224) (lf 126455045701766) (lf 126455045701766)) (node (lf 614467) (lf 918844280247222318) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1130504672680280102) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3391869) (lf 130855172161606) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 810733698323546136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399305) (lf 112163071557696) (lf 14027399305) (lf 14027399305)) (node (lf 130307833233612) (lf 140754334302278) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 79724190736521) (lf 810737553593761820) (lf 1153049059767681072) (lf 79724190736521)) (node (lf 1499191) (lf 7084261378811794538524) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 16845471756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007225) (lf 6789149491433807593480) (lf 2007225) (lf 2007225))) (node (node (lf 1261021641035644936) (lf 864791188510081078) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2056383) (lf 7896071241543333707806) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 16845553686) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 1153003977508569102) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 8707908120375079010326) (lf 2483200005)) (node (lf 3825508361) (lf 7084261372214724771856) (lf 3825508361) (lf 3825508361)) (node (lf 125907840311429) (lf 100067638165556) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 140754334040102) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787531) (lf 702640711203520528) (lf 17181802604) (lf 112709673787531)) (node (lf 105564995944592) (lf 954857684640038936) (lf 105564995944592) (lf 105564995944592)) (node (lf 59928551661581) (lf 117661435084876) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 1130537662727225452) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 900806791725080606) (lf 9076689904751377694788) (lf 5570207763)) (node (lf 105015777091751) (lf 7084360458003596869660) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531287650685304900) (lf 1098963530625744908) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 69826975227967) (lf 8781478916191355863048) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 121506572181645) (lf 918844288233209928) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 864785690750468140) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 11007123492) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 1153011674090078222) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 127554489745446) (lf 4764803079)) (node (lf 59926403964941) (lf 918813493921431568) (lf 59926403964941) (lf 59926403964941)) (node (lf 8486466154191170060422) (lf 116560312827956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 882806692436803640) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980775231620) (lf 1144003925214478352) (lf 8707691955289546227748) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 864790088797028376) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 1130481580922486792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 81372987424776) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 819749701120606252) (lf 1153052362060709992) (lf 117108525670547)) (node (lf 35737953558581) (lf 9371846795140289593372) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248573974) (lf 1130511268139532302) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248821441) (lf 1153049057083326472) (lf 17248821441) (lf 17248821441))) (node (node (lf 999903581552459926) (lf 13690830915) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 8265006130714777223212) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 15570526312) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 96766955749396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1677860873) (lf 3285391) (lf 114361557975096) (lf 1677860873)) (node (lf 130303739076749) (lf 7379562399781945344016) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 7896125297933001785398) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760200) (lf 1062957274601717828) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86871083442310) (lf 112155286855704) (lf 9002839861568947552294) (lf 86871083442310)) (node (lf 93091568025198314593222676) (lf 954873077803057176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 1130512367248523272) (lf 5436448841) (lf 5436448841)) (node (lf 140204310421687) (lf 107761266884616) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447049751) (lf 123156241842222) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 954849988058660894) (lf 499763) (lf 499763)) (node (lf 1843415) (lf 1130493676355878932) (lf 1843415) (lf 1843415)) (node (lf 3211529) (lf 135249326424076) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436549) (lf 15033172003) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047669808) (lf 864790088797028398) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 1130504672546062372) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 8560117993903508357140) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 130851950936086) (lf 1204363)) (node (lf 3825524773) (lf 5829873768000938803216) (lf 3825524773) (lf 3825524773)) (node (lf 1663171) (lf 13690830894) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1130512369261789222) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3506557) (lf 129756331606096) (lf 24740957888523)) (node (lf 1450033) (lf 10469212184) (lf 1450033) (lf 1450033)) (node (lf 630859) (lf 9371900858127027437632) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 1130533262801600592) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697059465) (lf 963856087936163868) (lf 9076680890955053170744) (lf 114908697059465)) (node (lf 65424767508519) (lf 86871887822876) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008921229187940496) (lf 792718755963994124) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1908921) (lf 1153012773199069192) (lf 1908921) (lf 1908921))) (node (node (lf 237595) (lf 954863182198366262) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 7896107270340352737310) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1130500273559961622) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 101164599672846) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 107763145932836) (lf 10000343173)) (node (lf 7046897713) (lf 774698303832293392) (lf 7046897713) (lf 7046897713)) (node (lf 8412670170696942895236) (lf 7896071253637961613364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1130511270421233712) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 819744752043212816) (lf 17181868148) (lf 95117487743109)) (node (lf 12886352016) (lf 1144008871808172056) (lf 12886352016) (lf 12886352016)) (node (lf 12249124496039062568972) (lf 9371909876321398472788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577880243) (lf 1130538762373087342) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 954849988058832926) (lf 1153035866970128452) (lf 12013723795)) (node (lf 135802102669463) (lf 7084369465202851627036) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916741) (lf 1130485979371716622) (lf 14295916741) (lf 14295916741)) (node (lf 1720444884026638398) (lf 8560172030501967134728) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 990895282651873420) (lf 13422362691) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 11543101484) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 11812429872) (lf 8523620447) (lf 8523620447)) (node (lf 3522861) (lf 8781478919489890746382) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 17181229094) (lf 9597689991)) (node (lf 59926403915789) (lf 1143993478645399568) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 123157382692916) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1044936279022436408) (lf 16577798375) (lf 16577798375))) (node (node (lf 2080514063) (lf 86865915133976) (lf 8707908128071660404772) (lf 2080514063)) (node (lf 31339638579221) (lf 1144013269854748696) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436399631) (lf 16845438984) (lf 5436399631) (lf 5436399631)) (node (lf 65427854778423) (lf 8559955857719852957704) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558553) (lf 116558702215196) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038151) (lf 1130517865209397262) (lf 14967038151) (lf 14967038151)) (node (lf 3195139) (lf 8707502790911056789516) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 963886879429279828) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 109962706092076) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818512) (lf 16846258284) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359035) (lf 114359142055956) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760533807327459983364) (lf 3228021) (lf 135252279214136) (lf 79791760533807327459983364)) (node (lf 8707709976289488486540) (lf 109960827043856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 116560447045686) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1130537660042870852) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 117658683621400) (lf 9003056034351061729318) (lf 44531361898509)) (node (lf 103916265447589) (lf 13690830872) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436416017) (lf 1130531058946473992) (lf 5436416017) (lf 5436416017)) (node (lf 17249001717) (lf 129751499767816) (lf 17249001717) (lf 17249001717))) (node (node (lf 118208171532423) (lf 878301994975412276) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 1144001175226794014) (lf 516139) (lf 516139)) (node (lf 1745097) (lf 828747553519894548) (lf 1745097) (lf 1745097)) (node (lf 3211535) (lf 1153012773467504652) (lf 3211535) (lf 3211535))) (node (node (lf 1026919682161262724) (lf 17046683683) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115557171377) (lf 12080021550) (lf 106115557171377) (lf 106115557171377)) (node (lf 876611) (lf 1130512369127571492) (lf 876611) (lf 876611)) (node (lf 3293509) (lf 8560172037099036901396) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548883) (lf 3375433) (lf 8781541973183208931348) (lf 548883)) (node (lf 30239724199943) (lf 711647907975200784) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 1008906378532012078) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 1071946881670430756) (lf 1990885) (lf 1990885))) (node (node (lf 109960357789828) (lf 3211639) (lf 129755526299716) (lf 109960357789828)) (node (lf 26941189316623) (lf 9371900831738748370960) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 9371954895824997842998) (lf 14027399365) (lf 14027399365)) (node (lf 7315742797) (lf 1130531063107223622) (lf 7315742797) (lf 7315742797))) (node (node (lf 44531361882121) (lf 1597464) (lf 8560118009296671146032) (lf 44531361882121)) (node (lf 134702322458773) (lf 1008923970718318616) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 1130537656016338952) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023657) (lf 6493992579054663139336) (lf 2023657) (lf 2023657))) (node (node (lf 963870385950048390) (lf 1008905283517022260) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548467) (lf 7084369466302363254814) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 1130531059751780372) (lf 778267) (lf 778267)) (node (lf 3522833) (lf 1153035863212032012) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7674674279463350894614) (lf 7158066364012550996100)) (node (lf 7046832167) (lf 7084252365015470014480) (lf 7046832167) (lf 7046832167)) (node (lf 97926681079912863791333380) (lf 1144031961552699438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1062940781927301158) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888517) (lf 3441023) (lf 129757942218856) (lf 24740957888517)) (node (lf 3288719377) (lf 1008893184392282136) (lf 3288719377) (lf 3288719377)) (node (lf 44535388921869) (lf 112163608428616) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 1071984265065775208) (lf 8523735087) (lf 8523735087))) (node (node (lf 114910844559497) (lf 1144000075715338268) (lf 8707800052675719594040) (lf 114910844559497)) (node (lf 93696104730989123407855654) (lf 9371720694350722990108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 936833944040112140) (lf 14295916691) (lf 14295916691)) (node (lf 7852630077) (lf 8560081958509419560968) (lf 7852630077) (lf 7852630077))) (node (node (lf 1269899) (lf 13087719478) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 8265105202209998159902) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1130531059885998102) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 130851414065166) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 130852890460196) (lf 13221601413)) (node (lf 1400875) (lf 8264916043329066860560) (lf 1400875) (lf 1400875)) (node (lf 5839052807) (lf 7896107282434980642868) (lf 5839052807) (lf 5839052807)) (node (lf 15369543845) (lf 1044931880975925296) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 963859940119330832) (lf 8707610890496253411364) (lf 95118293049477)) (node (lf 7717953587) (lf 112155286683672) (lf 7717953587) (lf 7717953587)) (node (lf 114912724033677) (lf 139652339056726) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852679221) (lf 78074452492296) (lf 7852679221) (lf 7852679221))) (node (node (lf 15944596496389) (lf 10940039198) (lf 1153049061244076102) (lf 15944596496389)) (node (lf 7010591510958326464662) (lf 7379562406379015110684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 747682759824424974) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445881521099734106302) (lf 8707754990291166740488) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960965571011592206) (lf 963882476215304227) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864795044384964764) (lf 7822230229749414133804) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1040479) (lf 13154607172) (lf 1040479) (lf 1040479)) (node (lf 3522863) (lf 1153051256509267982) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208351879) (lf 3228009) (lf 127555160834096) (lf 11208351879)) (node (lf 97318390292645) (lf 98965710602256) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 7822284278442500816950) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1130537659237564472) (lf 16040911015) (lf 16040911015))) (node (node (lf 81604190059559036492267526) (lf 98966985670680) (lf 7674638259462424887334) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 1144014369366392856) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054918) (lf 792718755695558664) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577880279) (lf 7305586267904576503816) (lf 16577880279) (lf 16577880279))) (node (node (lf 954862087049461892) (lf 11544059948) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543129) (lf 139648446742556) (lf 4362543129) (lf 4362543129)) (node (lf 135804653068487) (lf 1130534357884059662) (lf 135804653068487) (lf 135804653068487)) (node (lf 3416479) (lf 101164465455116) (lf 3416479) (lf 3416479))) (node (node (lf 1400995) (lf 14228676692) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 8265096202707324796972) (lf 17114325175) (lf 17114325175)) (node (lf 17248821471) (lf 16846340214) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 17181081620) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 96767089967126) (lf 1204357)) (node (lf 127005875298439) (lf 819734300642705424) (lf 127005875298439) (lf 127005875298439)) (node (lf 1597507) (lf 1008911876090232878) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 792724804284579878) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3187075) (lf 114362497499206) (lf 9597722763)) (node (lf 61026049810471) (lf 139647641436176) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490495625) (lf 109964048269376) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 1098987171132375110) (lf 7315497005) (lf 7315497005))) (node (node (lf 10035389090457605750796) (lf 89620667023388) (lf 7674737344151785357360) (lf 10035389090457605750796)) (node (lf 9002839869819446395028) (lf 17046683672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556881) (lf 1130481581190922252) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105589) (lf 8707601867903835865096) (lf 2105589) (lf 2105589))) (node (node (lf 31337759301641) (lf 12080930868) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 100066161770526) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 140754333892628) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 82472901722126) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 8560172038198548529174) (lf 2483101701)) (node (lf 3825606693) (lf 711647909048991760) (lf 3825606693) (lf 3825606693)) (node (lf 125907840344261) (lf 7084369478396991160372) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1098969578946330662) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136398098436) (lf 1597475) (lf 130857722298476) (lf 81000834017453136398098436)) (node (lf 35737416605713) (lf 810742494416699416) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162629) (lf 139651399532616) (lf 59928820162629) (lf 59928820162629)) (node (lf 17047609574) (lf 140754334580840) (lf 17047609574) (lf 17047609574))) (node (node (lf 936845489248256136) (lf 819744752982736926) (lf 9003056044246666379320) (lf 936845489248256136)) (node (lf 101717107957927) (lf 10469359644) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1130533258238197772) (lf 1744981) (lf 1744981)) (node (lf 208914994790460) (lf 7674674271766769500168) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1279055281468424204) (lf 12886237248) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4094074925) (lf 139648580960286) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1130537656955863062) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 7305649321597894688782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3440993) (lf 101166210285606) (lf 1105927)) (node (lf 1053936882281627786) (lf 819734300642885648) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1035945575462789314) (lf 8265060178308352278580) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1071953478740197424) (lf 7047274567) (lf 7047274567))) (node (node (lf 7526974222789667537028) (lf 10939924496) (lf 1153018272636338212) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 376856) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 698134917183275016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443547829) (lf 6789041405042750504968) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 1144001175226966046) (lf 8781713142954398154832) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 105563585773596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 828747553117241358) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249067233) (lf 9076734907762302648328) (lf 17249067233) (lf 17249067233))) (node (node (lf 105014031999119) (lf 1008918479804039244) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 8264961094718503436332) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 16845946950) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 9002686729286012026900) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3260781) (lf 17181311024) (lf 13356032135)) (node (lf 97318390243469) (lf 8264961079325340647440) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101424440460528091144) (lf 9371810780636921724982) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 1130517868833275972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 711647915559436422) (lf 105557613084696) (lf 8560118003799113007142) (lf 711647915559436422)) (node (lf 93089501971846011145191444) (lf 963875879145439256) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407022094) (lf 882790748243132424) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17114783927) (lf 91268592222216) (lf 17114783927) (lf 17114783927))) (node (node (lf 30238650343447) (lf 100066497314862) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 810734797835321374) (lf 12953526453) (lf 12953526453)) (node (lf 14430150857) (lf 9932333076) (lf 14430150857) (lf 14430150857)) (node (lf 3547567) (lf 127552744914956) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044026257412) (lf 14362894422) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 123156845821996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474257) (lf 792723704772952100) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473729) (lf 7231952420594004721684) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 114359276273686) (lf 1204359)) (node (lf 1035927981061849222) (lf 1008885487810838544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 680003) (lf 13422362670) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 882796796832153638) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3416479) (lf 135253218738246) (lf 13624270987)) (node (lf 91277957880799342247591950) (lf 864776894657298456) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035209) (lf 9371864829330008408128) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 1044949473161969744) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 97316511015053) (lf 900805692213452828) (lf 7305793459875714990136) (lf 97316511015053)) (node (lf 31339772796967) (lf 7526983236581629083676) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912656949392) (lf 738675560435449868) (lf 114912656949392) (lf 114912656949392)) (node (lf 2105577) (lf 8560036922513145774088) (lf 2105577) (lf 2105577))) (node (node (lf 1261038683667218452) (lf 878307492667850806) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1466539) (lf 8265006123018195828766) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 738675561106538518) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 90169483231246) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 91270471270436) (lf 4630683653)) (node (lf 7046897701) (lf 7379409277394614468624) (lf 7046897701) (lf 7046897701)) (node (lf 8412670172896167502018) (lf 9371765743541136310324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 828759098861748272) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 711647910458277904) (lf 134156391448686) (lf 95118293049483)) (node (lf 12886352044) (lf 963864884028997656) (lf 12886352044) (lf 12886352044)) (node (lf 12249124497688531386436) (lf 123158993305676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7986896979) (lf 140754334613612) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 918823944785068062) (lf 1153030369411907652) (lf 10134659219)) (node (lf 135802505339063) (lf 7379508363183486566428) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531270608053633044) (lf 140754333827084) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 1153022668803866632) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 846763051944411276) (lf 954873077803057219) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499757) (lf 918828887084220460) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 16845668388) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 6789149494732342476814) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 129753513033766) (lf 4764852231)) (node (lf 26941055082509) (lf 963849490866225168) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 8265105214304626065460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 891813891691561016) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980976582788) (lf 1143993478645571600) (lf 8781478931584518651940) (lf 7527046286980976582788)) (node (lf 8929043885775664726162) (lf 900818886352863256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975260759) (lf 7231790284410349322248) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136283283) (lf 878301994438541356) (lf 1153052362329145452) (lf 117110136283283)) (node (lf 3825655861) (lf 7896125283639350624284) (lf 3825655861) (lf 3825655861)) (node (lf 14430134471) (lf 891797947900542990) (lf 14430134471) (lf 14430134471)) (node (lf 141304291655872) (lf 1153052355618258952) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 999903581552459918) (lf 13691805772) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 105564659515436) (lf 8523341879) (lf 8523341879)) (node (lf 1144037465621446814) (lf 16846225512) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3408183) (lf 101165002326036) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 127555697705016) (lf 40133852274697)) (node (lf 6936768500368374268044) (lf 7527136352371890192400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512069) (lf 8265060179407863906358) (lf 13490512069) (lf 13490512069)) (node (lf 15638257865) (lf 1130533261996294212) (lf 15638257865) (lf 15638257865))) (node (node (lf 86871016292486) (lf 112163272884248) (lf 1153022670817132582) (lf 86871016292486)) (node (lf 101716973740197) (lf 963880277192015896) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 936833943771676680) (lf 6510223437) (lf 6510223437)) (node (lf 140204310323383) (lf 108860778528776) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615985488019) (lf 376867) (lf 100615985488019) (lf 100615985488019)) (node (lf 499755) (lf 963857187447619614) (lf 499755) (lf 499755)) (node (lf 1761481) (lf 747682760227078164) (lf 1761481) (lf 1761481)) (node (lf 3326217) (lf 17181016076) (lf 3326217) (lf 3326217))) (node (node (lf 810742502000967812) (lf 15033720928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187618913452080) (lf 900818886352863278) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 827459) (lf 882795697320525860) (lf 827459) (lf 827459)) (node (lf 3178821) (lf 8781478922788425629716) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 17181098006) (lf 1335435)) (node (lf 2617548809) (lf 6346382602065745772560) (lf 2617548809) (lf 2617548809)) (node (lf 1728707) (lf 1144026463994478638) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 936839992360697894) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3539325) (lf 130855843250256) (lf 42333143932939)) (node (lf 3288719405) (lf 86864505847832) (lf 3288719405) (lf 3288719405)) (node (lf 15772262603) (lf 8265105220901695832128) (lf 15772262603) (lf 15772262603)) (node (lf 130307430383788) (lf 1071971070926241872) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 114910844559503) (lf 1008892084880957468) (lf 7674737348549831868472) (lf 114910844559503)) (node (lf 65424767508503) (lf 6641602571436743295004) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 882790748511567884) (lf 5839167571) (lf 5839167571)) (node (lf 1153056760913526968) (lf 6789194527430081380360) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 253979) (lf 963870386754863158) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 109961766567966) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 828747553654112278) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 107761669537806) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 108862657576996) (lf 11074084997)) (node (lf 7046832137) (lf 6641602564839673528336) (lf 7046832137) (lf 7046832137)) (node (lf 8412670172895966150788) (lf 8265006135112823734324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 891809493645049904) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 864770297789153296) (lf 17181884534) (lf 112709673787525)) (node (lf 105564995944592) (lf 98959536537624) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724082885) (lf 123159530176596) (lf 114912724082885) (lf 114912724082885)) (node (lf 16309182643) (lf 140754334629998) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 963859941058854942) (lf 8560226107782356140102) (lf 14161207443)) (node (lf 100617327796375) (lf 7527091322972686172188) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916693) (lf 10403037198) (lf 14295916693) (lf 14295916693)) (node (lf 14093884494345342271550) (lf 9076680864566774104072) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8117414155484147122316) (lf 13423370312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 1144008871808188460) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 16845766704) (lf 6510338079) (lf 6510338079)) (node (lf 3359023) (lf 8707800029585975410702) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 101166881374256) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 6715425569931664982032) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 40136939708425) (lf 9371954894725486215220) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1130531062167699512) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154255887) (lf 94568939094040) (lf 9003056033251550101540) (lf 3154255887)) (node (lf 64325255864371) (lf 864791188308672536) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449747471) (lf 738675560167014408) (lf 7449747471) (lf 7449747471)) (node (lf 13798732086116386390102) (lf 82472499068936) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117110136283269) (lf 954857689941966892) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655833) (lf 9371900838335818137628) (lf 3825655833) (lf 3825655833)) (node (lf 14967038103) (lf 1044920335231418382) (lf 14967038103) (lf 14967038103)) (node (lf 3219847) (lf 1152999579327774732) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 963886874261880899) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 7822338316140471222316) (lf 12953575607) (lf 12953575607)) (node (lf 23623114846) (lf 15973179502) (lf 23623114846) (lf 23623114846)) (node (lf 3391803) (lf 127553281785876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110510650499205) (lf 3277173) (lf 17181376568) (lf 110510650499205)) (node (lf 8707709974640019669132) (lf 8265060158517142978576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 8265105215404137693238) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 140754334285892) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 117653516083224) (lf 1153049059096592422) (lf 26939175854089)) (node (lf 103916265447573) (lf 1144026463994478616) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223377) (lf 1062934733338279944) (lf 6510223377) (lf 6510223377)) (node (lf 2023669) (lf 130851011411976) (lf 2023669) (lf 2023669))) (node (node (lf 118209782210711) (lf 864790088998453300) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 7084360459103108497438) (lf 516123) (lf 516123)) (node (lf 1843401) (lf 1130504671472320532) (lf 1843401) (lf 1843401)) (node (lf 3408145) (lf 1153018271025725452) (lf 3408145) (lf 3408145))) (node (node (lf 8412526040113556504708) (lf 17046986878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 864791188308672558) (lf 141300197728433) (lf 141300197728433)) (node (lf 942147) (lf 1044925283906158628) (lf 942147) (lf 942147)) (node (lf 3162439) (lf 9076680871163843870740) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 8560226080294565445652) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 774698303697911824) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231151792) (lf 12214255662) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876163) (lf 1130534359360454692) (lf 1876163) (lf 1876163))) (node (node (lf 109960827576454) (lf 3252619) (lf 130855037943876) (lf 109960827576454)) (node (lf 61026184060967) (lf 117657408552976) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 139650191573046) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742765) (lf 1130533262130511942) (lf 7315742765) (lf 7315742765))) (node (node (lf 44533509398541) (lf 139648916504600) (lf 1153022671488221232) (lf 44533509398541)) (node (lf 6936804533563976614036) (lf 14362001432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632368042000) (lf 1130538755527983112) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577798329) (lf 6789140484234552836104) (lf 16577798329) (lf 16577798329))) (node (node (lf 963870386419851398) (lf 1008905279020490804) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548459) (lf 7379517371482252951582) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1130533258775068692) (lf 680011) (lf 680011)) (node (lf 3326229) (lf 8707908114877520871436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3391829) (lf 9076626829067826954262) (lf 1089541)) (node (lf 3825524745) (lf 7822122127965194256400) (lf 3825524745) (lf 3825524745)) (node (lf 97926681115941660810297348) (lf 15033172014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1130533259983028262) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143932933) (lf 3473791) (lf 130857453863016) (lf 42333143932933)) (node (lf 35737416622097) (lf 10603446296) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551710789) (lf 116561655005256) (lf 59928551710789) (lf 59928551710789)) (node (lf 139654017663206) (lf 1130534363923857512) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 792713258540826760) (lf 1144021518205829148) (lf 1153035866164822072) (lf 792713258540826760)) (node (lf 93696104730989123407855638) (lf 810733698323693596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 1044920335097200652) (lf 16309215443) (lf 16309215443)) (node (lf 208914994790460) (lf 1153018270757289992) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1286173) (lf 1144014371850010678) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 117658348077086) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 1130533258909286422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195173) (lf 135249460641806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 135250937036836) (lf 11074183301)) (node (lf 3154485291) (lf 94567664025616) (lf 3154485291) (lf 3154485291)) (node (lf 56630687883271) (lf 109963242962996) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 1130531061630828592) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 963849490866397200) (lf 1153012775078117412) (lf 112710479093893)) (node (lf 3691405331) (lf 116553870065688) (lf 3691405331) (lf 3691405331)) (node (lf 130306960629957) (lf 139653010145376) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852433461) (lf 6051171642093026263048) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 10603749406) (lf 8781713137456840015942) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 7527136358968959959068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1130494775464869902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445881521099733975230) (lf 9076689871766028861448) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777399830) (lf 963882481382768716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 16845930564) (lf 778271) (lf 778271)) (node (lf 3162419) (lf 82473304375316) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 129754184122416) (lf 13355835527)) (node (lf 97318390292621) (lf 9371756716550672252944) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 7896071254737473241142) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 140754334187576) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365067) (lf 98960543219736) (lf 8560081975002093977638) (lf 87420906365067)) (node (lf 64325255864357) (lf 900825483422728216) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423588385046542) (lf 1130500272620437512) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577880247) (lf 7674521149379438624776) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822230220957683957892) (lf 11543273516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 7084324430306089467934) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1130537656418992142) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 107761535320076) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 1144030864524427348) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 116559775957036) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 2097307) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 6789140490831622602772) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 101165136543766) (lf 1335429)) (node (lf 100066766635142) (lf 864770297587499024) (lf 100066766635142) (lf 100066766635142)) (node (lf 565315) (lf 12885426222) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1130500274633703462) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3219847) (lf 127556637229126) (lf 11476770955)) (node (lf 61026049777679) (lf 774704900767711256) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 7822338327135587500096) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 1130537660177088582) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389090457605750792) (lf 107212853067804) (lf 8560181059691454447664) (lf 10035389090457605750792)) (node (lf 9002857884217955877012) (lf 711654506118758428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085524113) (lf 698139315498287116) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007273) (lf 1153011673687425032) (lf 2007273) (lf 2007273))) (node (node (lf 31337759285257) (lf 12080144436) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 9371765731446508404766) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 10066550806) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 7305586271203111387150) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 7674737329858134196246) (lf 4630585349)) (node (lf 3288637449) (lf 6641539514444890226704) (lf 3288637449) (lf 3288637449)) (node (lf 112713432342661) (lf 7527091336166825705524) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1130537658029604902) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720907) (lf 89619861536784) (lf 134156257230956) (lf 86321394720907)) (node (lf 4362477585) (lf 819749693805658136) (lf 4362477585) (lf 4362477585)) (node (lf 44535388872717) (lf 7896161338824648720460) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 1071986464089030764) (lf 7986913395) (lf 7986913395))) (node (node (lf 936845489248239752) (lf 819741998096760862) (lf 7674737355146901635140) (lf 936845489248239752)) (node (lf 101717107957911) (lf 1144000075715166236) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158293) (lf 1071941932861472780) (lf 64327135158293) (lf 64327135158293)) (node (lf 2089087) (lf 8560117987306438590472) (lf 2089087) (lf 2089087))) (node (node (lf 10478020865789331144716) (lf 12885450816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 810742494416715820) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 140754333909014) (lf 14832804045) (lf 14832804045)) (node (lf 3424553) (lf 8707601871202370748430) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 107763280150566) (lf 1543577607)) (node (lf 1417261) (lf 864770297587679248) (lf 1417261) (lf 1417261)) (node (lf 963880284776317062) (lf 112162266251316) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1130534360165761072) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046280383705464964) (lf 9664225296) (lf 7305739405685070168100) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 139646432821272) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 1130480481410842632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443416757) (lf 8781289765007005958152) (lf 16443416757) (lf 16443416757))) (node (node (lf 83418980840614172431630340) (lf 94568939110444) (lf 1153051260938453072) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 7822320292945868685340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 1130504671069667342) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249067201) (lf 1153035862943596552) (lf 17249067201) (lf 17249067201))) (node (node (lf 855771350710796430) (lf 13690830883) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 100067101294636) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 13959913552) (lf 17114587351) (lf 17114587351)) (node (lf 3506485) (lf 90169885884436) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 107764488110136) (lf 7305658333200028598407)) (node (lf 130304007577765) (lf 100065222246416) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532526851584983048) (lf 7896107283534492270646) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908841) (lf 1044942876092203076) (lf 1908841) (lf 1908841))) (node (node (lf 79174434898054) (lf 109955995164696) (lf 8707691956389057855526) (lf 79174434898054)) (node (lf 93091568025198314593337380) (lf 1008911876090232856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879004368910) (lf 1130511267736879112) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577781943) (lf 96766150443016) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 109962102112302) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532897460) (lf 864777994169073694) (lf 105565532897460) (lf 105565532897460)) (node (lf 1761493) (lf 10403086356) (lf 1761493) (lf 1761493)) (node (lf 3358983) (lf 129751768203276) (lf 3358983) (lf 3358983))) (node (node (lf 99517413499013) (lf 1144031964036055126) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 139649520484396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821457) (lf 1130500274499485732) (lf 17248821457) (lf 17248821457)) (node (lf 3506497) (lf 7305739396888977145876) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 127553416003606) (lf 1335431)) (node (lf 1035927981061849222) (lf 9663873040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 954875276826345518) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1130511269750145062) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 17181491270) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 900805692213133336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012041) (lf 7896161332227578953792) (lf 15638012041) (lf 15638012041)) (node (lf 1067481769849749676) (lf 1130531063778312272) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697059469) (lf 918820090991370268) (lf 7674728341350577111096) (lf 114908697059469)) (node (lf 34638441930791) (lf 7822131141761518780444) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159329734800) (lf 747682759690207244) (lf 123159329734800) (lf 123159329734800)) (node (lf 17248886969) (lf 8707610875103090622472) (lf 17248886969) (lf 17248886969))) (node (node (lf 1261038683667218440) (lf 918834384642531382) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466523) (lf 105563719991326) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 91268994875406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 96768029491236) (lf 4630814725)) (node (lf 7046733833) (lf 7822131135164449013776) (lf 7046733833) (lf 7046733833)) (node (lf 7822338331541218279556) (lf 7527136372163099492404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1130504673351368752) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 79167924494352) (lf 135255903092846) (lf 112710479093899)) (node (lf 11879678096) (lf 1008900880973791256) (lf 11879678096) (lf 11879678096)) (node (lf 12248998395249496195084) (lf 139651667968076) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443662547) (lf 1099009161364930670) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 918821190502998046) (lf 8560226106682844512324) (lf 12013707411)) (node (lf 101717107859607) (lf 7896017197248293535772) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531287650685304852) (lf 698139315632504846) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1720444884563640382) (lf 7305793433487435923464) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990878240020267148) (lf 963880277192015939) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499741) (lf 963864884029014060) (lf 499741) (lf 499741)) (node (lf 6510338135) (lf 11141341222) (lf 6510338135) (lf 6510338135)) (node (lf 3440941) (lf 6789194530728616263694) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 130853024677926) (lf 4764917767)) (node (lf 59926672416805) (lf 1008885487811018768) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 117659824472116) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1130512370469748792) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 89620666875928) (lf 1153022670682914852) (lf 1171471)) (node (lf 1482805) (lf 963869282075574296) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 1130485978969063432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 65428660084791) (lf 7305577260705321746440) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99516339626117) (lf 864785697394393132) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813337) (lf 112160655638556) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577650899) (lf 1130512367651176462) (lf 16577650899) (lf 16577650899)) (node (lf 3162371) (lf 78074720927756) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 1144026466477916236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9371810775139363586092) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 15838576667) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 107762072190996) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899086345) (lf 3178869) (lf 129754720993336) (lf 4899086345)) (node (lf 8707709976289488486564) (lf 7822284257551779889168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 112162400469046) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 1071964473856475204) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187857) (lf 116559171977240) (lf 8707800042780114944038) (lf 1187857)) (node (lf 101716973740181) (lf 13422362648) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448785) (lf 1130517864806744072) (lf 5436448785) (lf 5436448785)) (node (lf 140204310192311) (lf 114358336749576) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171532435) (lf 1335342) (lf 118208171532435) (lf 118208171532435)) (node (lf 499739) (lf 1008893184392413214) (lf 499739) (lf 499739)) (node (lf 15101239497) (lf 1130494775867523092) (lf 15101239497) (lf 15101239497)) (node (lf 3195149) (lf 8707601870102859120652) (lf 3195149) (lf 3195149))) (node (node (lf 1026919682631049378) (lf 15033172035) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 918833285130780718) (lf 106115691389105) (lf 106115691389105)) (node (lf 942183) (lf 1130511269615927332) (lf 942183) (lf 942183)) (node (lf 3195205) (lf 7305793440084505690132) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597579) (lf 3244369) (lf 8707610882799672016918) (lf 1597579)) (node (lf 7046750245) (lf 702640709794234384) (lf 7046750245) (lf 7046750245)) (node (lf 1613893) (lf 1008922871206674478) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130517866820010022) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 3359103) (lf 134154378182736) (lf 24740957921293)) (node (lf 35737416622125) (lf 810734797835190296) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 117660629778496) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1130534362313244752) (lf 1957999) (lf 1957999))) (node (node (lf 97316510998665) (lf 10940022812) (lf 8560181064089500958776) (lf 97316510998665)) (node (lf 65424633258023) (lf 7527046286976412385308) (lf 65424633258023) (lf 65424633258023)) (node (lf 7718232147) (lf 1130511268005314572) (lf 7718232147) (lf 7718232147)) (node (lf 2089211) (lf 7231916385199915925512) (lf 2089211) (lf 2089211))) (node (node (lf 1286299) (lf 963870381587324982) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 7896125284738862252062) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 1130511268676403222) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 114358739402766) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 114360215797796) (lf 13221568645)) (node (lf 7046897673) (lf 6715389541134645952528) (lf 7046897673) (lf 7046897673)) (node (lf 1630279) (lf 105565196386356) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1130512369932877872) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 918841536031588368) (lf 6494001601647080685604) (lf 95118293082253)) (node (lf 1466419) (lf 100059182383128) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 9371954912317672259668) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224480056519836713138) (lf 140754334679156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 963857187447791646) (lf 9076734941847163109446) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 7822239228152575868956) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832803989) (lf 16845488142) (lf 14832803989) (lf 14832803989)) (node (lf 141304358953199) (lf 1153029265873731592) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302559) (lf 1144024264971190339) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 6715425585324827770924) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 12349300792) (lf 778327) (lf 778327)) (node (lf 3408175) (lf 1153035863346249742) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 107763951239216) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 7084360451406527102992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874311) (lf 139650057355316) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1130533261190987832) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154239499) (lf 94562496643096) (lf 1153049058962374692) (lf 3154239499)) (node (lf 29140480991253) (lf 963870381587218456) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449698375) (lf 1130493675550572552) (lf 7449698375) (lf 7449698375)) (node (lf 13798732086116386390070) (lf 6124994647185017716744) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 810733704834072708) (lf 963864889196724268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 117658213859356) (lf 4362543157) (lf 4362543157)) (node (lf 16577650887) (lf 1130531059349127182) (lf 16577650887) (lf 16577650887)) (node (lf 3293443) (lf 90169349013516) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 1008922875703066708) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 7896125292435443646508) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818512) (lf 16846274670) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473723) (lf 129752305074196) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79174032212100) (lf 3309941) (lf 108864805060676) (lf 79174032212100)) (node (lf 8707709976289488437388) (lf 112159850332176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012103) (lf 117659958689846) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 936857584546742342) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 123158389325848) (lf 1153052357631524902) (lf 44531361898505)) (node (lf 101716973625493) (lf 963886874261880856) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 1130533257969762312) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249001705) (lf 135249057988616) (lf 17249001705) (lf 17249001705))) (node (node (lf 819742003734659206) (lf 918833290969448500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 417835) (lf 7527082316872943042590) (lf 417835) (lf 417835)) (node (lf 123159665344712) (lf 891797948303196180) (lf 123159665344712) (lf 123159665344712)) (node (lf 3440913) (lf 8707691942095406694412) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 17046683715) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 918834384642424878) (lf 141300197695665) (lf 141300197695665)) (node (lf 106994141370981130044981282) (lf 1130531060825522212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 1153029266679037972) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 9003083046053221351444) (lf 1106053)) (node (lf 56628003266567) (lf 79167924404240) (lf 56628003266567) (lf 56628003266567)) (node (lf 1153027620231119024) (lf 1144014369366392878) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 1130537657895387172) (lf 1876131) (lf 1876131))) (node (node (lf 109960827576452) (lf 3309943) (lf 135253084520516) (lf 109960827576452)) (node (lf 61026184060943) (lf 123154966773776) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 7527172407557188288576) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693645) (lf 1071965573368102982) (lf 7315693645) (lf 7315693645))) (node (node (lf 44533509398537) (lf 139646432993304) (lf 7305793455477668479024) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 15033171992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 140754333794312) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023609) (lf 7305649318299359805448) (lf 2023609) (lf 2023609))) (node (node (lf 13745439023113) (lf 1008913530995081268) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 7527091324072197799966) (lf 1548443) (lf 1548443)) (node (lf 679963) (lf 1071941933398343700) (lf 679963) (lf 679963)) (node (lf 3408153) (lf 8781713105571002810380) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3424597) (lf 7305793441184017317910) (lf 872488965)) (node (lf 7046897703) (lf 85771570872336) (lf 7046897703) (lf 7046897703)) (node (lf 97926681115943859833552900) (lf 1144037459110920238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1071947981182058534) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3506559) (lf 135255500439656) (lf 42334217805837)) (node (lf 4362477613) (lf 1144001175226662936) (lf 4362477613) (lf 4362477613)) (node (lf 42336231399437) (lf 117661166649416) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040935654) (lf 1130537662458789992) (lf 16040935654) (lf 16040935654))) (node (node (lf 936828446616682632) (lf 878296495940796446) (lf 8707908139066776682552) (lf 936828446616682632)) (node (lf 93696104703966975552176150) (lf 819740897712652316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 1130531059214909452) (lf 14430134419) (lf 14430134419)) (node (lf 25502318652) (lf 7231952413996934955016) (lf 25502318652) (lf 25502318652))) (node (node (lf 1279038238836817932) (lf 900825483422752832) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362575901) (lf 9371909846634584522782) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 1071941933532561430) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 17181032462) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 17181212708) (lf 13221666949)) (node (lf 11611234443) (lf 9371720687753653223440) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 9371846808334429126708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 1062946279485440048) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552966797) (lf 1008885487811190800) (lf 6789194542823244169252) (lf 112711552966797)) (node (lf 7717969971) (lf 117653515911192) (lf 7717969971) (lf 7717969971)) (node (lf 121509793800333) (lf 2056219) (lf 121509793800333) (lf 121509793800333)) (node (lf 13724904574675183108148) (lf 6124958618387998687240) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190542357) (lf 13087522846) (lf 8707908152260916215888) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 7822284264148849655836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 792718756098211854) (lf 1761367) (lf 1761367)) (node (lf 9445881521099197104318) (lf 1153030365385375752) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960982613777399822) (lf 963882476215304259) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 98967589650476) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 13288128539) (lf 8523603999) (lf 8523603999)) (node (lf 3375413) (lf 7305586274501646270484) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 130853695766576) (lf 11208417415)) (node (lf 130304007577771) (lf 7084369458605781860368) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 8265006136212335362102) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 891820488761327684) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 100066497314840) (lf 1153018272770555942) (lf 87420906365063)) (node (lf 64325255864341) (lf 918839882200645656) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920481182422974478) (lf 828747552714588168) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 17114783975) (lf 8559964864919107715080) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087519248516) (lf 13087637548) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639157) (lf 7895981169550786134046) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1130538755930636302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 108861046964236) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9371900847131911159852) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 2097403) (lf 15101305041) (lf 15101305041)) (node (lf 3408193) (lf 6789149498030877360148) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 107762206408726) (lf 1597573)) (node (lf 126456052375714) (lf 918813493921251344) (lf 126456052375714) (lf 126456052375714)) (node (lf 581699) (lf 1144019866924613678) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 828753601303609382) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3375485) (lf 129755660517446) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 85764994203672) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638077641) (lf 7896125303430559924288) (lf 15638077641) (lf 15638077641)) (node (lf 130307497500845) (lf 1130538759688732742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389090457605734408) (lf 810733698323603484) (lf 8707800048277673082928) (lf 10035389090457605734408)) (node (lf 9002857885867424645268) (lf 6715326497336932417564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 10403020812) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443580601) (lf 6494001586253917896712) (lf 16443580601) (lf 16443580601))) (node (node (lf 10330428896601853558792) (lf 13087703092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564827) (lf 7527136360068471586846) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 10403102742) (lf 1810635) (lf 1810635)) (node (lf 3391773) (lf 8781325797102559870990) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 8560226081394077073430) (lf 4630618117)) (node (lf 7046832165) (lf 6715326490739862650896) (lf 7046832165) (lf 7046832165)) (node (lf 125908377247941) (lf 8264961099116549947444) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1130538757541249062) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 79169333690384) (lf 135255768875116) (lf 95117487743115)) (node (lf 106114751766673) (lf 918828887084204056) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928820162573) (lf 116561923440716) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679251) (lf 1130534364192292972) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 864777994370547742) (lf 8560181070686570725444) (lf 3422724115)) (node (lf 135802102669491) (lf 6715425576528734748700) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 1130534357749841932) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975227999) (lf 8707691939896383438856) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 103914386137229) (lf 13087801408) (lf 103914386137229) (lf 103914386137229)) (node (lf 499765) (lf 819749693805674540) (lf 499765) (lf 499765)) (node (lf 14832803997) (lf 11006148635) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 8781388847497343172622) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 114360350015526) (lf 2617319431)) (node (lf 59926403964965) (lf 900799095143514128) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 7896161325630509187124) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 140754334122032) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980976582794) (lf 13087408144) (lf 8560118002699601379364) (lf 7527046286980976582794)) (node (lf 16308936883) (lf 819754091852234776) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 698136016694919176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1103514964915290292) (lf 5534689829625983565832) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339626131) (lf 107213926809644) (lf 1153052360450097232) (lf 99516339626131)) (node (lf 1515577) (lf 109961632350236) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 882790748645785614) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304358772929) (lf 8707908112678497615880) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 999886538786652302) (lf 13691543628) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 9371765739143089799212) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 16846028880) (lf 14967038111) (lf 14967038111)) (node (lf 3522869) (lf 91269397528596) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3342701) (lf 108863999754296) (lf 1122313)) (node (lf 103915728511117) (lf 9371765723749927010320) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532530700077006856) (lf 109963377180726) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047258185) (lf 1130531062973005892) (lf 7047258185) (lf 7047258185))) (node (node (lf 86871083442314) (lf 112161125400600) (lf 8781478932684030279718) (lf 86871083442314)) (node (lf 93091568025198314593337364) (lf 12885426200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 891797947497889800) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 101164197019656) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 112161125400622) (lf 47832447000599) (lf 47832447000599)) (node (lf 516157) (lf 900806791724908574) (lf 516157) (lf 516157)) (node (lf 15101255881) (lf 16845537300) (lf 15101255881) (lf 15101255881)) (node (lf 3178761) (lf 130851279847436) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 1144031961552699459) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 819754091852234798) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564942032) (lf 828752501791981604) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 7674674278363839266836) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 129752439291926) (lf 1597575)) (node (lf 3288653861) (lf 1143993478645219344) (lf 3288653861) (lf 3288653861)) (node (lf 1630403) (lf 963882476215304238) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 891803996086911014) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3473789) (lf 127557308317776) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 963856087935844376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560226109437932765320) (lf 116561118134336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833036972) (lf 1062963871671484496) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 97316511015049) (lf 954852741669879836) (lf 8560172056890246201400) (lf 97316511015049)) (node (lf 31339772698647) (lf 7895918118056491204636) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329702032) (lf 1130494775330652172) (lf 123159329702032) (lf 123159329702032)) (node (lf 2105529) (lf 8781397851398063046664) (lf 2105529) (lf 2105529))) (node (node (lf 1261038683667202056) (lf 954863187500105782) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 2056371) (lf 7527172388865490616350) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 792718756635082774) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 96766553096206) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 101166076067876) (lf 9463472261)) (node (lf 3825606665) (lf 86871082516496) (lf 3825606665) (lf 3825606665)) (node (lf 8412634141899923931268) (lf 7822284277342989189172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 882802294390292528) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720901) (lf 810727101253836816) (lf 17181818990) (lf 86321394720901)) (node (lf 105564995944592) (lf 11543085080) (lf 105564995944592) (lf 105564995944592)) (node (lf 12249124497688531386380) (lf 117661971955796) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577880275) (lf 1130537662861443182) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 954852741804097566) (lf 9076734940747651481668) (lf 14161191059)) (node (lf 135802102669479) (lf 98966515908636) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531287650685190164) (lf 698140415144149006) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1720444884563509310) (lf 7674728314962298044424) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990895282651873428) (lf 13422362659) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 1008900880973807660) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 16845684774) (lf 794719) (lf 794719)) (node (lf 3457325) (lf 8560081961807954444302) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79187223900077411688054791) (lf 3195235) (lf 135251071254566) (lf 79187223900077411688054791)) (node (lf 59926672416781) (lf 9664053264) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 9371909858729212428340) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 936849887965347896) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 85766403489816) (lf 8560181053094384680996) (lf 25840603766799)) (node (lf 31339638579237) (lf 12080021528) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747527) (lf 10402988040) (lf 7449747527) (lf 7449747527)) (node (lf 69826975031351) (lf 7674512142180183867400) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 7896161312436369653788) (lf 4362543159) (lf 4362543159)) (node (lf 14430134423) (lf 936833944174329870) (lf 14430134423) (lf 14430134423)) (node (lf 3187075) (lf 7674485122781442850828) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 1144026463994478659) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 7527172396562072010796) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818512) (lf 15838961772) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473719) (lf 108861583835156) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4899151881) (lf 3195253) (lf 130854232637496) (lf 4899151881)) (node (lf 8707655931444491223180) (lf 105562780467216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 7896161326730020814902) (lf 14027399367) (lf 14027399367)) (node (lf 7449976939) (lf 1130534361507938372) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 116553870237720) (lf 8707908129171172032550) (lf 26939175854093)) (node (lf 99517816152213) (lf 954875276826345496) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 1044920334828765192) (lf 6510223433) (lf 6510223433)) (node (lf 9372058511608756486326) (lf 127552476479496) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488007) (lf 1597486) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 10603577374) (lf 516147) (lf 516147)) (node (lf 1843413) (lf 792718756500865044) (lf 1843413) (lf 1843413)) (node (lf 3244301) (lf 7674593209172499939340) (lf 3244301) (lf 3244301))) (node (node (lf 1026915284114751620) (lf 15033983072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744817) (lf 1008905279020367918) (lf 141300197744817) (lf 141300197744817)) (node (lf 843843) (lf 891802896575283236) (lf 843843) (lf 843843)) (node (lf 3227973) (lf 7674728321559367811092) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335443) (lf 3162451) (lf 1153012774138593302) (lf 1335443)) (node (lf 3825606695) (lf 6641530507245635469328) (lf 3825606695) (lf 3825606695)) (node (lf 46734412161093) (lf 14227767342) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 1044926383417786406) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143965709) (lf 3383707) (lf 135253889826896) (lf 42333143965709)) (node (lf 26941189365777) (lf 900806791724777496) (lf 26941189365777) (lf 26941189365777)) (node (lf 1053954476615417994) (lf 123158187999296) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735147) (lf 1062977065811017832) (lf 8523735147) (lf 8523735147))) (node (node (lf 114908697043081) (lf 10469531676) (lf 8781541992974418231352) (lf 114908697043081)) (node (lf 65424633159703) (lf 7822194192156302082076) (lf 65424633159703) (lf 65424633159703)) (node (lf 102158438002440724053245970) (lf 891797947766325260) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056435) (lf 7305703361494888349704) (lf 2056435) (lf 2056435))) (node (node (lf 1302683) (lf 963877534855512118) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 112160789856286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 891797948437413910) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 127552879132686) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 127554355527716) (lf 10000375941)) (node (lf 10920724719606016802824) (lf 7084324422609508073488) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 5839069255) (lf 9371810779537410097204) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 936845489918836784) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 954852740864573456) (lf 6789149506826970382372) (lf 112710479126669)) (node (lf 3691421747) (lf 105557411610648) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 139652204838996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 76974940848136) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 963877533244899358) (lf 1153035867104346182) (lf 1220629)) (node (lf 105015642742935) (lf 7896026204447548293148) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416773) (lf 738675560569667598) (lf 16443416773) (lf 16443416773)) (node (lf 141304358887615) (lf 7674737322161552801800) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 34636696838159) (lf 954875282128011340) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 7084360466799689891884) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 16845832248) (lf 8523604055) (lf 8523604055)) (node (lf 3457327) (lf 8707908115977032499214) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 108863462883376) (lf 13355786375)) (node (lf 90673421238059478307651596) (lf 7822230214356251344912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1071957876786708536) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154239495) (lf 107213926793240) (lf 1153052357497307172) (lf 3154239495)) (node (lf 64324987412517) (lf 1008906378532012056) (lf 64324987412517) (lf 64324987412517)) (node (lf 5033746447) (lf 747682759421771784) (lf 5033746447) (lf 5033746447)) (node (lf 13798700558169410289718) (lf 6789077433839769534472) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954848892909928580) (lf 1008900880973979692) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953542169) (lf 9371909845535072895004) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430036119) (lf 1130533258372415502) (lf 14430036119) (lf 14430036119)) (node (lf 3318163) (lf 91268860657676) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 112161729380396) (lf 17114341567) (lf 17114341567)) (node (lf 23623114832) (lf 16375832692) (lf 23623114832) (lf 23623114832)) (node (lf 3506491) (lf 130851816718356) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900799099506311300) (lf 3342709) (lf 114362363281476) (lf 900799099506311300)) (node (lf 26941189349391) (lf 8265096187314162008080) (lf 26941189349391) (lf 26941189349391)) (node (lf 13490512009) (lf 9371909859828724056118) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 1130517868967493702) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 1335320) (lf 7305739412282139934768) (lf 44533509398543)) (node (lf 134702591025317) (lf 14227767320) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 1071941932593037320) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105591) (lf 17180983304) (lf 2105591) (lf 2105591))) (node (node (lf 963857191810515078) (lf 954862087988478004) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11584834534455200006170) (lf 8264952079822667284510) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778323) (lf 1130512368053829652) (lf 778323) (lf 778323)) (node (lf 3457297) (lf 8707800028486463782924) (lf 3457297) (lf 3457297))) (node (node (lf 3691372583) (lf 17047249022) (lf 3691372583) (lf 3691372583)) (node (lf 869299194305118384) (lf 954863182198259758) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 1062939682415673380) (lf 1892581) (lf 1892581)) (node (lf 3293511) (lf 7674737328758622568468) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p33302 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14bc363528584ae189c2589276a50700e404152658c6a4992940c5c90bdd49962a092648fb3227c3ec837ea4df18c4937527f8c221a9a93ec03900fd113e20b865b0902113a8d9c1e1236549ee01c807c8873105421c52798b5e06d2939c6010d4d132620a804309910bee3ff92730dbd0bd617d82f5073d49de33b868ca4eb183430780228993132421b44c7898e12fc2d2426784ce02441254857911a215c2fe5273908a221a3afc75f0ff149c636f88751103222c440526f8cf21a52109c337042549b633c86a6a4cb1054932526b8f1e1e6a934c65b082e11f42275265808e4992933c65d23c549962448438a4c70f94432c5d103a109be2a0815e84cb09bc132839e8ab7219433845578ab6155c2d24865908a21928dfc06b237d498631f853f24411aa620a86a8a4bf19542a484468697016c041434986920e2c1a5525d806e044491b525b8016001c0be5259800e05fa225c4170895495e24a8084a4ab0194227430f8dd21bac0c0430b861e0e0c1855253833616e41ec873722d207128d9c06b236506162fe86db10ae22344414181830a004c0c051e18dd64782928d25124a640fc1189072a4a708d411e9036a4a33bdc77782331dd1493e85c904705d23f8a926c1df008207ca925c3cb0b7647f256dc36106a60d7456d52498266057234dc019016a45f234bc69b0c021a5a923c0a124021a2c12f9245912e1ede43987b6a48706d4099917c8f731fc43dc4333848a0a520fdc64303f5074e1c383810b96074a197c333065e0e7a920c13302fd48fe38e80f0a2f745ec14a523d89ea32ca91dc13302c548e604580eca46f022c0665187833e461c2d2523182a248c210ac66704291f86454837f0fe21f8291ac32511461f5644487d4a467105431f843b0b5e150c0db52318b5e06da0dcc19d037121de446887681d7022c075522f83c6091c011522d802a186a43dc6630d4d21c6438887aa457011c0af522983c2198c30d52278276155c29452118cc6017410847fb80b248423b7c7fb11161dba6c4ce6305c63622912c53124472254413c889104d488620a848b007a10e290fc61b0e3e1adc2d2489187920faa3b1c8910ec6487642485da88471034211521b91161fea90cd2192436414410b903ea43708bc1119032a43340d4831821d2091485e2c985a30999484e38f9212a42b103431184630845484e35a85a4a4230244074520f8266057a069c5d107ca1d1a067c0cf0012034a906c501021547f68fe85daa41716b421484cca4131c742e686f50e89481e0cd83d102d60712902c19b07aa03840e346e187be1c74370874d0e89480e1e491d6a4030ecc3458728a3ff17748fec3ef23f7213c42887ec83a3067c0e851f98b921c743a791f787be1d1a8fac54f08131d943ce41678b26162c0e9416182c2002c0b3440783be00ec32082ff03f1021e2048381080d02160438007010947ce02d80848eb7011c21a4759800a1d6c3ac51f18cfa127a8f7c08f097a03328f6c5dd23d71ce48f4c89d108d1e264448788a3cf18d421951e58c6e19d28f1c1e1066a084a8f0c3e30e85477e0f0865d042147762d684d0a3b70b2c1a251d9808e058a8ebc3a907dd475609981828e931c743a4444d882e11328e9c477238521f620a81df0092008a262c63b098a10ca3afc75f10f935866b18d610b4947463218049086d473e42287f88f4b22343d2444d8abe11dc226447988f21ea632d91c2826b04d41cf47618ec21ea23c2c7610f0902560d18094a39b027c0508b20a397105c22651c3882e113a8dfc41723851dae3d185dd0ed6214a3ccd1bf0f31472627291798ece1e7a40bd179102d471e8db888ea38b1c7410a86630cce1d228e1c669089d47060f08214a2bb16ac8ae4811902246fe44f8846a37b055c0a8802288a7105c22951ada35a17728d4c19d235146ee1dd8404a3731fdc3bbc8850eed469e0ce91a6a36f227c4084869910a21a28dac5a909991f3e3b587ce8feb22343fa51b38cd2084a8d8c869110a1fda417c89f105d46768ce882ea35f1e3c42447678ece205a3d9c8930f6546b68b78848906f214441b47658eca20ca8d5c7d5111220528d4c5b1234f0eec0dc515f8b62457a8d2c7cb11121e423a1c71d0e85468e0cf81a301d5468633c8692a33f1f2c4448894a33b227c3e3519b8bfe180435251998f2a22628cbc0711dd9465644e888ea32703140dc519183c607941cf518f94f20aac5ec518d843a4112355c3c70d55462e8bf83eca3131f9c3c7c8930f1d1e068bf83ea8ed31da43c05187827607423e4c8930f91461620c841b0b49460e28d8534a303146c2a741a9833206a28bfd16f0fcd45f60dc81b5077e058a355c2bf06491aa631f843881e31aa430486aa81df03bc00880f090ab22a41f587ef8ed61fba3e1c76b0f851d5e3ab88550bf945ee8ba8738a2f321cc4525177852a45d645287bf90e61efa3ddc89f0f7545ce0998022a2e3067c0e9516f912622428b6c7e522d7227c3cc5169914e1e8642887a0913b227c44e5167812e09e28b2c3b707fd458e1f79161913a227c3f2515f833a031c8aec3c10371456e1e483a703320a741f7809d0fda06ac3cac7690f291dee0cc809d0356042c1f9c78f11261dea1f8c5b70bb906de0ce81b686df0fcc1b783f0a2b306641d381a8a2af066c2dd83cb038945561ac83c707e1) (ReplayFast.packedGroup 6 0x1a2c7be823d1d813b1e053868b1eb13b167d9823d0466089c762934f1d8d3ece765823504523ea47d9934f83ea07cc2ff8007251d4d362d581b8a69701a48e5520d8142035c14f81c7241a281e3bf879e9407281c0708a02a59718dc01d81f6836312049654165807e05940ce81b10b4945ce0309172a5fb018c97e53498b9e07429a3c065254918ae297862aa68b018c42e527f8c1649fa9a1c3f7073d15663218558a657011499553418b9e45c299fc00703f1478e03391e286070114320830303f14cf62798b06a67720c42a55339808610d296fc47325bd10ee321804908754cde33f824aa66b1694999c1370a514cc617f81f88ab3012421c45538ab2154c2d2532f8a821d6a996c643090621022a1c0470a8521060218840903f203440f532b8c6e4ca617e81f8a64f18bc2114485890a19d2992c2cb068d4c8e035928ea643046c076531fa63a4a3c2ff81f903ee0bcc131839f0662083298ec26905f207ca98dc669251d4c66131839e8edf1dbc03c531780ba020a98ac82710414c4e32081f8a62317fc8e1530f8bfe07da986c0c1099d4c2e02e91dea61318dc0fb53078c8607e2982c64303ed4c0e13581f6a603016c03e52ff807607ca3e9c05d00f9113e02f844e89ab1f4c19244cf899e163c26a52fd8cc6470295ac133256a490229ec3e1068d14ee29e853aa07740ec7c952fb89421a4297cc7b70ed94bde2ed87db10914bd609991d8a5e7199c94752f18c121a42977c3dd08094bb632b926ca373189c044802f04ae02a48dc8422a42b12ac90a52d387c60e7a81dd2d320754bae3c79158a5d30e140dc52e78c3e19c2972c8610ce1114e3308452a5c70f94970c5d122e14b4e23f92d2a4bf16a42654c6d82a604f25ccc02f24bd18ae3158340970b2e145cc816b18d92e160b7816d17094b7e2a08438a5bb00f431a8436a5b716542f7503ba07640f296cc3bb036d4b5e1ee81cca18f0b3409e487390e6433c85f8223218d4b562d881b4903b20743fb52d39f2640f4966903aa5a3172c0e752cf90be19c22a1c5430d514b3602f91caa597017c42c52c98cba19d295ec5d103a94ade6fb8df90b494ab63188674a4bf12b490a503b89b240ea923c63b086d490e6378af506aa31128e2c6570cea1d2c8cd5193815a008a8bec3e11f5f172c8b8489f8ea2021a449c5ab077e06e2446c05b00fd222e2d581b49113136426b8fae910b17243a585a90bdd21ce43990c9043e4302439c227047242f242ec663251d216e334845090b3196c2284425a30a1092428c19d2485213e0ce917c8ef70ec43bd48458766491a421c1e12389210620a92bc907f00dc95b483d80b24ab23f8c40f24bd07060cd81c0838f066c0e341eb8b62464a0ebc1d703d506ae0cc81aa835b06640d641a78332069a210c40d0841109e20684268d570d4435541c9833607220e2c19b0389070e0cd81c2841307641044447881e111a3d1c7f10f451e5e3f887968f071fc43c147dd90a21f72415c851109d2066428882a8fc7214440c478b90a21e2a3b9c7e30ee51f1642287c48ebb21143ae47ff908a1ffa406c8731019201e43988068f5f21cc3d7477f90e61dfa402c88910091f2e44487ca8f5b22243d647db91261f6a3aac8930ea91f7e44f87de80af227c02b47d1913e1f4240ec88510391dd644687748a3f222c28f42c991160b22002c88b000917f642e85fc9077216c2fe483990b217f22c4c8430b11208641e8588903f20fc2c447df907216223eec8410b111f6e41d85888a3f207c28f47c59042147a1bfc7df06fd1db63ee837e8eab1f6c1bf42c98f8a0b2202bc76d00ad00163aa80048ebb1d7400252c78c221a4a93cc19d24f14b16330844aa4ab105c92a41fb83be07ea913c41b244d47c620c91f0a40b1714902475b882a1d6a0b3c3dd02cd47de38e91f6889b01a422644c5882a13128f3c41523cd4b0e32e91e4a2bb06748ae413d834204f235ec71f0d79092e0f1824a8e831c743a047458e3a1d123a3c71d0e8d083e0f0820e893f106424f41b3833a06ca0dac19d036906ee0ce81ba83f3077c0fc41f583be07d20fbc1df03ed08360f0820c886b105421a443b882a10ea228c41708a10b4e0f282d28a53106c29441f383be07ca0e7c19f039d07560cf81d4839b067c0e652c1876a1c9a21bc415086d10ce20a84328acb19942b2526780ce499a133c1e304cd4afe03191dea4130f8c90440d38e3a034a8e8c41523a14af62618436a5770e4c1c683448423008c3068210a57305ec07751f3822e47ca95bc11d00f94ad6072802284fb0174947427784ee0e1413e52b38cd24ac623f91c2a55f11d48e152ad822e01f2955c11701094aa600c80c8a54f017c952c66123854a8e33c8690899318ec264521183c24842950c6630d494a7e42485d8a53b017410947ab8fc61eaa94dc49d09a10cae195839e8ff300f4245834a8ab7156c3fc5299830600640765297812603b28f6c5b923d94a5603e800901d94a4e18d854918d94a460f083370cce083a947c1e104211a6e2d8869a8427078410948259126209233dd18907d1109690985a5027614a21a0c40d0849099e33d8266842b019c0f08341042920ce2c48833111220f2946c08f0b49084e3338212a5171eac2fe87e310b914ee29d85a48acb105c034856508a14a2632b867490cf223443352878c56)) (q (ReplayFast.packedGroup 6 0x3ca3ebc7bf0fad4d8641585d6a6bf03840e4535d8e9a10128bcd17909d144a61ed836907fd43be922825c8edb0afc0ff876d0f7e0a42259c6d7057e12ca7c3c3db06d2100a763c3d90e6e45a40e34ec18cca112a419c5c309324d5a176c5e70ea20bb23dcc6a30e710bb687782ed07723efc157919d1d82142c28684ef106610141e287b9196a32ac6428c29175612640708ec70ae2330a763c5c502e210fc8e481c88f730ee420283c5233a1ee42b88ec722522e2c5cd8b77174a10fc24c85c30d461b5c7c384e2a2533b1c2e38acb15c22c1424c86a301c205c489484e88f730ee420283c5233a03c42b881810f722e0458c83af028a170c9af47b98b8e4d743cd879d0f1e1d949b083af26c62d043dc816b20314d8e0a281a8a6c3171c6228c3118aa05ac21f86d70aa14d7e0d4878d22d620bc9ae8b8b17362e9421f86d702de15429aed207038a05b463e519fa33e0bba9add25b06954d5e39c881709d146761ef874f080943be17682af102b1d4440a42ed8ea20bb27c3c8170e753b1e65a8c75194630646588b9f07a2170c351843f0dae038439d881709d53b160ac81b690670f74202811b1f5d0bb62bb82ec8f731a8c59542ed85da0edc760850b0a1a15c43dc8c75194630646578cb1079e16f41b5840307be32d435193570dae20dc39d481586d6021a3dcc5710a16143476082ed076e1a5c1b580870806046c09083dd07be4d3c07887b910662f9460f868b102920ce8778ec50d162f345ec8be90932170c4194ec5a1de12642e18815180a308460988338a3620cc9ab48158d463f047c380e11d891ee65d58bed18522d8c0708ec689671f8439d42ed9d82142c286881509661ee463a8ca3189a32d415f8353233a0bb43e3882f0aee32bc9ab93598ae232c29abc5c3087e1b5c28d854aa33b1b1488fc577195d0bb61d582ed05de2d5409f881b8b564b62407c6d70e6d1ee624c84b3102a13bc34583b30f7231742e1881b166e066405384b71012203c40687df0f2e225c0d6872b0a5a207e2bb8c5090372054345849910351ee61d9868b09323b0428684ef103e447c3dc872b112e203425b80a726ad1ee63dc82450aee307a3dcc3b30d1612648ce9359014e12dc40787970f7206b41748260a6b32d041e78b2aa33b12648ce93578aee2d628cec3b30d16066405384b71012203c3ec879705c206b2877c19903362c62765c2bf0fb1207e345881b89de16ac1dd81b9012e206a259cf1707be17243a787450da220542858ec10a1a13bc374857721de12642598ecb16b112ce24c911f188a2cdc62a841f03321a2c2de851b103e12ca88fc3ab0d161b143958897113220343ca84b3223e107c5a7511f8756029c0a581aca1df31d46518b55189a32c415f843f0b7a0d4c65786c50a360bb48ce854a85db0ec40f482ec9e2f1d3c1ef85ab077606e409084049d971a2c053881b896e203444b9200902b2f1c1d78ec1179a0afc28683530ea2205440d8f551d963c5a7aad19b25113c5e7608bcd178e0afc1a9881b21de14345ec8ab700ee447c7608bcd17da0f4c2e1850b17be12642778bb903fe3c5c1ee8b691eaa05ac9ac9129a2f2072278bc50d17b22adc03b8ec126ae2da42e58faf03a204649338f16a23f046c09183f51f5e03c47658b691eaa3b32877cbcd177203c476581ff21de3cc632e820e903747e41ef85c90e8a1a7436887051e62021a40ac50d0a162f7c7608bcd0ea22f1c1a982bf09de206c8fc83df0b921d1434e86d1102a3cc62858bdf09323b045e684ef02363ebc5dc8b6907aa07fc2e28f55064646ac274481b8a1a142c5ef8ec1179a1d445e3835309322f642778bed07a63cc440a829902360fd47d78bb91d962da40ff8f5526b20a5c3e1c7c310353cc65e6808702462ee40788ecb03fe44a479890ef08c246cc88f4815979a2f1c1a982bf093220545b483dd0b9645c40e880d502d22ee41e781ff06421f5c3b3935923f21d3c3a2869d09d216f43748be8a6b32fb476585c309d120565e68bc706a60afc24c83d10b8a4d641ef8ecb1eaa2ee427481ff102a1f54190816b156d4d665e383af17b24d5e5e68bc706a62adc03b816b0ea210141dd8b21028a4d560d48fb3031d20de41b88a6a6a7127c2d25165912e203425b4fbf817a06e27d9c78f0f0d3eb613982490d213e161ed836522c93df602281f29d833b047bac369113d3d660b486d1068d3b165b480a716313b061ed850b0236048c15781211f5e4d3c7628b1916d22e7c7ac875106d2100c1db93510d2e3b027accb69269e2c645cf80a71eea0da434b8f589eeb2e7c5b486971f093b163a88ec49d972ee43518bec9d8b04849a782af0246046c2858ec51f5a3b2c7d98f9e9d970484157812307b6142c1b48403076e1a5c76593511eaa3b040708c189d83029c3458ec09eab03845dc4ec19d823dd41188f7c9d970f6c286836908060edc091811b0a163d546518c4d1d962be27aac3db0a1a0da420183b7055e048c08d8f5517b22f1c55b8ecb86c201dc7654f558242046c0538f549f5b0f6c5908b2b16aa03847df836908060edc59b869703d21a2c7d693518c6e07d29a7c5ab234d3efe5908b550d2e1a2c7df4fb3a69e4d347d9534f87763ece34b80e118322ee459580a71f0b1a2c7c24ec587b60da420183b707763b14070869718322ee459580a71eb3) (ReplayFast.packedGroup 6 0x29063868308890b12146dc4927820a12b45204485890a375a314c08901ee02a2242c387073209e4242862919ae249c01e8dc30b26168c01e84d304ae37ca4a7c03d007600e44a7819d163a2abc0a2814717821b345ed494f833a2c741c38593072a167c18685451782052c5ed4927999600f401d80391a52344c1178d250e1a34346898d1b070e164c1ca859f1a620c342a2894e8c53343c3148485070e0e6413c8bc31aa6249c5f0823b2816356a5f0c23b17c239b40248e23845a37ea5f0c10108b62f82493c92704763a026ffc4b108ce108a493c5a30b26068c0cf86612386115423884d3124e03cc12b8d4f1be712c45ef492782022f844934d539786354c257823b1d25354e2d1859309a2040412b806f070e0e6413c812d14812f0e1168bc299f703cc6a94bc3978601bc74b8257090a0e1c1cc82790b4606842c9859f034621f4022863709a608dc67d94010a8a08847098d731c5612c42978bda99f708847074bc3846e18a432b8101070e0e6413c81a103464d148e08bc310fa4d44961836708aa352c7288be1896246e25e1c7191bdd21b643691cf0845253e29782e9178518a64a786291b612ece2dd93da90df336c74b823b251e19746fd46298c52253c74b822d045e4a3c32e8cf68ec3502c09246299a1e164c2d18485007a134c1c3839904f2253c6ed8d29007a18a46f984b117660a145f08de88c5300f411782170c5212c473691df1c2518a610b8629007219dc012819d163a1a34437876117c2075c55781451ae533ae0798d60929f376c2c985a30346068443e84d3090a00ec1c3839904f2253c66582211a2a4a3c32e823b1a49253e0d1819f04ae253c2588bb317c203cc6a14be1976616641c7928f0cce1d243518be0929f33ac1108e13251e1974493c23b1cd912161c3839904f250142428387073209e467d8e271a5206840d1894f124e3ab41428e23042307841084927929e068c0cf80f30342068c6a181e1004610544934d299bfe500c6944e2799f612141c3839904f2168c0d085930346134c20a802303c2502c6a1894f1bfe50246944dff84a6095c6ff4d439a860a1c1418e269a87168c2cc85930b3e350c1428d6099f712141c3839904f2168c0d085930346067c7238d191c9637ac71b825909a6105401181e11c16253c14680f31a8d12161c3839904f2168c0d08593034633ec7238d19281e37ac71b84d109a6105401181e11c16183c303821d090a390a71bcdeb04b206840d18957095e12c471f8e37082a008c0f086071c1610dc243821b19c5503e1c3839904f25012a04cd151a12344c1418255129d50160d081a3281133ee67d81a10346501412a82571a26077c011940d8c261834353540b8346067c079540983ee077c3028022a80b0e1c1cc82790342068c4b18967004525661e583ec92af06840d1895712b2008a493c19f12b2249c0708d4f0962342274fce71091a3a5e74b8217045a337a74bcde90442336a738ce71045e088c6f44e719bf6085c70f4cfb8342068c6948cfb0046077c6ff8253070e0e6413c896299f70e1c1cc827919f6388c73882171bfd39c630281f699f7168c0d085930346078401184150c0a134ca028d2919f607dc6ff4cfb882a39c4302866304a625642568e97045e3a7c1168675092633eaa02d405280f09544b354058c0a501412b8966a80b07dc689494f8342068c4a7894d0045500e12a8d12838705b40e153238cd24c8aa00c2ff03e94ffe05381aaa7fb462c39453fb878e0c841f693f98faa1fa29fbc7210cfa16929fac17502f2008a9f9c4150832132a9f5c24501b64faa9f8c3e10b9e05ec0e853ef89ca4fb63b38834a7d70a7c9f4c3d70d4645ea9f3c3e102ee07329f2d3d727c746bc2ed53e189f616dc9eb91af0bb94f7e2ef810b0f071e0c42953dd8c7e150c21c80c503754f6e0e393d98f32176a9ebc3b1013a06aa89ac517099d3d2689a8f4908b644ea9eac45708ca3ca29e9c6c50e56488c8c145558aaa169212fc3a5053a097a9e8cf0b21b208a486153cf8dd217343a253cda35a480212fc24504bd4f2e28d87dea79315c46535161a2c21cda9e3c0bf036945de35191770e754f16333820ea787091414f8844a767171c1ec86d727654f06031820ca7374e6c44a53bf87b2171c39c53bd8b9a47da9ddc63d03ed1f0e14a87c309d14db609f936c8fc31f8439b53b9826e4ede35b85289e2f16ac78b9280a76b0edc20153b382e21cec8b481c8a5031d3c94047b18fb21ec412e53a9a7520a529d8c36b08054ebe033820ca75b18f40fa53ab8dd61d129d4c7a10f814e9e1dd8f8685bb0b740d653a5827e06ca9d1c3bb08054e863dd82948f8f02fc8d4458785de1f1c3e687d91032161c29a47b58f961ed29cfc6c526f94e7609f8532896f126425b539b904e14d29ccc75d10754e5e1e68736a72b20ac9c9c4f30bad4e461d786c50e4d4e3e41b854ea71b02e40578022a7170b2c18453898b2a13429c3c4cd270b18ec21c47dd8fba22629c1c77100f14e061f5937fa2fe1ca29bec3af233e1c9a9bdc7d50f394de6331820ea6ef16ac0db537387824dca416c52302791f3e10d90e485e320b43e782f0a6eb1e5c41653738b563efa9afc5c526bd4dc631e81f8a6df0ed43408728a6db1afc184432383fe0c8a9b5c0bd03654da624c84e8a6cf04fc185536580b2))) (q (q (ReplayFast.packedGroup 6 0x129c3ef44818fb2211a21bc04f1b72343c07b81011a76016466b44218c0a181c011407b8c7600f4243843680a31244042404f809e014401d807b090236e2028c051009e02ae248808280f73744028804f090a0e641c38631092619d43048b1d007609cc3494051809e12142d1859300a2078431484cd00f610843b980ab1d251dce0278051084201ec3318db9090a47043b9863d007607e411c83671cad1dce2108db9045e40f2210c77300a201ec34e804f03c218a40fe84211cce13646b944218346068402881e10842008c6dc807b268a343c08285a30b26013c31484cd095a04a445e44218ee636e42108051009e01ec9a2803b045e34fc26c8df68ee736e42108051009e07840d081a3082e008c01d8481845e36c2210c48500a2168c2c9804f03c218a4266807b01564d146dc8d0f073206841c381a31cda12b42108417004600ec01c82731bf63604129894e8843356c26c8e80815719e4318869080f73734027805103c206840d1807b0076008c20b85f080f736e40278051090210842d1859303c218a4266848507320e1c13987732636168c2c984cd01562004256892700f62f5c22b84631d0120064378e668ee706840d180230c0a184c34a4421849a1ea421087728f5300eca0244218f524acc21047a9887a02ac12984d71c051dce691825320791d8632e92ac8903013c24a84808be337346e484d71bb51206028865d255a121223cc14927a50146a0580508843168c2cc85930b3e347c12992b680a301446dc84850842350c9768e70884336e423c839908420e1c0288273009e0674240860f129a242c12980a71bee25bc9579216890336e42108051009e18a424084551ce2168c2cc85930b3e1ea42f846298342068c20a803d004512066dc8479073210841c3805104e6013c2d185990b26167c2668e710c5212042f8c5f11c2d18a673885a30b32164c2cf87a91c3617c610b92b688f301446dc8d15042e344a210cdcd281610841cc940b0b4617c41c3805104e637340278db90b2618a43b084cd08f212b4400877304a62f5c03d8926900320044ab47618c5206840d1803d163a008c30a87610d4e350a400c2530ee7136469f47619d3e25b2314c1a10346115c23c803d163a008c30a86a71a86253412988888be30e1c1cc805104e612142d18593082a18143098bc088f313646a7442189b23422028cdcd0346068443e85a30b2613340ef804f0076008c0288db91a1e068c0d081df0076008c43e8dc3095a115c4d88db5044612546e84051882e3722027c1a3033e11e48dc804f1cfa389c74d80f309c2355a027c04f1aa611e48dc9269090a10842f884ad00a117c673384d725da39d2210c04f08f212846a991b924d212141cc81a1070e068c0cf887d04e649bc2108e8709b633ea210c5a30b32164c2cf81a3033e135c26c8cea815702ac68f402b8342068c015887d0ec1013e2428d5308f246e4934804f25da33bc26b8cfe809f36e48dc85a3034216642c9859f0346013c22f84651cce21f411692b6809f46e4027805180a2347a055c4d71a59014626c940b1a11013e6dc822d08f2354c8dc9269090a168c1cc83870b32164c2cf804f04e64adc31884d71399013e6dc84791aa646e4934804f046e1c64729404f88f2068c0d0887d009e009c6dc8d311aa646e493480510be21ff440087f50eea1dcc31480ab00f2088411b84d71ae610842958147199634d26b9ce751af2353a69acd871ae64d1469a45f188f2013c6dc8d311aa646e493482370be135e69a28e128be31c642f8486f89ae39d22f8c051004e08847078d7d0ee201e42f887f70eee21ba2f8c1a3034221f4728819f084610842f8852b1a1a332c2a38d7902fe061c6cd4d7d8eea21be3148d4b268a135c72f404f804e36e423c84851aa646e493486310b4606842c981a3049a094c02787710fea49d4437887d099a49bc0d181a110fa50140228eb509ae394c7338d7d280218ac7454eb59cea361c72f862b28023ad2437c5a30b32164c2cf886f256d49d611b8db8939b4684701486f89b2502c69f404f9b7211e46a991b924d221bc028804f009a385c6cf9267046e394a437cdb904a6009c23c8d311aa646e49348079044208dc4378e171bee394c933932b1b3e061c6be486f881e36e411b82530342068c26b89cd10fa21ba4e6cdb904a609346a98479237249a424285a30b2613349378e75139a361e7018e5f2656361a4e6c027033a2d5404c8147028210843f989cd000949a67498e810346067c26c80f31ab546e66a992691ba13ab638c8ce68e1f18c41ca859f0cf2186c38787050d79386e70d8e131bd212b41298bd688f3354c23c8dd09a5308dc72c4d1b8c624bc433a4761804e00b468d44799b7211e469487609c7f370c22d8dc88ec3389c6dc8761281638fa74bca5714ee391e14e8a449c7f295c8ef8d429c6f08b411b8dee88f3389c67f940b199e138423c8cee9c570e1c1ca9351280a0114184402b8056009c6894e279aa6374438184850cf216641c78e270e261d12713c6570d4937ce22a8df308b64a247404df388aa4a247364d539b7208ec66b4d31820e04046914d298202343a686c051088d332e0d0819d008a057a5f0c21d1bd51dbe3b787f097b706840cf855f02fd2f0e31d8483086f130421b4bc1899a1a5258ec1a1034649d2557c7191c65) (ReplayFast.packedGroup 6 0x338a6cbc64725cd36561528e4688f30ebc23c4d938b864faa0e1c5c10385361e2e38ec69b030eb49b147c588261f1228fc4130a3d0b260ee82c89afb0ec49ff4d378b8e34da407c3d3101d35e61da81aa9113017c4444035806a4c9a5edc06917b518ae019862a9aef016c9204d7387823efa6adc5af1d891fc602392de80ab01543f84d5787ba3eba0f5c19d03d5354e02493049a97123496e485b80d6216a0fdc04903f5350e33d93fe9a7f06dc0dc808b237934de1ec87369a530ed43c7916f03524db49604d25828e348e1da81a8901f16fc4074d198b920f8c3a24d15874a0aac1f44cff886616c49ee4cf78b72176a679c6eb068d1cd62da85da8b0747d40e2431d913a1ce439a8583063a1f62677c1c7140e0432673c5c102da0712671c2af0809337e2ed91e90e6d336e2e883e50e89333e24c8588999716c40dc4be1813e06aa58ecc1319160a9453c4aaf87ca4af24abc37d078e0fa4189828e86534ae497e432786520ddc193490b8b7a146c9f7854c911311ec5eb477580b647523b9c6610d491dc603080f28e1f030434846798c121a4a238c017245910de21b8a09028e287a21bc14b0292280203cc623084500a62388028805746b4394402989824742012cdd7005600946a18773111209c4027806b004a350c444863d04e2013c00381f7049a1c3c0fc82fd0ee6018c033804b086e01e411d8d811a4a36846ad8029030e0224740863d09c213647518e930cf21a4425084c1015237cc3ba938280f300946a18773111209c402780630c7a001c0fb824d0e1e07e417e8067009610dc4858e3b1a8e35dc68c8d970112138401481871c9601e433c87710eea4bec05448899112390c11a8dea911308ec711470f8e1e08f411d8e328e1f34a472140259112009466b865d0e32255c3878e0a92af08841128e3291132224138804f000e18c40fc8719070e0e543868309255a15e46654271808209c2444c0251112338c66d802504563ab2444c8891bd61c6471b4889846208b45574871808a344a437c0491a2500ae0158dd6900321c4363462980c6468a2f8c6290be22c72314cce70c5233da31cc63919ee337c1138ce68057168c0158593100221bc0158025117a255c4448cf3199e339c3148cf70ec211f426c8cee911300ac012886f117a255c4448b1d1a96395c3b0847d09b2394a444c02b004a21bc45e89570b4616642c9859f046217c481e876108fa4adc6a78888917b345466d8cdf0432339a437c02b004a22f438c886e917b168c2c988019a2609b40208049100121be3d3895719fe217443788bd1a7e136c5f04cff8f4e01ac67f8cf319de13646674cff9a7e354c26c8be1a07a08d4749487d81e6049a137c04704dd21be6798ccf09b633fa3d3c86f0f4e33da015cd431a4600ac247887d10de2f842ff928e97c3348c015848f1a8621f44378d370a124bc4947487d9a6e00ac284826d0d2d00ae6918d431a6e04845f0863d1a2609b4022802b0e321c34715402b83ea0b540d181a110fa00ac6e18dd11ada08a411e84671b6a36f410994011bc2377c356862b0ebf1d7c9434be197c2350a691cd43000e344c6ab8be197c21c646914d579a8634dc0038d130236123c23b886f1aa6353c45e84e11a7f356c11a8d3e9aa73a0411a8df69a9f198c9364d43804a335a69bc02519ae34dc31e8d1304da01140fa82bb06d60e1c1ca83090e1a1ea66de823d1ba118e631c87a89a6f2f8438c848f1a471d8468acd15046208946f44d159c1e086c6f74be19b6208d46e84b1d9cb208d46f745f1847a17c2437c86f1c3e086c6fd486f845208d46f447a99cb208a470747a799be087466d4639847a089470f4629846608f466d45f199ee08c46fd42718c7a09c40fb40258c52009432e8495255900966da80251b7a087c10c85f08c5300946de8dd1046608e42f8cdb100a236e2012c0250be218e402c805d00be016c6ca8d971a6e367c11186288c7317c4012804f006e020c58e8639092a2f848f18d931b2e08bc6d0463984e21ea2314cda10c5213846d345f180a200940d0819f1b1e016c0be83351a45014601d8d12804b17c40038025007a00ec01b8039009e18e4300860910de09346878db11b8618bc0288dcd095a34540eb87a7239e4c9c5cc84550cea374268acd6d05d21c446ef486f90de17c231cc5f10c7221be2d1803d0b2600dc003804f00a22006266869680a3048c02846398be218e4042800708fe12446e491a31b9a136469d46398be2001c01b804f007a168c2c98123055e133431c85ff0d2118e62f880390076001c0b48387072a4a3c3488639061a20022f8cd1510de020c23f8b1d24da17c269ac15f061910860d081a3084134c60d081a30c261854011486f80ba21bc691c7191b6236d410e8dd097c339c47218be11c1521be31e8d1303ee09c44374d1f8cbe1a9a68ac051023e048c437c04f00ba1c644374d1384da4eea67dc641266133ae38c830897af047c5e0c037010127362bc843a9363019c19a820c92df171c0e3496d800e03ca40ec81d0845255e0d1819f129f018c079494d876a1ca2493d16d07d9242e72184611c7522f670182351d4521be6dc8dd1044636d2137c1a1033a09ba400c38f072a0db4383834c8ee71dcc705823b1c3d1dce11082291c851c3e11b8e0e8c53005400b86570e1d121e330926c890b)) (q (ReplayFast.packedGroup 6 0x89477b5449a0a208f47755447833e511c376c3bd05964db41a286cb0dda1b94906544781ea51245648c0300e20d6ca238eeea6ab0ed49aa5449a8260ef4a24840328962b7c0388eeb1dde089c3898ef6a897512c58342f785ee0e7aa25c0711a75512607a9447a886503c02d82cd00fa060c00494458b9e3a1aa21c1cd252b016494a540f877a016ca07807ca88343cc78c8231218950fe11990328fa70ef43e9940f83da503aa1ecd29114150ee1de81ed02aa0c1269dc1ff06b63c42314c6291a7550563df9414a8730b2c3758344a86f016c0c1543587be100aa19c06710b950c69bc93c50e8550be0058182a85b08349e08067039912961f384a4a8571bac66d5429984a3204792c07103fe3c9473390e6a84f05a40ea54158d465052a12c6ef02f60d1aa11c16b064950861d483cd284138ee2d78e3aa8430fbc3f2941f913a1ee2a0ec5c7240d506e2578728a59f1d5c96754199e1a08747a8541789f20432a0ac0db052d12966ef84a49c3f0f1c1ac83ec894b129439687531c3d504e07a82b8a82306a496086f3827e1bca147c28f06fa0c82252cb0705aa03d42528ca90a2e021403984f91de9503e01c8304908717441f28842a8170b34183540987521c9aa02c6f50e91500e1b983e8a5674acc5f04ea39d463cc47ca5401871a09ea7ccc0f51f31387e07a8e1e8f73170c3dc53ff9c4e22a29fec3ef27df1f949f5d16b1cad4f768b481c49eb334dc7ac81c4a7a71e3c15593bb8fce0fba9d4c1e523d14e268cc8d78a707162c9c4536d8e4209241cf46cb877a07bc36583069be7171c6f9431d863a0a42998c3e90ed20432995c05901014c9e5f593d716c146e606391b8a5c30f9406a92e0a63707bc365830aa6331184890530589f210fc2725303857a1f6297ec3d5038d3ed67da93c121c1388e06b83d51c454bee0ff904aa5db46649604f9981de3a4c7cc52dfa2e2022c74352dd80ce4a3a8d8d1b10d194b260a7815500454af62c581baa573171490352b7a2da0702959d18907dd4abe8b681c6896f1a2c25b527387920f2c5ba473fa7ea0742252ccc5094a1cfc37f9272a533060c0e85275893a3a1a421c84300c64b82939ce431bbe30945d49217a4063a7e3f28e03a2d648126efc2a518491cfe8f08e9f01a60ea46128ba919020a9406b873f0dd233042e081c722d61f946a3c35707d11cfe8f080d317521d042d981c722d61f9490b83e88e7b17fc93944a5998a316470b84a50e7e1cf434e8d471bbe394c1d48e9f07de1f943dd8beb184a09147014ddf9ca61a74165834503fa2fac61283c9048a480c6ef82909a8f1cfc39e871d077a1a7461282a50792480c3f287e70f76351c61282a5240632043f487890ae63304583921702de01c40ca4d4785960d1469481fd16c20a440ce8243073d12962528d471ca61a745f58ba9184a035c12291ce9a8f336c37586bd9d3e394c34e8beb184a091406d82950f7e1fac90b8d14894b129433982b90d7a0ae41568ba9184a035c0778fb51a8e0d5c93a8c808d7b0ab466d86eb26f2309464081ff06ae4382252ce7d094a1c6c37486eb0d79129673e86cd0d7e15cc2525275877a1c7416583e3073e092435344a587522c1c6608ba9197605b40cd83cb0b82071428d879b0f1e20948b787db1a4a14c43958b61094a457c6594e7d99b61bac73e526f960605c4551526987260e14183524183a2461c0c14c7b95be31ec0b68b888d7b0c3c5838cc11902485c0b7900c859f0b3c35e475f8ebe18aa916c307061201140fb478b8f161fb290bcb0706b23202906c9f713e6186a8fac6ff1c8547a616680229c2f316470b8cc4a39f48141ea93a8a37316c40dd46f38d7e0c32378c6f30de1468e0a780228ed31da43f64f93836e3e4c0dc4fbf80824c2274fc3c91d3d084e03182129f2700fc0664ec7837206dc01f92369d8b46241b74e138556384a75acc0b05463e5c6058c6727823ab60ff82a320913a8e7c98f9f046a08747618e671f293a7e1e38c028207040c7b04df381ae071a0a6cdf30619000e001814c9d3703bc7cb8e9381b603645ba4e8b924e481a743c1d122e201840764e81a2da0fa2179c3bd05e64c6273ec5d107ca336c0e891710dd2018494c4e758032060a70bce17193d39c628a90a09cdb01645574e6780ba083270bce170d020ea41a782ad26fe0dba72fd16f0e51396615d906a9caf03642e281c69ca70aac5f54e5199b6347c0694e4b83da09da71bc2f3073d385e1b38e371c2e2c1a723c8750d8d385e156834f06de1f943dd916b05762fac6408c25078e09140ff8e1720d60a445d487010d3a390e2e883e50e9138ee0ac81ba9c6f0d9c1a782b9160e0ab41b787eb0f5e1dfc3f2916b1902309403883c703fe385c11f8ba903ce17441f28277012e386c0844e33854a480a378c6f10c3534fe2d78d3e896f028427a84b69c570f1c8c54e278fde0fb2711c5c1038d387e15c906a9c3703548b84e1781ae05ac0e04e1387524804422889b06f21fbc1f74e0f87c20e7a12fc7b704bd333e3d18cce9c1701049814e0381b60a526adc3bf1ab537ee0b885c1038937de1b1836e9be70e4c13d4def85ee09ea360c6c110ad37ae37286ed0c3537a614a8ddf8f761f9229ec2cb0a79369e1df81b69b430f549064d9f89264b226cdc3a927f91a6e004869a99ff18fc67f4ce387ba) (q (ReplayFast.packedGroup 6 0xb5c12d523587a61b5c91a880ea6ab0f6472b4379828a4d5214bc69d23c10a4e14b83790525526e31b8276a9331e3c8b781a905ce4b02355c6ab27f34fe41f45497875a052c0d454958fce524e1e383ec9bf70f446fd5491875e52449eb530780924c1aa48c145291f1e449bdc7cb05d5319e0b885c1064a4dec0e24c2fa91e30bc1ae8c66a91f0d4c1ab8c3aa34b4694177548d81d23162989c0412625522e00d800d01953b267649072a913010401f8304a90f03f4776542fa8fe50bc06641bb83763202a42c00702bd520e9079244a9030c240228306a8ff004400380cca8fb171c1ec81c492df0f644b7459b8b5a134c2cd8544a8f74fbc1f45479a48a00ec1825477a3123452a3ac3ed22da5072a37c35b201906ee5838a070375516e3458cb2a6cf1afc9b34f3f8af2145a503c071160d06ee5d483d102d6385c2e280d90f3a3cfc503878909ea025ca2d81bb1965509e0b7816b174506ee2d8813f0375281e0848a07038150969ff8738a82b17343a45413a6f60c82922c30528e207da130d24504c14cde31e86928e771b5c39d4e6d82ee05cc0114e1787a2395a074ce6d284a1cb407482d51c2d3ba677b8eeb043a3ba2976c00701d9385e07a8e169d37024499b4e6d86d603a2605c0d5284d2116736807e8d7b0e941f740e981d23094a0994250e3a4bb41df819d0d7a17441f291911d46505412288451816468c65946bd81ea03a435e82b7184a504c74d546b8f12064a8d1cd5b077e06742d881eb0d36468a35ed4250e9a1af2a12cc25282a364c66251a3a346369a7acc3e12849302e0ce91850b62272a5e8c5c707b245ac44e8f588d7b302ca3580e917a251bc07a82b728e6034c66d83e50e3a4bb41df819d1a3e19fc1cf82cb0d7951ce07a8e9aa7570f8c9d55471860a1904184546fa8d6327aa36c69720c9515e1f083449ca701a40c147c387ae036c35185c309ea12643e14e0f8596383a605c0e928d62f4407a945697a3394c5e88c0aa8d7021c07a80e9056951a63d0837ea2ef170c8bb54678f12063aa32c16b03fe0d6c14754638072057a5e8c2a5053e2f429ccc0cf1ed90c761eb87bb06394bb65b092ed184a456ca0a5303879a0fba976d2ed193d080e102820327314bb661283b725da03a498182cb060e0c240f3813f28260ed40d487930f6e2fac04e9461848a096aa2fc74d28554c0e61283b725da5054122809d076203a4a09819927ae1e343c987b704b6079c6408307079e4c0aa2ec3df28a5516e1ad8071031d153e2de91b7105e13a42c2854ea8b345fc1f75457856e51563a9906aa89345fc960544787ba45c2a22c5ad099550b62e7817b03a94bb69769414a8331e5445352ed8d7e4bb45b0541581d22faaa09c29f17d54bb697693d6a82308cc8724f019e223c041198f12a81f1edc12d53dda8923bbc825822920e52ede15182a9176d4d5e0b48192a4b717448c246ed8cae1bb2864c4f51f693ede8c483ec8b07146c2e085829f6b036c0854fb39f66065a5f0c2ad193d1f3e5f090c90f9e3c8a5f0cbe1045208d485e4f998b864d5a79fc3d119dd218e43488629e330e9c781c14703513b2610e904a9d5b14548304be19e0608747874aed87ba100a371c38b08051b261518c248c730ed45f04525846e08ec11090ea894b2bb43ce40e9894a03a429283df193d14962528c9f06d603a41ed8ead1d920f747338638859f149437186c9059d3ab607483db19023b247568c249d9303a41ed8c8101d20f7414c8cc5184a07fca0a4eb587b2171c9ee93be9727416418c907a8ff7116479f462985960d0a074c4a501d218a41b587fb0c523b241b3942c95db1e240ca47fb98160a8c5c980d7077a03d46dd8eb51b723e5c165839f15da1fec8cb4ec9894a3b24605862901d20d9c7568c669cdb016c7364edf876a5042764c36b0c513a8e0e8806122e139961de8155018606ca71ac07d154600e40d94d77a0923e5c1469066971348e40e64aa3806e01f23d4c7d319d208e467c463983fa083c10693c10cba019c31c8c0315922dd4038835b02d63b7a31cc2a30f52035c5c4863915451f4e6728e35047a39123d4cec91f6a08f47db46fd9c6a38341128ce48ddb19643a4463980e20d6c78d4629894a03a41de83ff193d03a631c80e9094a0dac1b38c0b03fa03d410693c100ce07345c980d71a7a18a41798ea28dcb506478c40e98c720d9c31c84a506d6302c63381ff01ea2bb40388eeb0dca2e4c07480d71f291b96a21930100b600240059445030503a602c80e9001220f2333ce651d5608f468346399f32504c31c86ed077a100c16583bd0d961f4c1a386670dca1bf4947805d08e24db43d48cd68fa70b2c1de80f500ce477c07787d324a2098c7498d769f3318e437680f505963e641a381cd0cce018c9474f99833e0b2c1de8177281e477c9288263073e33646df823d1ba51bb631c93c10dda083c32e8e671f323a4c761823d1f3d35de3148d3d073d1bb6a168639a826511c92d83bd08060b2c1a286ef06860ef437e86f90dda0c246bb8638a89f016491c525ba88e320407a944f15922dd4038835b02d64034777925b2601513ea27904b06b62c1aa29c74d080551466bc83f3021150561e78e93175225bca0a879ea89f07fc640544d8b820f64407817127b9512ea258231044a40caa25ceeb04323ba2a24d449044e) (ReplayFast.packedGroup 6 0x397aa73c011000e0342a72cfb70355538e2dc85bb0b6a2e9aa22c5412889538629f8308a9bf035c5d95199a33248028b3c3cb19cd294e6948d790726459a515ca5314554bf606b92fc88a301a422854dd8022001c06450c1a182177285fc6690c3503fe2dd878d0f1e45ac42481c701fe177207dd0bf01f63b0c0838f9ca9b73c9c22c8f28a9b3445c22d911c829b053421a5361a6c2229a7bfc68b1efd440614f8bd4a1c74404790822521c5535e1c58381060d534600c800b019952362588f689c7704dc0af4e3783be5232706c7cf1c6e391467282291c191f4e1e691ec8f531ea43e94523877e38ea166c523059953360398194a0c73bb483182292091383e0cf8e0ea997057c18554c98ab209ac26747a98f5208dc11d8e5aa96f4b240db4f0f8a4a3c3aa48c3a7035552360f18274a6070ea49815489a0e2425c11e8ef4a90f4744219875b0c7e0c2a319c6330c6e0c1aa3dcf1108693c8e31a84389e270f34a1a414d809205326a1c3b1054e350a66fc5b919bd3c461df8155008606ca081cf23020514962928f13044608e47884f138a4a3c4c10f8f2ca8e70efc9d48309060e077c96454658b62132a5b3cb670d162e72636c0bb00450b361668c6c94a7292c6fd8a528197522406540fba17e03ec07f8ef49d933b2481b53d99c860f942b281d0a5a718ec21950e580be433e01d8080a1831e640e250bf9f2e521c8304f098b764f640e24e3785f238da782c71d05964b4a780cf09217e3c1410e82351e0142fe784823d044e3c02782cf05045242fa784cf09218208641188f00a18343ac10d8f2c9e13433c86082251e1105361de8043008e0532791cf231ed2040477a4f23820a041c75f4103a0c2040c7764f0f9e464384872823d1e1d3c8ea328f23044e3c6aa32c229044a440aa2cc60b0a5118a603080630c514dc610c9034a64f4dc49935443877e06748f4d19123d20e7a141c28705064152993d32717620aa45265371855a4dc2a1ac3a928b25022665c0bf199550a68b79200a84f16ec1e5941f8bba1e640e3540f924e071a5d9c3d517650c8e1e78322a7b716ec1e593daa6e30a841538a38a6c701cc281846a9ceb004473a532785460a6c51f52ed8b5e35ca144c3d503360a228dcc3810e892f8614d8be09f17067c61781d49cfb09e4022937097c309141484bb7a49a133a364c3b50f1e45bc6bc8729012e52da132c26525dd0a268b587d10fb207041448320837703a473e81bb17c2327c5d491b918b106ee36483df176e0eec0dd840498f749347be81b283770a6463d8bb7077639f40dd4c7b86d23e2a3dac7b505d52bb65768c7aa4df0f44a68523d8b5e06e27c5c6c9176e0eeca1a4c2f867a0e7a576d42724dd1ae61f2942b279e060a19ec33d0d711aae1e386aa84cb336c1dd8aed07ca17440e883391d464b8c069819d0e3a1ae41cf8e9b04ca06cc9e791d4976f2edc5f08f8b185e51ca382c705243130be3648bb719b650ac0748c2f17c23e2c383905a9fe300249764fe7807601f27f2cfe71fe208747f24f8b81ea2edc15c4e9383ca007c00a817f06992ede36480f507be4f3c73e8bb706d250c40c087071d2603bc7c58f951f4a0c7c640517585a60e7a73ec6c901ea39f25dbc6c9176e0ee4a1a46b982721ae41694c6787a2319a5dbc0e9160e31641b08bb716c22c1c62c8beb264e53541da9491013a1e4c1be940e90ab170c06d94cc8e7f21544074293a2ea0a4a16cc17124690b5e2e7873e835b066416b82d903591b263648cc4a3730e8c1e5835d28f539661e091b88d9303a462c8e5901ea48f43648be1193e281e5838ec516c11b265038b071cb20ee407a86c926c6507c5d49465080250a2a0fc3dd1dfe38d402d9442a6c730941eb8b61283e4d8a39dc3d30e7537ce1eb8df2a8cb396461283d71be61e7c14c8e930f3a1f543df83b928ca532a72cd48d176e03d41f38e58a91b5234a6b94c9193d53560f48beaa9932fac07481e929aa025c8d494c8a9af03a45b08beb013a07a4a6acf73249a411a200c3db0801469615f91a4a47b457c91e519f87521ca2395d19f0e55487e332921ea4eb165493a54d38292460aa68c79d0faa508aa67c24507561d52977c3bb25dd508e15f83552845533635184e88e570ebc39542ef86aa0bba392c5730a3109768b787250f661d5416f825ca9973e1c64054c98d2e42c4a2dd45b17d53b161af8ec51b01531e1af8fd2a47b145491e90a0a98b126c68f46ab86a21aaaa5ec5ad09a652f426854c38c7a1a428d2c3ad234a525aa60c019002603b2a5fc6eb0e915296a528348a97b10a428b54bb86aa0c92a5cc74d1f0d52de34082769d970f3c765548f875a0514a478d80a8eb0f64a3a5425879a50929fdc2bf27f552d628b90a0a7f70d449fd537d8d8a05249be5363875a4d8c583473b8b7e1cea959c3a7256552cea4b9199272152be1da94aea9630d7c7db8d80a83f507c3c654a581aa5292a57c8a1115252b63db8e2688030da420044e9893213d427454aba95633128d2c14b234952ae3518c24a95305bc91a54a7911e1e341d681a905c24b02a52c1fd0525528e0b68192a94303640e1540587c65012a4fc65b0c3550b61c18346a5f30f84a1642d985c60b6497c825a85af0eac16b549d87c61baca4cc74d0e8951aea3587908f6f0ed4a4c42d78f1a1e4c3ec87b706fa))))) (q (q (q (ReplayFast.packedGroup 6 0x54fc670468d8d1a124c9658085089b0e6c1c4844c8d1b1c4c68345fd8ce6186a03dc7210d2100062fe8001260e11542ac92650d19000603d80011003372c66c845b1b891fc62d085910cca4a1426947858b421644266827109951a361c483970d9a33aa2fec5fd1ba519bea9c8cf108b233b2322c6451b95196633283fe8bfb01ec2fe864588c233622fec0011b95113608f812304f1082600191d080f70004104807b00b21c74078844d1cfe355426d8e88889b1c74078844d1ab217e626b8d62889b1c7407884e109b23a7203dc00108aa0e6c1c48085023e048c6e5844d08b237146a9807b04f11136000820900b2017402d8455010a048c6e580170e421c7c2cb859d03be17e46d18d990c6e186c32c86570ace1c6422645f99b961c8438f81df0bf238846a286370c36195c2708e288bf3372c1c887210e3e165c1cb859d03be17e46ae8d490c6e186c32c8657069a159c6b395371ac517e66e587210e3e077c6e986370c36195c2708ddc889b0e441cb834d089a36a42708d38889b11346a2821f1a9911362268e111c5e38a42a4831b050e3002226c4e1043e3982224ce831cde115c74a420988aa00ec041400188aa0004104803b027b017c0414001827a527c22a84491cde47442ac802910de000c75080010c4a14fc7534029a93e077c32190bf004f38841108e44800716842c8886f2a1e1342000c449293e04f4737864308aa210469380272a5e198475280291d4219dc6a981df217e38840ec8597082e164439085a1073a487c75485590a5647442508645260e0b5412687f10a7e360c75386ad0d8e21d443f80010eae1e140398002800321d443c87570eee00040544449827a1154234866f047a08a422491bf1c29112620b843d0e4216841ce85970b22077c0248d530c864c1ca9791d10ab2093485f921f05aa1984250852b266e38447178e2919f649dc716886b0d5a2002104c13d293e115467c8ced260e156410486210d9a340a104c13d19da077c32190bf19c211542ac852b23a2128498382d51aa60934a4f8cf9089217e42fd853f1a061b1c43c88690d1a0822224c1df027a33b432190bf19c254bc3308d010b2e105c2c887210b420e7490f8d05293e33e40ec84550ab214aca978645260e0b5429f8d030d5a1b1c43a87570cee082667e822310de339209ec4170e42168438f839d0b2e0e442c8871d072e077c20695550c46119c2fe90bf243e186c3228661027a012c034806500be112466a834d19a233846828d01063e0a340ec8c01180e082434f86d3251504f6aaa846703be17f485f845508c604f467081d90e3e1c8420b861b0cc234042cb85910b420e7490f8d0519ea1914311840d089a472c66a8547063e39041138ce90e22340c35686df1106215c33b866519f93906670822319c904f60ef8417217e0e6c2d083970b3a00ec87281f706964a0c09e8023271a025408b81190f5739041118e1c8bfb555423384550abb190431e85ff0c4610341c8839724aa4c44025806900d6017c66a8ce119fa340c668864d0ee6340433b828d0bfa341438383430ab917f60ec86ad063e17f43d58208aaab527c6e95553873616841cb859d0232047c04a802325060d2c09e549f83be18dca4f455d8e3e1c742ae55519d4e39bc7548d832a9f1ab4a91554d805a485285fc7210e3e105c85f54e18ab21504a70554b8e421c7495055498e0e38baaa3c4590c554cb6024839b07124cb45e18278aa8b1c1c754549f8e421c7c20b949eaa8701041358113246d5506034855f08e6472aa9fc285182537fe013861f1bfd54f62588422aa7719946ec53379c3a385470c80291c49199639086648ee71c8438e87728ccb09b499b455d8cca157437b553988c2119c7345537863e15241428c008fe3190c3f855358ea61c6aa99d53308ba118c73455339cfe116473555318abe4d2aa97c7210e3e077c20a86430c3554b67418e6f08b633e240ec6230c4239e2282c4ab0c4e207428250cf80ba433aa95c5e70aa554a673a8e86aa4f1a2c53e5525877606caa91c2e70ebd548617e924caa3f3ba411a822920650a261e583a3057e0fa414487e4aa3b051ca358f02aa370f2c2dd91feaa33036427d9426aa2f20ac2ed5515828e348ca4cd1af0e6918b61ef949883af172c1ee81d0806300c431681d697af12445eb5513808209ac0fb85ff25b94c4e17f9312a8830ef49b686a68ac7158c7604f0da882089410c8f0caa230864873550f84d6354a942c26b1f7d21b6258802f10da4a12a86d0372096086c777550b87ca07428b0c3cd0b7e45849815509a6c24e5aa6ad4d518b10ad61dc82b4aa0f100c7c383df0ded5416a828a7909fa29f2a82c5030a02328aa81caf9156e029c54c50c3a1863c2c79782191e29430ea818231044a430aa81d0d1043643b2a42c013290954061db94d708050b5e1ee82d6a9ff05ac1e88f08a4d7348c93581c4a9fb36049358ce6a9530afca5454fba3f6177aa7cc65b089553de9f88a20a2f303848bc539ba7221b149cd41c987b2072299fc20f041a17fc99f54f58fde0dbaa1cc36728711a6e0ce869a8f730f5c3dc4ce38772338a3b6c3cf0ed912ce1e984b2a56b018495a54f389fa177aa72c3a729c947ae2dc91eb0bb553c61e683c9078e301aa77c3070a860c12a76c3b30e4d53ae1d881aaa9d30e041a34e5f8752) (ReplayFast.packedGroup 6 0x75406c8b6e8cd31b046dd45f59b9e101c2fa803b00be11ec04145f58bea08ec67646658cd201ac8e945f59b9e101c323807b0c3e000443685f5047633349898d030ab600043158cd30c3a157623b855c8beb0a6433687a889030a149918ce0880f02ac6e5407b815600042408e691d0a18f43328e3d00f63a0c36e8cf1007607e416a82391caa101c17e8e8d0bea35fa36ec07b1d061994080c23b1c7901ee3328e3d04e2348431e87210e3e077c03d86dd19e204041108e190cba4b0c30d8509119d1b7671e80010926367c9448e192a7e3a22240c1df082e527c2408ea10c7a199485f8e451c42088467c803b00be11ecaa990e4890354ec24046c188f6048c872448183be1b0485f863d237e11ec24046c19b76088c6db45f58c4618ac3af87f50bea4b922fec55b0d1902ae360923f015510f602c87fc8157135c05586dd0f0a0004390871f03be199c75784ab087a3a9431b89d30bfa328a21ec6dd09ae02ac3c286671d5e12ac21e80010cda328c26c84971ac600ec02c86fd0bfe07dc39181171fcd1c8e02c839b07121ff413c46fd8cda02ac21e80010f0a328c24b85970b3a1cbc72682390446398471491e3253a159c6d48eb90a9232c236ec0ab0f0a1c843988e6f0c6e1c8c0558e6b0dba1bf43988e6f0c6e02ac73587850e421c7c0ef86570c36207468e84af13a520763988e6f0c6e1c7c3908657268a38542388e0b1c72088467687fd82223f9a37ec0ab0dfa39aa3f8c7210c7a09b434c4731815639ac26b84d91cee35449a28e150452088c6768e390e5f00ec41e47238d2239ca37ec4d91aa11b7626b8e768d8302ac6e7468d805e54f2333c7212985120667e823b1c9102ae24080ab1b7e08f4113823919b2199c6db466b9b7e08f466c46678922433c0918dba815702ac3838de289bb000433841f190da349a0e4c4dd0fbd02ae0f88717039202ac6ee954b0cb336fc1138db6839319640f880ab0da21a3421e80010b2e0e441cb859d1d4a1c5c72d86670392368c2b38347252519660f880ab0d1a124438b86591d4a199e67c8e5b2a960894710465981561964390871d2542377232cc1f10e2e02ac91f8e61044e38a20f8c481015619540008721247e39dc31181f11d5e09c431e86910fe234ba0f8c6230caa00041c8867110c2217c3fa921b00aa36a40e48d011a1a00b46ff823b0a8e108c6978e4d09420104090826b0576033492680cf27460d9473a41c9807612441a540ab8d1a02ac2ff848103921954368800103e2207438d867110c21fd430e8ebd1cf6551c6c5461d808a4ca20f8c43d0d1a02ac2ff848103921b4434e866b0caa000439083030e2239ec6c58623006619c4430885f0fea486c2118055094236b434880671d6612c46998bd70ccd072624086d10d3a1a3421e80ab0cd6195427780010b42165c1c885910e3a17b438587530e2e20740f8861d0ce2217c90d805509c219646548cab0e5e175c423916b03922e6ca2381d102361464a8984d28cb3195440e867110be103c38e84910cb219dc36e823d0d82398a36ec6770caa2074338885f081e1c7468186c18d5a21ac3ab46599cba08f467e461d87120e441ff44818d1a374a0f8c38907221962055c68d0e421c7c0ef81f10c3602ac240870b1d55120632a840f00021c74240861f0da51206388868d000212043d4861d0df9120624889ba8157077c38f87210c36003c0fc84710caa1a3420780010e3a120440e86d30d821b7405586fd99fa19943d446dd800226ec24887171a0d1b0638e8001081e195440e86d30d8208a438b8367238238c2369c6fd0ae626ea360c68d00de1ea430ec665047a3972240c00f03f20b540fb80011cde3a9c356875f1b060bf40558cf90042003c00083890b2201bc4dd85790f52057c13581b88683048c04241f18d1a190431e86050c3a195400083890b22077c0f88ea11ce63ac4338886110be1fd490d954700aa13846c28da51abe011409980610046022c695802f068214ac0dc920e83e31a34320861d0caa103c000867703e239bc73c86710d5a218442f88572436076402a8e1525ba36720f8c6770d1a1904302861d0caa1b44277843d081e00041c485970e3a0e5c2ce81df0902151c2b386d30bda1c5c2b9856d136e32ac6528ca90e5e175c424916f272231140f881ef28e2520c5ec868b29da328c360869b0ffa4b2402584468da705a4368871d0ae615b42b8871b195632946548af5069e478c39785d71c623aac75e884b045214bca3344818cee190430e86550da21a34277840f00021b4c6648ea70d5a1b7439787311d5617b438b8e5b2aa222ac3fe885703b607744f887230902175a455c6d107220e5c02a84e11b463574030813303064a3c1a246dd8d5a1c744fc88571616220c75586dd0e2e0d6c72d46d38cee1954207871d0ce2217c90d805509c221ac3ab86ad1b56359403088ab0da632ac2488d03251e08a471648ab994e34342488d0290d727e435189728fe31284017855b08451bf633b88ab13fe27ac36992ce8d1b123c346886b0fe200049618c1300de29e415186fd0e2a38c41108e4e8fe31fc4289486b90d6046c66a868c99d31a8c6554cd59b764afc1108db690d718dc944887e8d1b18dc3468493251221ac08c887f9bba138469e486b8d1a124c042468d8d1a19942478ce50c6e000494492c31a02)) (q (ReplayFast.packedGroup 6 0x181430b920c89032324074898688ef12bc8414475876a11c63c7916f283635e2226c4f313a510f625684ab0661109e3c7916f1a4614bc96044238bda37942f685e10bce379c8c24407883210549f984cd0d02025c198d38912990cae20a908885ff14bc21342099732118c2ad41f186620caa026c04d0edd04061dd8d3e80f7189c346402989b23e92001d1d10182354a000c07b260e0e241cb80010006120ca7040018002000e0018dce800301ec0148721082a1c7c32192290e2e3aec000807b260e0bfc0248bc309061c5c8e884a10202354c1268ebd1d66188426e410180f654bc014865d1ba500a6001807b1aa600a499681010e323a52080c00300f6354c014932d0f5500a603d87191ba600a4241871702020d0468341018e2e38c438c82291ba500a603d80031c3a0824245822919e9000e03d8d53009213bc001848b23a20824041808500b203040944027876a462c4a64003804e01ec0018407020207c4a4f802910de3a820f8c07b2a5e3a14741886f0cba38f41108e188203101c03d8003004e07c4742886f020107c6277807b03e2077c03d8643217e19b4226840780f6000c013864303be33f4678886f293e14fa001c4ef00f6000c238872100f6105438f8643087a48a4a97865d080e08ec21144718e4201ec20a871f0c86120421ec07b2a5e10f42388e450cae101a238c07b2a5e10f4238871d01e2088423a447199f2195c238444d889a4c1a23ac4d71c5110f6336807b260e1134720402780f6190c0ef8027087a11dc23a853f091a33c229fcce519f242fc29f448d887a009c23b847519f23394246853f84463382246c02708ea01ec32184150e421c7c240d22908e111d691f807b1aa61a041cd8389087a09e423a848100f6012429f447580f6354c340839b071210f413c8475091a3a2223ac07b1aa611d487280c123a1123621e868100f6354c1cd838904f201ec24684750092136c6aa853f80b2044403e448d80f6354c8e880c121ca1b7223bc07b1aa61a041cd8389087a09e4013952f293e195c23b848d1a960304042448189b217e223bccf108e3135c680443d80f613bc001c003087615e410441f188e60822055d4190f71009e277807b015610f403d952f03e2198c0558489260e113403d952f03e2198c0558489004d1136037839b073a0e443d4823b1c1907c603d80ab09de07c421ec003139907c603d80ab08e612240f8823b1d06108e26b8ea483e301ec0558473084502ae037868109de01ec98386431aa600041cd85a1073a0e241c88591072e077c8e8855904121344a22853f01820c24055949f217e07c470640ab80f6168434084ef23a2354c2c884d10182082400080ab03e2108e71e840789ae39320f8c10714f102ae03d952f0cc6195c0558dd280f7101c991807a815708a46db407b83e2101ca4f80ab00f600040ef843d1cde388401686270956076421187f3044a396c3888ea708e23a94329844c88e3105c390871f0e3a19848cd861a889b39bc313840d0ee63a9433b87570d5a551221ec0ab087a08a470a443d80f607c405580012a9a1fd44308229047a384497386492a9107c6238840703e24c8c71241f188e2101ca4f8ea1045202ae03d84ef0f0a02ac1cd838903be07c431b949f1cd233c4965848108e23a1413c84ab08ee3a2421e844c88ef1c8438f8476890307c4055949f19e24b2c1268e690c6e01ec27787850002077c3f88e0b1d0a348431384ab0d1a1fdc43487210e3e49dc74484778cae274c30d41f1815607c46e5444d89b635520f8c07b09de1e140f8844d0cce33f2238c07b09de1e1433341f183e2113601d805f08fe020a0f8c1f10ab90cde035885c83e301ec00081f119f233b4323833719ca113466684711731113603d84ef0f0a550c26d8cd0866f01ec0f88ced095613bc3c28481183107c603d84ef0f0a000419b844d03e24c8c1118e14889b113423b44718fea11c20f8c4ab03e111de19b803b00f613bc3c2871d03ee11dc1358e39095632d43518c1888ef00ec0fb824d0c3e01ec00084771a3a12bc26ecd9710c649da23bc03b03ee0934323861f00f60004255927710ce11c643092e6866f01ec73784ab066d113602f85ff25610cde03d84ef0f0a00040f8c47f194501ee05580011b9e01ec340833708e211347418e6f19f2189c334888903e211da226c637293e33c424992cb2512113436e8e8888e30cdc05584dd1d0611c438a8e9088e302ac2fa8673015639540ef871f0e4218dc30d800f0042007423880ab044a084470c45f5a3ca395432e82251c311376aaa833789ba373c19b80ab1b9611dc2aec7731a0111de23d92a71bb90cde055833708ee1c5c7484477815608f472a433789ba373c03d80010aba1c443b98eb70c3e0cdc1148e28866f46cc18883371d721924356867110be220423b86df0a8e216a2aec4dd0ee608f473044dd9b9e19b42fa86fd09ba1ea46e785f509ba101c37e86470aba08f46df455d80f6187c00092e519da01ec30f80010fea1a34666855d1c15137620386fd0c8e01ec30f800109ba21843fa8dbb0e2219943978ced1a061a343158ccd0e46334a397c7110fea01ec30f800104523854716868d0c56345c6ba872384d6548226ec07b0c3e137237ec0ab0cd238f409184910dbb00ec00085970722433c99580811c32355402d828d149e) (q (ReplayFast.packedGroup 6 0xe241c8812107fe1c5c202460d800250342708e050996123428b848f09223a942aec2351a01132e30986050b22105420c855d0d26132a2aec48d13ee184c30286990b22194c2f58e98891b1d44246439b873625e2246c48d0bce16a42c985910c1a18140108017001e185c2ae836b0e320da416981f9238248644c383f507f233322aec57b0aba18343028021002e003c00e88fd07ba100c1dc81f7042219d478048fd8af6183430286750ae2008400b817f11fa50348fc860d0c2e1c6c37b950707b60e0c947834291fb123404385ab19e2179c2d485a70c0a003c30b86cf0e1a0edc201838b248a0abc4c3480188ba11a479a448d891a17842bd855d1376105c20a880111fa4612246c57b0c1a18144dd8675091933c6010800f0aee057a676c51b02924e6a675c3e103a13386870821d2205335608b903a99a706641bf4cd19d02459a667d0cb21ba088c8624bc387a647b237ec6fd1b0127ae25684ab1ed9279e3a585ee93c70d3c99249df8c26181434949d3855e264a4d1c3c907dd264e1dc919c931f41fca469098930f005c007857b00fe233c4dd89e709fe274a4bcc00104e923f620b841511f919be337952c92a70ec412b81aa924b08e4492490387760ffa435c9f70e0b008400b87050ba20f94435874d13bd21ae38285d10e3a105c20d8903135e21ac37485730ace26ec0bd89a30ede120c3f68881105653cc4e9486b8e0a21ac1f2860d002e27ac2da89530dd6176c24188490b5e45bc4f19391131e0d9c94791da92a71c141f285d10042005c94c476b875247f2382c01700421c140be898712a51c868b3916d12b11c16382876b1326120c2db89790832105405f85b1099a13bc39049938dd617341f1940d0e9112362468417082a41fc8458459212d261e20b841b0b9a1ba42b349538e0a254a4bcc44d0e41254e2db8947120625e48b6895292f326bc3b789a292a7481c4bc83cb13251c864818947135e261c4f546538832105427786528e0b1d341ef87210e9a1dac1ef93cf0042005c5e1871d0c261834353874312061d1c2cc91c1003a03cc302800f0c2e0b4c0fc8ccd12a61c14043495387720fe4007860503f21c0c9ee8ec9024640ec1ad8952999b184c00e8405073e0abc125499f849645d24bcd20719ce267a3b5cccd0ed61d344d7476b8cd233344a385bb120626bc46783df01b24f3c4f5876b0385254e4bc81e912a533364a39519119d33261d3951a97871d34309860d0d4e4782486c23912192dbe8fa80d293cf105c20a89e71e921164527c4611e6d27e6389870319b5279e20b8415225a120489d49df8d7207424e6cf03028e3eca4e5c80d1099270635c950a936f10fc27149878ed6459a49fd1fb07d921ae0cf886a91fb38fc66b48c987ca4f3a455c0db09d122262ec91af1b0122060ce85b1230921be1ea94fc90db05bca8e486b8e3a496a2a2c15d0a8914d6a4b93750a691fc63f894d91e59219e12280e1239d218e06c8fa090bf107c83f481d82d63f123fec5c50336146c66791668ee70edc3b947fb8b624f1a3f9c2cb07c633ca3f8d4db08c2119c88947aba0de3bbc23090728f53116c77b478587ca3a1a3c0c3af0f024e420d4d18903511dce165836506111dbe1d48e1e8ebf0b2c1b283db06851cc62db872f89e64f32391c3dd27611c861b593b48dfb46bc2ef46dd87ae47aa357cde71bca4612346ceff04364162339d44b2a1919a627d88ce8ccf21248b793908ccb0f8ca1c465389961132315c5010bb9187e2dc93968bf303647d145f5a296451426c8fc08bd7274c34589668bcb0f749a045a1934605ac0b7893e8aeb1d34671455b8b760f44860448384722482195c57b0655108e33b91b0865726ec20b832b0ab6120c6e484570845156e20b8dcb08b2156c6e944838aea120c211432b882a37148448dc30ae908e61958455082e10542ad823920fa4204230855d1de108e6195855b08aa08e422d84591dee157600b800f010508e61958455082e147c845855b211a42542338ef3082e005c007871720de0204091823920bd156e22a860d0c0a19d228fc32b09061c4c246c417082a123483e845d2101123622b84632119120e20b84152112115c84a448188ce1fea21ed1991af9101e357851f1c8d0cae1958483080e108e2118dcd1b9e15d48504427876e0b2c1b28d288657101c1f88481087a0cac20a88490f1e45bc2138d231af24b044a6813f012e1afc340859b13c51206195848110921e3c8b78d7909622532240c40707e110f620385df065626ec42484270ab50cae4dd857913c61574203832b137652cc21e8509090216dc2ee88490f1e3494481443d880e066424685b70bba211c424878f22de348c6bc92c1129a14b43ef84a90879123620384830657123419584150bca17ac6e28dc323091576203848d882a41fa203c9bb076a101c24685730af615e44f388fd13be146c2ae45758bd2178c8c2455d9e06051c29fc791104e14ca246c48d08ea14fa246c48d0a7f212426e448d89de10543c78d79012e45bc4a68681099e156c21ecd2511e5101e4dd843d09de14fc246840709ba21248b7894d082a1e3c6bc80970d02133c2adc579138112362778575091a2702203c9df139616b4203453f9376184c30686050c2e109c424857b241a13762db85da895f0f341f6448d8b52101a241c6130c1a) (ReplayFast.packedGroup 6 0x47b2680c2a528411da603993030ed2043a67ed16b22ad33ee2148c6e99f30f3467ac3a3296133ce2e58faf001e0742678cdf3180933a68bc920490d70f3466f4535829614d22c1c16d0b050b8e171886a99cb192c31184590ce13386045803f001d33768b88ccd870206e2636c059022249f2623c30b17e7354c2cd4bd78dd634621f9c0652395042608483f3035527fe38e83e5230d0e5e1cb838900020c1436742fb8b52142c2f7405580aa152417d49f78cc607c4107400f801e45ca080c00f02010b5e00782d693bf003ca5b49bb801e51ca4d7c00f2751261e00791e892f3003ca214977801e4b224b3c00f1cd9251e00791a28de3003c3784921801e34fa47ec00f1bd5220600793f48e87003c8de4733801e4e3232cc00f25691916007922e8c37003c914455d801e186a011c00f004511262a092f488374e14268843481031ccc44080810cb10b962dc841a81030204440866d0e8636ea040c733237e0e441cb82e500ba484447e91f301010b9639986450892379c440870b00020e5c1c4830505ca2fcc38e8c471242019c42e86a30ab92486000839707120c146c88ad319b2061c6b746458d1a1912335c70b060d1916399866b110111263998881237e19b4490864507220e5c02e88fd0ff20d0422449219bce22048df89210bda251a490c3890e660e441ff8920928f372c22e8dce924b146c9cd49219bce1c743a9472f8b721cba486c03d086923f69798347041923ce0008db291bf0d44a4948cf978e1a2c62648819ba61c4c6f3487f86b251d2439c03900b604cc0c1856902c50b9600082e51be2381c1738d7085cb362417282e91af521ae0c48acf153a05c456a46af808e1aba2aec0010aba3812224d53308911d0e0008db3045e374a399c7171bcd1c1661086a319851b4e6748c128d5f15040b1469580722232346c05d250519be09b9187070206da1f8c4fb07e103fe1e583a703561e3c07f93ba8cd30d7c39041a7828e069a328ce3322da37ca315c3df28290e161c98385060902c600780b118d9184e00780b7232518368068eef030e3f4a302cf291e5a117479545eb801649622e9c4f71945168683185a11dee088482845a18476088c775455b8f7245a4902451f855a0dba257c827101507262df851b0bae211c44e882f0e6e1ccc2a5837b039112361e685b90ed511362ef8847113a1ee2211d2eb1091105e1d1835f07d90cae1d4924a801f003c19589f6882b17243a0400f882a003c42987ef12ee0a84901400f8e0a003c2db85d50bba1d4c20b4419874e12ba20ac00f135d0a0e77a9071031a3f6211cc4d7213d03ce06a80f2801f12344fb800f0e0a27fa007c00f128e12344fb85bb04720a0c24689f708461132007c00f082a147c4904415801e105424689f70b6e1774423889d0f722432007c2830c2618143e3800e882b1054492400f8d220f740078283055e0ee41ff8605017a549430e82768817162c7434283891a27dc3828283091a19a44fb428393fe12344fb85b904731774423889d0f7225da00bc3db002d08461b291da81e70a0c6bb4035817a09ca010c16b0ab500762dc862a801f08e40078920802f0d94992400f81e61f1c205848d083200d444085170b620eec3098021002e003c00e824b01da06dc0b182110b9e4b5c7078182842327dc38285730ba503ce2f5848d081603cc28a86130c0a1a4c20c840b0042005c007801d024604840fb82112a4a430c1b5816281e71234205850f077644a42f5848d13ee184c3028693081613bc010801701e615cc2db866f03064b5c2d0901681e710641dd840b0042005c007801d0c1a54940b1836b01e60ffa20cc6510af21062337c8f3279a237a329c3d919cd19463e3840b091a3cfa317c6e5043608d487d46278d1a411a30bc8730c2e08ac117821721d5185e67082192821120e1ef874288471f1c2414419881612342874415891a21aa205c9670816108c30b840b001e00740648419082a277ca324617812e102c24689f70f8e24842db93e329d5105ea068417212a132e26b90b6884710544ef84ce88371d8c394440b8c0a003c205841b03ee40f220dc4230c26181434a840b0bd6106c8a387170466448a20dc6130c0a1a5420d44238e26184c30286950816106e2f5914c8817123422689f681e70f74079408190fe372a01ac5970b2200d438986ae806b184c30286930c2e106c20584cb0b22105c00b800f0832105426981150c5e00d422a8080806b12840008415006a38e4a038df4806b5034328862700023a946fe8e45006a095421146518002005c3288ded046a2f5c6724651800208bc11d8bd719b918be0008e491c0208bc75046178c2e184c30286931bb1185e20584cb02360a6420d80d509de164424689f70832105434084d3012e4f7c467460d801e007408a80cc8837184c3028699000217ac7008eb30e261c5c75082331cb9102e3098605082e102c34c85eb1d0a503475784e11abd102e20c84170996164424684150836277c2698e850c2e105c0008df9082a39a4317940d1d121c7420585171d2211542478e830dfe191c3698e8e8837165c20c940d099600042c8871d091a184c302840b082a106c3068d411ac23544328862f0d26134c6af8d690c2e1c4c28b8d5d0dfe11543698d668c1b10642658591082a277c26986170c190206040866e8c2f)))) (q (q (ReplayFast.packedGroup 6 0x78400a801f03ca05fca2b8182926716ac006801f0aee058c0db83c10ae2258c4c588cb0b5606dc1c48619003e14a40ce861500361fec49985cb26a524ce49b893312761a2c23c4d97a10a41f42708f9a9b2315ec21c4d619ac223d26c5c57b0a2501f6307860700fa15ec33a49c1802a007c2e589c080fb03d4006801500fa07840ef8d89aa3e3ba4828821b207d360e1a88d829b0b258c90089ce9b071b24a4a4d7f922e33e44f24d7b8e9623226bac6d71a8935c61e583cd129135a60f081e507c205ec377834c9acf1b146b38d69129235be1e68d649ad307847f48015003e1d2c5eb817d12563f2c0b7831f12761ba48044d67879635969c8917f082d358647194b311a924460a38149122135366a68d611ffe11947fa4d6188b6117c7fb4d4d9daa3b4c22b8ed699b3003400f81e503be0c1c18286cd02bd25560648f62855303d466c82a91a9a0da44aa82ad1ac13536006801b1ace03246b28dbf1ac6353415d4d6583c200540ef8aa3289535360ce8d4c8553359466c80f503c200340f281df00360aa46b380c9033a357415d83db07760d0c8c89301289636fa6aecd5d1ac5359e0f081df1eba3d7c10c8f629acb03d41b482a91ac30ac46b2425384ae4104129906484af096412b903492fb25f436289be99b3358466c4d4d87b60eec8c84cd981ea258c1548d6512c603d466c81e1001a00540ef8d6699b3028407a800d002a01f46b483db07f235340388cd919ae46426a6c0971a9a46a44774d6981ea0aea6b3c07d2a1935960f0904903be40d40f092190436495c7764d6383c2077c81b904b042e416a6b0c0f503c2003400a81df00fa512a6aec1e103be4dc48244d4d91aa027446d4d45857e52ea693c4f714f13416050809f164533eea938a4498f313ec50a4c6d8baa4cf457c47838f063b94811818d1f911e0e3c18ed703163fba3c1c189030e3caa086c10d0f06177202ac31b00a9249ea358d22912b249c0e247858b960bea3b4c5bd09f213ae21f84ea8a47380c3c640eb980a1da4640852314da13ec0758c6907920a9444a452395c21e140758c6918da31e42918c311a0a0f045e68cfb082e0f246024cfb8ed232040758c690f0a1f9c3f6916f1056467c90085df0d0231d427784f719f6133a682c78518da48f463c4c6d8ed232042db85db108e21248b5889d22de4e4461883bf180a48143dc8b8b190a0f946a68ccb18e922563b48c8101d631a41d494fb07dd217e0b68f088fd74d843dc4785980a03ac6348785054a0a7453680bd17991e163b48c810f0a31d40758c6907921fac53680bd179a0e9442f8c850b7213cc8ff485f90be2e2c3b48c8125c6045408984f320c11fae3c28c7501d631a41e4885f1716025c3b48c810a02225497180d502161dfc3f591d6912b1da40758d0518d11e1642f8b8b0ed203ac63480bf22be02d415b8d9528aa17443c2485f81d631a444a85b118ea217c53680bd179a1a2c6934895912a31b453680bf18ea2f346a29429109135163b48c810b764e4a636cbcd01d631a415583a507964ff244acd7314da217e3b48c8101d6546463447698aee31e45708769186205246ae476981d631a42bb857b15c235145368c6f112a17b43a58c850b560efc6d3934d10be025c8af8bcd055613e43b4489581d631a46a2889515c229b42bd8c6f00e615dc63c857118fa16ac77f90b91a7e1b1480d8c3102da0efc6d38b8b269a172c63681ce912b15dc63c8ae114da15ec63780730ae231f435f870b0e223bfc83d94091a7e225480d88270312460a4f3c5c913cd357e14e88909a8b35143fd8ccb027e0efc6188d5d8ae215dc63e892518f1351663a857b18de35142bb8c789a8b4dcc5e69201112a209c3458ae10b56107c2b88c7d08f2146c6188533027e369a678d3550f331e641f840eb95c203ac6a28b8b1aba16342c585ab0b62320463a85bb0bb6211c424916b22de48045e6874d190a0f646788cdf23d625bc6028f0919ce29b4368869d02d231f41578567236603ca6aec0eb1aba32046af8a6d0f8e35cc63a8bcd0e9a1cbc6424d5f9aba320427d8d451716357464085bb0bbe211c8b592fd180935763a880ea90bf31bc63c8c750eb613fc42f40eb95c235146ae8c81269e357c5368b8b01b23e9c075805900e23bfa6afcd4517163c5c642855b180935766ae84f309f631d43e38a6c9abb35145c585df108e45ac9028c049ab31e0c0864d558e0e34626a6c9a1272248046188bcd1ae602f4732858b036645c40e88d4b81ca003a6a2cd4b134234f46408d45108e2274602874d0f7232126a5c9a11a7a32046a2884922de352c63c83bb27221c8c6184d3d877616ac9a68d3d036d352e1ee83bb134235442e885cb190a32046a28847113a1ee46024d4587ba0eec4d08d4d18f235442d98d4b1a8a175a6a8d1711d4624826a5cd4d18f20eec2d781b702ae469c4d080b51a9535361dd89a10a56352463a81eb0d36352e16b873518f935262db93929a8b13cc63a49bb8032004c4dd4d4189ee10fc2354d3fa86e002c4464d3d83ae33846ab4d3987524dfc1f74d33874e02749e994ea9a5716e43b1c7632721349e2d585b1190231d4279802b8b6e0ea40154d218b82459c0b6851b0f3a1d9468ec43f0a9934662e4874f07be1d120d4c3a70352106268bc13f0f1e348a682cc85079a32042808d038d46) (ReplayFast.packedGroup 6 0x3bf24ddc9c1137527664ee8efd13be017499189d9251d277e4e090a70446415a4eec9c10476429a4ecd0930cc6275627090b4938b424c26c909e93831c4c85d49bb845e429a4d2c23d1df9266e9088239a16a11fc24882392125265e00391ca9307023c25e91f092ff073c0e6858b199925c60058007030525ae01d93168ef752646c0471f89f61dea1cbc71f072d1c8e2e889fe8cd30e8c33445d389e6174a17fc3b70e4500ce01982fe8903118c240496986aa52a24aec5bb1b41255e01c930092ab002c4dd421187b60842346c4950d191fce1b387f280630ba4018495181d62d024a4c74b17ad0e6e1c4839a88f711ec953493f80023812101c0011c1106b61d881ac83b30764101493b9d46490249bc37112ad24ae73a942e896716fc259414da5a60532493c3bf13bd241613694c88d570e8c35548ff87464fea47cc5bd26090bce00082f291eb0f5c8bb48e780024c7a46dc5d127b123466ad947a91730f44a11486587be1d349e7433190ca352c9714273927e176a115ce03108d007e4b1801f0c2a181c14c83b91c6e078c0ef8273117208aa143c1e303ca1c741ef839e84570a640f181df077209cc04b8e370d020cc448e401f92c626ac00f8975054a232a00fc29903be078c01a822b123a0e841de898b003e0f24a5888fe803f0a6411583bd03be078c01a8015123a25c4143801f12d5230e1a78e269173031c34846999cbe1f9a143c3a71b0500d61e08034850b25bc14393be8457185430381e303be1a62079c0f31aee3e8c1428f94842f078446d821721ce08748884217842e08bc87d421f83be358c6ae822b043e40ca40ed18d20ad03e61d383cb0b7633241f780f9255d1e1e27d8fb48ef70a7c06d877a8e1324749eb89628de714a49a944198a72489a1a1c501139d06a66c487150ce5063e0f081e303ca36d482c8db7268505761fe9058803f24744c581e1001a007c0ef818f028a3b140ae8fcd042e3f3a0c7c1a90ada063c0f083430dd60f8c7494343920a262c48e818f1ae20d0ca57861f0da20e9c0f083ed069e1edc1a4879b02d2455c4a1418f931624741f08d69031e0d0c20c86d10de624141e694af0c3d1bce67c8d81293227b220cc1e103ca0d141a6834f02d210644828619828a249a1a1c7e70fda1e3c4158d810e6a23e20c7c3e1131624741f381e103ca1bac4bf8345069a0f0c1a78169031e1f9c3c789c0831f0e9c0ef83ed06de0ddc14c86c90f0e23fc0a2948f045a063a0d4c91d0352262ca59881d11ea456467a878f07960f1c4248937132e1cd46b489d88353005448e8983296627720bec6c50a6900562b8801507ce05f43a585c9035246e41a141a9801a007c0ef857702be06a21a1ccd9001a007c0f281df0aee1c4469a41a98e0e1bec185401593f60f9c0be8015069e33641de891d03be1c2478993030d7e1f9c68b830a802b0f9c0be891d0c1e07840068015003e18640f2801b03521bdc1b38cd907020ef41a1817f0de625a445c809d014e23446d489d48de70f9c0be891d03be1bca45cc95519b20ef4006801b1b5203447b146f3879a0e9c6d641a987ce05f46cc891d0de60ef41f3817d0352241445c89ec83530f340d448b9934a05bc49381e503be04fc0a3830d0d9a2792379c3e702fa007c00a8d99030624741d388c311721bcc6b888e7120a25a449d894891cf0fb43f2889d101e239c390892a92770a9c66848b992760f341d383ed0fca227440789511a6622e249dc9a512d223441e3947727ad1bce2e583e702fa24746d481d129e20e040d489691a8627520d4c3a703ca077c6bf86f30351230e1f3817d1b3224741d3899b13da23e44ae83c71a8651d469989c5127636a44614dad9afe4d9c0d44dab8b9607426ccc1e106ce36641a44da9801a007c0ef87850e2e15dc38594ca9b4b0f1c48883ec9b4724441f742578f1e3602129c2531eda095c7ae82551ec1367e6b2837726f9367615f937c9aff51241f6497f833e25fa6b3c3a71f6e3c626b0c1690a99333e2dc8738938324746c088fe937f1c1c66d497f8e3a0f948c849118fda22b641583f0903b207445688f4903b244440e897e91ab0f248fe470992ea258c14e89aa878b0f141b5808711aa0e041e281e503be0dac18381e10e12185a4bec1e103be432ca88910492b70a6c0ff81e9217924ce35180e12765245e2dd92fc878b23541ee894312c6262c46a83df13f623541ed89a1033623544ba82bf078a533c45087b891df23bc4b148e386d60ffa46ac8d503c2077c38c921891ab258c1ff83bb076e23540ef800d003e057447f898b11c62472477c68b139d238e0a28fd104aa3f3246dc1e103be333a46ac6150c0e236c46a86150c0e078410b869320a5236e0ef86150c0e1a4c82048d58d26419229ac51b0a6922b645688e2917f1c646c448ad82962352387c6150c0e078c0ef948b0d2209ea34cce370e1e09ca0bec9ab0c2a181c006801f0c32077c0be85ab131615dc3678163036e0f0445687fb0d3222fc48b88ef0d16236c0a4895a91df23bc0a489be922f410417490ac917f3f747f086c512fa1a2c4ad48ad801a007c2bb81630c0e1864367898b02fa01f445688bf126605240de8d6682fb181c006801f0c3205742bb86cf1ac2262c0be8149103b051448b417d802a007c7f086c51afe1d2c5eb89c102fa265c40e89369b33)) (q (ReplayFast.packedGroup 6 0x11de0068ce087f7003467943f7801a35421fac00d1a790f16006861281630034058400f801a003a080c00d02010b5e00682d6868b00344934343801a25da1a0c00d12cd0cde0068946863300343784317801a2482153c00d11f90a1e006888084b300343a1421f801a1cca0f0c00d0cb1008e006855c803f008c006c01f0e2e00340f0821e8477162c0e842178d46219a00fc00d04760f14126801f042d08ee10b89ab054e007a10bc00d042e1c644be422f8dd2390a0fbc3d722f507969e881df83be43dc10d8f4e83bf08d410e8f1482171f94351831c802b0efc665400d801a005411d81f6802b003400a89750c2a183c35381e5045e1a8c24189fa801b003400a82af0c0e1854349896312ea183c35381df0246045c08e83170632042c14384db22a6096486f410b801a04740918015055e181c30a869307f60fdc0fb810b0b46009426888ee850f3f0c12c8fb083ef00544ba86150c1e1a9c0f083fd07f60fdc143919113f61a8c0fb4319801a047408b801506323d6c6858d0907f60fdc8c843198c2a183c00680150d4e25d415789630c0e1a4c0918117023a0c5c07084db12863e246978d2d07ba0fec8c8431783c2077c81e831704b23d5c7c0828d1eed0c5e8a590f5051a3eea00ac01513e616dc18b831913560a64971894307961daa18cc9ab07520a644fd83cd0b8600548fe89f2802b26ac006801526e60aca18bc00d03c2077c08b81a8862b1d2c85841a98352189a189c1ff203d0be64f58f6485534b8c3a9424f931e27ac23b423b83c2077c45e87150f4d08e678690f321aa086c799422f83be0784101c703031d07960f081df21fa437c10d8f5283c70ecc900868b21dd063e31786e5218a08a486e410b8b22164c8c840c9a35a4e4203ec4fb2141006e1de8f04801b232c14c800d06e60ea41da83b3135624744b1823922be27ec4ba87c3139d0036465800d00fa27ca006c8cb0c2a181c0f0822f1356042c006819d0776457c11c86930552258c4fd89a10b72063c00d919107ee0fd41ee907b1726250c18b925280370f4c4798cc71bce376412783fd1b7e0c6418987e0801b08bc4d588cb053207840f181e503be247411d800d12ea006c04b827b0d02009414389fb0b720f5c0c7872903fe223c4d0916b113a0f6c48b873712861b441018344803735e43c9877f0f0d003648e88cb001a006c0648963013a343c688919107ee3dca11dc91d033208bc4d588cb0c2a181c0f0800d03be006c1fc83b70772262c34980c90552258c38489a1013a1e3415f8f6d1eba3d8c7af824f062a1f6211cc19d07760a1a085c8cb0686181c30a86910532078c0ef8239033a0eec143818f13f616e42ee8849109a45bc3bf8d8504f625d404b810b07ae0a348f64239939e247421e896307721c3a117c8cb0532368c1e489748413489c2d2420387fa0784006819f2322165c718820303a2086c9808d0683ef24fc73082191c5104f62d0871520d63bfc110905880f74de49e2874080d707b44d7405d867e0cec1cf40518c8a4c3c94740298682421c4e090a70052115422c846308ce424c84f8efd00a241a48df86c1103901464e090a70682421c01484671dfa1164849805f08aa2752014c029215e014402e8efc80a3014482b89c1214e37846f1823b047a08d4834907905f2411202ec029215e01ec02e823880a327048538229043a088c77e904500a241a202ec9c1214e0174834806b20ae08a410e8efd00a24112035c05d20d227048538de11bc604f417c9211208a08d477e405d9382429c11d82231dfa484482b40299382429c01490690476088c77e905700f6484485a805d08fe424a02ec07b09ae124484f402980f62704853805d20ae08a410e8efd208a00ec23f8491107a00a202ec07b0682421c4e090a70c4601ac1179045046a3bf402e883f09223dc4104909e80d701ec09e8341210e270485386231bc201ac42e90b50c8e239c02085fd1ee104f64e090a720f2266c4d2406b9382429c6f08de30022001c031805d00d63e9477e9093047a41e498e813d04c6271209ed31d03ee17fc300820f049607c203dc341210e270485386231bc2378c09e8efd005a08ec11e8229046a41a483c9057208a08bc19b909f05f242bc33888610fea01e403d84a11ee20104135812128fe239a17cc63d04da344c0fa8009000e0be49478609049607c41064337891e424c4e090a7045e0d04843802d0c4608246728f7110c20cdc3fa9215215d123e4e090a70452192a19bc9c1214e08d41389044845f270419b413d891e424c4e090a7027a411411789ba827b04f432649d5845e020c01d9044891f276409ec48f208a00ec4ea813d212527564e090a7044626ee83480852556048c4ee448f93820874853448b891e4ab2014d09f0052424a1a0c9c1214e0d0483c848b047a08cc1138efd208a19364b5905689170d0483c89c1214e122c4d24337866e429a325d32320ad0cde325833721250d064dd90691bc2378c1a090570c9a41140248643263a4c8c47381f72126018c1318fa5138b27dc4ea464d8682415c3268efd138208d4853464d807a122c98b43419382429c8c68049137641a44e090a704523bf424592ab01060d047d2805f13890cde326864720ae0cdc85a49dd8052427a4ecd1bf20ad26ee4dd9045009227744ec8fa500b2122c04149dd93ba) (q (ReplayFast.packedGroup 6 0x11ac069869d19b61b44209840f082216f42a588350ece4b84276446b8e9a1034209846b0a662094424873509cd11ae41f81c70826103c208846b12f626141d485b50bb64bdc423885306f620bc3f7874288d7139c2da846b0bb5139e0e389f488d7104c2078411108e214c41787df0fde15341bd837502d205bc0c483ed0fe62642193c1ff064d071e0e3857110c211ac273853113de246468c83df0c4d14c6273846b0b12071c338840f082214c449186e50b564d3c96c83bb012e04fc32c89d71996234c06c880b1215196620684130822236a298c5890a62071a313c7072745139e31386590ce2103420986f109cd19663388571127d139e32c86270ae2071c23589ef23f21a742c48813081e104427385c501aa4b8c49e46598c4e15c40e3846b13de47e434e81990b12104c20784110fb6204c271462788d6189c2e086591012202e0b689069013066439946598b8206644b181c68c4f11ac2c481c70c4e16240e38671081e10446ab892103ad189e4a58531a3f223f468c446b838e19c42068413104216fc2358199123a208c31388ef110214cc29881690dae04fc0a586bf03ae24b43b989288c4f11ac1ec88210b7e19c40cc86270f36339c48e8823034a103420988ef110214cc0b481710da2251a235c8210b7e2184404846b0cb215ec48981c7082224244938d570f0a20d406a88b10ece23e2235c8090b5216240e386710af6103420983f525b21f1c09f880b126222cc29988d908d620a2405c1c7101216a496c813f104219c42068413033624744118532901320840e38809122a0fd449a869311e1202641085bf038e19c4206841311f6066c46b8809101620bc41389270b564e7496c4927838e104c20789091ac2075a46bc589038e103420888d691f720842c481c7081a104448e880911af12d404b934f123d20862b889e88b13071c3a884ef0ae215ec2c489b511f626f446b85710af626d42df85ab1042244a47dc5710af616244da84ef038e346494086d10b56244c0cc85bd1101162627781c7124e4a044fe84ef124e17bc2e5858911af17bc2e585b3038e19c42068413081e208446b92d9077604fc7c38533104620bc48e854b03361b5c49648d79212196632c88d69043071c33881991042220439983db06d23e1c3688169285920862068413082206644108881104e1b5c299814711d116260e38571127a13e427888c5138e1f1c48c858911f5249e4a18926928f071c33888d711d2052c00b88e4924f16ac2d48927038e251c2de84f113ae258e68c86d11101251e2b884f1138d250e2d585a9124e170c0e386710ae2103420984111042209c299894302d2075c4a38919121205b446b49478ce2104c20684111042209c29886bf0a6604fc0e381470296251c44086d711ca1dcc47449478ae223ea4a1c6710ae223bc48c893f828e23ea493c19909e2245247ec69d0da223f2490c16901aa242a48ec413082216fc3ef48fd8826103c20885bd09c64fb42a548818826103c44048f38bc216ac96c934f033a1c748fc89830a7519c62bb89e08b130f642e38199082610443ed85890ce222843cb816902d636044ce8981002e1b4469b48ef8b7e1cca473c2af1f09236e25a84af0a65136e9df84db12dd232e24d8022838f071c4d64861838e1d444d647338826103c3994805a5c64d1c46d464b81ca09643fd41c78c96071a3bec74b0f09192e3258860881317040b88dfb08121532325c9010aee27843be857113d2192c4a2477d8ae220143be89c71007332c41f83bf13011df62e585ab100a15ec206840f0a8e274405f87fb19961a6c66e838107f6039c02391cb20f91d0e2a6818907d9071e466880513a215ec4dc8901038e25142b8857713d21d0c8af89650556172c03984f90b7a1df4401809707024d320e3c57b13720f2c27c81c688d7201c23548038826103c208846b100646dc41784e51816153241fc40d08264e443629224838f03640e34805907e20144fe48bd8da2152a440c627267520fe41f88618aee1d0a41fc74b0b56172438e8571094227a49d589010c9625145b783e5107b498c49d8e7523e111ae206840f00e611aa3a1c743123d20162bb83cd094215ec2068413082215c448089e913c21d0c2df8d65123e26342d58da711a204fc6e093150a651d0e480874313c11df6206840f021e11ac402877c8c971704325840922cd20c63a580d2903b0e9c1af867b1b011f861ac8d668f871e8c0e847a782de1aaa3d1c5ab0782457423b81b68e871034209853f828e14fc78c473785963d62399c62710621532387c53f1a491c263c786388de3209429946e592960fd449146c18b9616ac2f741c7881e10442e291c9038d1a4e2e086598336104c20887db0cb119c60cd8413082216243d181c48cdf0ea44ac46599062192a326c2a52565192e209840f02da153231ec07106c2065a317c0db01b22dda1b9c0db079213ec2db91ff07e20dcc9d08846850b45ac44e82848c4f104420987da8aff4e449cd88990afe545a311c3a91c56502230ac06510b10be61e292e90129093e12782f88c27172c1a081d089831304969460f833a19bc2d2460787ae13ec68145fd87920a948ff4593878206e22aec2bf273d12463a58414891f123c2488a9502962bc2248c14502922d32247cb3315a6051c620433182222a8a006c00d0661) (ReplayFast.packedGroup 6 0x3272463c3cf1a892316a01829491830a941e482451bd23452459c84910a61edca7a4855a35e0fc2191c2bf064503fe07f8cc0902f215440b87b88f0f0f749778717120503fe07f878704ca22cc58248bba6da3e2ca6082d29167174431686d128be308463e88b3116231543c682bf06aa1f4419148b38e9a0bfa458cc551b022d723c3ca851842181c66140ff950a1e1c07f8b0319362e8c07483cb18a620fe9f7841681ff2a145d2951901fd04161ac8e8a81ff1e1c64e40f9922238ca07bc0ff01f203dc08294268f0f3304542883f174a2c144588c210b762a143c3915f196214044304787950a245c3cf877f17d20a7c4ae8cb10f0e46a2458cb051842245c5ae879b0f1e4f5c6c08be918aa0ee4457c3df0e9a4ec2440c2cb1a5120fe5d2883f19851e1e04b87868be70d942f9486181ae0f5403882a319dd20fe2ad8c2084cb1d34132420da782083403392d69067206c9a785ab033a1c742e491f91a324a044c188f327721692410c5ab269a06dc01f808b87c2184c0458fae8e870eec9ae472f8d4613cc41946efa4de481a34cc3cd074a1ee414e91628c9b13cc2fdc6a30fa517dea5394ce8be70edc1658d2909c9139e3c6888f12a62532272c79b114234dca3e84138da205a400b44118ea23e1a147c7d10f760f1c15081ff051d055e0ab84e70332104c20884e525ed152e3c68847111e35e4a0d85dc8a5718fc21945218dde005a276c6cd0ee513962db84e6896b20248b844739c8614842e88881155d103e1e4864c881b0f742e788610bc90dd61a081cc83ab173c14381d486371a6420b40c5816a031400f430d86a2188a16bc6a32849071e2e785210b5e06740e7917119ba0a1c1c8928c82af0c3448f81c709ce27a416b815709da23620abc157115e16e42e793f111d20c6c47583dd0bca11ac75180d511ee20fc472833711e214042eb8847236e139218dc3d30b72104c207841125ee337c25a8dc70636157c6c6415782ae0dd446e837b87824daa1bac1570ff61cbc47841578b7204fc1ba88f70b5e05440ab84ed11b2173c40481cf104233721bac8b1104a21242eb857309ee23b216bc9e90b721034209840f082213b41bd92f70bb60dd4424916f0e4e14ac3e38dc11b8e11cc46891d11b5e4cbc16b8d6b05d224a2295c5db109a201c206840f0a560b5c45993630ae624c2295c13f0e8610342078dc11b8e150423988c126c626ca1bdc37b107e14ac4f485b9081a104c207841125ee176c3a1884d027e201c2a5897b077e17cc45d93630ae6269a2f9c40d081e332c6e08dc7036611cc99c454b8b720d8c25a437b8a960dec4d4454b8ada27a21bdc413082216e497b83750bb621248b7872710a61fbc1bd8cdf0bf617dc2f9854b0ede49c43634743881a104c3a148b1881a104c29942d78b9e103420785e507ba549404581d105ae010c2af907c9103159c2b5934690c311dc0e84821815a0a1a401c3c704e51b9696f91a8838f247c18689fd1042071c43089f509da200c4f486e9128a390c34e85b709e61b92401c4ed10062514440926302f623c44ca85b706b212d2440c8cd24c6192c0bc8337131a20fc4f04803938e24f4462864b1006276a430c4e713d21ba44408e430d3a13ec2ef8847236e2182440c4ed1289218620784110b6e138a41ac52702ea053c863482193d221944d644ed8b7613b2272c40f082216dc2724811878206ca405c97f1013039c072801e8ecf4fac42347438a66209490e430d861a2402372c40f0822138c349c8110bb119661dd94b885f314c41f085af039a45c40b98595078a0be4313453181ce4f9a276c4130822066c97b430d861a247a25ac4130822176c276884706ea1f7a186c54709ce16d432c830d02da05bc25a8693081a104c20883a925ee13b42988dc1031215046b5469382d224bc4c883e1039a1034209840f08224bdc6e08dc708e60fca2a5c3a306be13b6209841104e60dec97b44b5877605b40b484b5036e16bc2c48938896b05a40b685b5081a104437284ed0f8e1a4c49c89350b5e469c04b854b09691a4e0b4816d0dca13b41dd816f07ba4b5c0e886930b1604048d389990e67044c89446e58776055c01f893903720f7411d44ed82d205b40b785b509da4b5c4a244b58bb6272c25a44ed881e104406a86930202230427d84ed0bbd1a4e0b4801300ca018c34981630ebe2662349c40d081e150483e4671926e0c9225cc68b09711966273840f082616d42a687651096176a325c47925c5189e12c9278895f1d4c0dd447981ce192a235c3bb07ba0fda186c1c70d2611ac32c891b128219c418686e5118d0c360e38733139211e42c58591061a20fc4c2430d8a5610ec2068413077e3c4491984af104614cc09f830d03660e2c1c980ad1d4625e2257c5470c4d11e60e3840d082610446b9895f0d1611e44c283bf1b4e06e409f80970a6612bc25c4733838e1b944638ccb077e33b44c246e58a56151c0e3840d082614c4074891d130a208c0a485328ce319c42a3852b038e1034207907d1de211fc2be467188d614ac2a385310b7e1034209891d0e66208c338465988d6196429585470a6119c60c385328cb316fc209841125ed189e48e8531838e10342078dc70a6237022c4c3dd04764b622a5c1c709e62502132c2ff04c911ae34989fd08d62512298c4730af913b640884e488d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c37480290e5a09342a387130e161c5c0b09097213a41c47ec86490d5a0b9c36d88830f4a21dc0189287207a474483f47258b72542236fc7b71091195637492e31c864d1c84589f90ca91abe65f86a3183d1a561528c1e8cab425c2b38461108a3bd22c6c84910a61fbc477457f8f3645ac3f288ee8acf422c84b845908c241fc01e8ef48a231444293c52708b21ea2293d08d08ce3bca288d07d210211847784437886e2894508814514bd05e62798a7c829b092413c404b8ada012a03eca67149628bc02ac0e127b5012e0bc805500fa457c2ea85150b9a1cb42a386e9005215cc69390a10e161c4c38b909d212e41c435686490db6220c44387f50ffe089c82791bf0ace422c293804b029a41fa1a6c27904ee0114322417982d201542ea817922be14541a685730abe349c34a8510869b17548af851500fa1ba40148055078206cc06185730abe349c99c888d21423f6477a908b20fe1c2c38b845b213a553c838417980fa1ba402a871d078206742ea88c907ca05d448a81791c8615cc4fc87171a4e145c2bf8695069a0554322839f05ee24a46a78f00869b1a542af817b02ea1abc4908843069915fe48a88108a231d6c8458ef520fe177c22d884714e233f451940558ada015227ec5bb283d111e93f89190d4d015603e86e90e5a0f042ea85470ae601542af915f005213ec28890a121161c2c3898655213a425c35686db1106221c3fa87ff009641fc3ad93390365012e22c9547088e34347ec804b25063bd2194c329091b425c8388227209d01562b985d500aa46fc8af84fb0a22413c85087130e2e425c113907080ab15cc03e848d018e4ce42ea85730a2213ec3748725202641fc84580290e161c4c38b8655213a425c83886ad08b20152246c5cd0dd216342b3434d85722c748714311854a2b2a172d34506990b469318169274a064a03ec07d126e0b442b6857e85a324dc03e84fd05a215b42a383cd19ee21ac8f588471092214c327916f0fde4c0c1d4848d05ca502449a8285062219dc31286ad0dbe220c45a885685a315b427e893700fa0b42246c3a9079a16e467b82731272214c3f7892c85a30ea41e685b9078233dc435848d05ca09cc42986d105321a041a787ef125a24e497c817b1eb20d24031839305a223dc13c493994d234ac52d492d8ede0d4450444fd8b7224dc2b9807d22be29c453984fd0bba21248b7856d125924de03e8a8b126e01f467b88530fde24be1e683a9125d1cde1b38736926f175403e915f0ae615b40a68a7314e229d420f84fd0a221d4c89c4935946a4e44516493189de1772497c3ed06c62852496ca75272229722c6c58d0b2515fe50b8a8314ca0524541857f14c924a61c98dee869b0b2c1a649279ab2177a491c0f10da6453a0a6c3c119fe0532380c70b0e2e0c2237cc6f90e020c2217bc00105ed24867a48481149e44b248ac0b31229247e48e8ae306a22b6248ec35906be30ca48dc1490afd2466169936c8d9f17fc367491581860a1a04ac58f0129237e1d188de91ef02cc47b4527878216342938593036e030c0b147678b761d9c2ee47258e4a428203ed15f0baa145403e49138baa14043a98e7092170d7c139490980fe223402c81ce8c470d4436286228c574de49e2862a819316dc27980c8920f2194545472f87ae1cba480c69d045d23f61aa8d9c85271a8c14987b891f7004c003816291ef030c00f48f38292064a35bc6b7027614a2478c361032923be1d487b712b1007631c91af003901f63a9807c91db180c96348cd879a2332216c42d099d231606291a88c231844169475d8eba20ea3cfc78f14a519c61318269073d184630586110d4e390a0e0c67103821b443cf916b082a1efc3f2869d118919c61e5835902d607043cf879d22d61efc3ea87e50ce1027604e8b0491d7060c4958133111523a62e1942483b301cca0b409d813a03fc61081d9150a38cc3f2889d11cb1ee466141d9950a0a941e483a90af625246538c7d01b601cc27c83592661055e0ab81d8800b055c002483982ae20e241dc1571075215e0ab88568eaf055c3ab475d82ae1d723acc1570eb106160ab818491bb091c1a048d987960f245b945f98782208204ecb050bf2027464e4709a55205fa247d16b09cd02763848b5d013a03fa187d20518410276542848f013a03bc0788705174a036418783691f7223643cd878f1a4606240c68f8f1d9a17ac2bd888c91b325bc9028c22861f06044728f8e813b2a1424787510b5217248fc8d19293a15ec187865f1a3e3b04936867f0cfa027446e8d78813b03bc5428097013a02542698be9293a0f7c38e83b904f601ec0429307009201b46988986891f1d442d48a850b96355c0eb82ff11b201842bb85ef01da03c438281610a0e00247ef807f091e01cc77d48dd8f1a45ac5d285c525fa481c600424f849e263a384ca8516ba03fc61088e90e1223745d247099be61e6c3848cb091d32d7407f8a8518421d4446e8ba501ae330c68c830f0b9252740778f9111cb05ac63e48dd8ea20bfc2bb81611fc6236e0a28147189d23662e4949d1a32355c0eb80611cea279c9908707010d17f60a3926a8bf317f464e80ff10662a145d280ef01e21c142fc48d7a6721d6c44548d3877e20822fec0ff07ea327207fccc1150a13ec07f83a9150a30842db85fc919b0f2461140ff81fe) (ReplayFast.packedGroup 6 0x211c42991b70fde248c41a8aad11be38cc555809514090036154805300624bb404a93f1001a53c4098840729f6105c3b78bee880f2b1455d8623157904c69f880950b6e19349c9891f10a61fbc1d483ec801b00c41e080bd03664fc404a819f07ca498c971800d045e05d402280470e7a111c3d4860902361a44127405380a6151c3ac81310b6e4e4c42987ef080e2cb448283a9079a1c9420b83ed07c205ec36889e31649101e2db9393109245bc3c788470932151c0cc91591e3236042034131951e238456681990b6e12643e9872527261a7c350884710921f7c3c7916f0d6645648cf940902621a1c29687c4880f05048cf94090fbe1a1c2034935877a0e4a3acc3c90b6e0ea415091fe80a7014c3ac89350b6e4e4c423884910a646dc3c787ef124624146be89398ede2eba49acaa9087a2a3a3acc3a90eb21de61e485b7272647fc4238853053a46dc3f7892307da0d645e6475987920ea42db91ff01c70a7455b4053806203d40de85b709324e4c423884910a646dc3c787ef124608bc34e84e3110e014c49a8acb120a4564a4881430282026c071877912e61d6249ac3c9126a105c49b83a712320fb41ac8c30926f1dbc4a8493595c2237c54c8ad712330ef41e483a707da47fc1a78299072524163b78b2691930a846fb483b879216dc3269393109a214c3bf87ef1076105c41a8a4717920a9439b8918906b0f2441a483b942e24dc55c4835853a1af228bc3a729250aa615485171076302228bc2a9127216dc41a8517279a28fa41ac93505522bbc2b68904855324d457788c9106a0aa249cc93515de00c49768095106a24146498c8d1a5630d2482d3f1012a16dc9c98905108e22743dc8c0c926f028414f90c89077113464947c58f8a20ea49ac56d0b6e19242ec49238b9e501497c869d124524b60a38c3692530e946af4905920a31aa2d7c5af0b9e071c05b8cdc906b02549f885cf045e0f9497192630d3a3a8c06a80e502ea0f14313869318c230d447e8c8c8d2716dc3498886812b173c41a8095016e02b44048287039d161e3628355057e05242c340958b9e20d4167880b050e202404a492381aa221a482cc9911fa30fa167c3bf02aa06ca154c2a900ea0b3a154c4fb055123d6606829f17a50aa603a892d055224a449188f5053e303228bc5170c0e2412154c92d055203bc06a822f0d3a0fc442391b7110e3242496c075110624a603a85d5056e3ab2491d101181d246655c9155179d24165d888ef181123d63038bb091df16dc9e64095a2e20e3404a8cdc8a2f303c5ea93c319250aa62b982a8859f175428a82b702f2145a154c5d50a2a01d415b85d3055241847ce8e97059e220e6ca82ab17710aa62ea82a88f3f0ea413945178d2e3a5c67d910e88e705ec37a8472872745bc28b407d9106168203ac39300ea01f2367c6cf0e35145e9b7879e872715cc03a80310baa0214693851711de17949f8871727820e4a477ca571a4e177c1158a36916b28740a28a48910f16dc9b448839fce48623d2c63129350536936814c8b9b1734a024655a46223da0a6c14d0d4d03ee32a87a480eb15cc07d803110ca1754042851709f6248c03a8f4c90ef2b8457f91a515ad075600c800b29820752435cec910d6089ca1f486ba07e0864828485781b623d228ccaff15ae52cc54c40fb80621c4c38b85730772175428c9129010a4f749e080fa908b062c76845198ada1c4c38b8573010a21142ea85192a0a5222422c5d50a2e241404292509023253439487ff875e2cda36dc6db16ed1fd62ff92f0872741c477a8225209d032e1c98247019504d60d0813481f7145c07d47a99f5a09da32ac5df108e45ac32a85bb240e2fbc48d8bfe8cab19545b847a5958a2aec6958acc8db7181c5d54695a7ba4cfc928465596d6246c54d437380020ee4131934285df0afc0a282ee80971e249ab4033806642a2018c03114ee012c2b985d506e51926424878f0c372d2c64b8d2515dd140e2ed91af1a490ca66318c61083e317a025c04b006229da025c56d0ae600c402585031915012e2ea8753009600c407785171f3a0b3e06c80db16d9012e018804b0baa4b8c9318ff109f6145c90786551fb22d0c644814715c901f62b9807c81ef5204907403181ee15cc018807d8baa349ca5a40318ae600c416780f7077a175438b87530b9a0ca40778d270a2e37348388f9d14060d6403e82cb280a0f8c33286cb26da186a194c5d50ea61c4c38b857301ee2dbc97192631a4e145c19444378baa14540bc90a081ef15b407b437389f652d207bc373086e03dc1d3891105ce2dda1b9c43707e2214c3f783a700621cdc1b994f1055a0fba1b9c3f110a61fbc424878f074e1ba4721869d0c923c6418883ef06e60f1c55e46498d2a0fbc1b983c717fd10de02583f110a61fbc21b462185324f7a21bce3316550b9e15289a2806315cc025803105ce29c452e8a2309ee16dc2ee88490f1e360450642e78062349c025803105ce16ec2ee88490f1e509c21b80e114390b9e025803105ce16dc2ee88490f1e10de8ac856d086d0b9e50f8a190b6e177442987ef11be53da018c56d09f600c2019c459212900c62ea804b049a151c28b90a10ea61cb4374802905ce1284389870b02c2425c84e8fd90c42192435686db11061fd43d28033006241fc2ac903c85cf175402585172142)) (q (ReplayFast.packedGroup 6 0x7622688b10b72176c423889d101e032c086801d279a2c82086c5db10921e3c2b993cd12ce109c50d40cb9162032c2808471144d032e45885b90bae211c44e880f019629b400e8950819722242dc85d70e620074086836910961e241dc83dd033e0b2c365936d054e1a4429e816902ee05cc065823f027e01c40c8423f85960da436583b9061213b4182839704c6383a065c39b1c1e032c7258644821b2cac2dc85d7109245bc423889d07ae1ce459b87ff0e4e175c4258789109a1ebc03882a30c7a0d8408682e9051a08fa444c3b90b72175c4248a2711120da44408a629163003404e4731801a02744c78b19003a28da226c44d132a328400688b1133a266c398499d81f61cc63988bec916300344584021972200846324995932a16e44d0499b87ba02f46b995250b163a8c8ea81d0932b1134006899501d60f4c4728995133603aa4cac0fb0b72176c424916f132a48045dc48e58dae337a471d20117d103ee1dd80fa889b1134472899d194216d42ed88490f1e0f745b18d811afa31745f683b7055e238a4cec8e5133a16d44d0c995181926762da85db108e2274407899d132a30124cec5b5133a2654595499d8b6a176c424878f1afa16d436e8995177123960068cc3001a23924cdc4f30e0a2f0a472c5b92726211c44e88e518411136006844d1163330c5d5898b1851152e63e920722d6152c5ae443d96ba10f45f4444d801a113464e898f1729113645884f3089a263c5bb48b1801a22c45d294ff18f922c600694e30bb6211c44e88b1055e1a5c078870521564efc5b348b1801a538c2ed88490f1e3e144584999839e1dd4092499187c245c40e6858b1321265627987ea83931b5c0e449918a620be40b983c5109e049401c81b4931f0f6442f498d98fe53fc5d3447188e21cd24c5c3d510bd1af63f284e70d7925ee1af897a930b0f1c1e58b86820b0f2c0824981a9fe3182211c3a70b760f2c2ed827308463c224becd81186925ee1ac8c2c92ef01c41ad819492eb30b46c08b3a91e70d544794973a39a3e0a4b3ca1b1b0228ea4b2c68b16d1258e9e68bec92bf17ec4aed3cd17a5252e09f938a928f36045c049458d3a20ea2a5c3b50a95250e3988b2092830f3c0ff8be0927f32fc0648c5c92730354397492382d630c201ac38d0069241e00b8160806b0eec05e80351cfa5492193c35b064d1b761dc80fb855e44a2006c6dd01f600344328cb48dbb03ec154cc1902631a8c36e40fb89e6248c07d80a1026103ee48380fb00ea003443282a89247241c07d80751771241e07d800d089a241c9e1886500ea2fb248fc0db27bd241e226890691c348ec0d94573a79a28f22b3c8470d3a159a07dc57301f523462db91af272522be3518baa8dfb48045b44567a36e20ea288d2011775143e5fc8d811655104e0de88e1159503ee07d800d0a2217545bb886507ba173c2f281d102ea1bf428780f10e26157c404909b0ace1b4a07dc00d0a22219461481bd001a14444328923082615b407d88d10b761774423889d277e45ac0de85d50a1e22bc369907f083e247a491c5bb0bba211c44e8d370da245aca3e8169001a14442ea83db06d22f4400b838308263e1c89482af18f61c4c2879071207a08cc84b4413837a104a288c00d10ca17542ef8849124624e42268511012a2eaa288c36b076e219449f8bab0b9e17940e886fd0a1e03c41ff87130ada045c2af909b290e1444369493f876e0e2c1ee8d29163124e64918939001a21942ea844d17560f742e785e503a205d437e850f0e261c5c2af880920e2159c921493d868e0e0c2014939801a4fc44328923089a2eaa491c22b0bbd1ffe1da87fe8dfb143c85044139596177c423889d22d62cac5bb88e10dfa51f469b841317f1247e5b8941d17fd24166828a29014e291a47ac29f17d923be59586a316c522be45788471a9123865bb94ff180922be44e916b159648143dc8aa6912b140450a44238312108a147c357051d221e1af8d9e910723d407a8882907713cc443465587821952180c4fb1a4d0bbe1d682ee82f313ec0bc42f786020bda309c3e10c251d661e987588fbf01d404e47d3876e22ba198c05906610a261a882888f8b0e9c6bf4779879622523acc16f1ae91c961e483c717f91ace1e483cd07962de22e9c3c9079a2962006c00d0ae6174a350c4fb141d1a7e1e483cd18351a1e1d382728a2f0d6428b464d88ea2282311c14524d511c61da8471109117ee2798c9088e70d7c1d19424888f35e44a680a501361a0c343875c801b111c00685bb08e6177442987ef159616061b1866e857b0af41a3400d801a2ddc239c759088f303400685b70bba211c8b592051729101e5888d8116f50aa651c8a510c462962098d3cd24021a2c2c0916480a735f46c08bbe801b0aa4006813100a6306c56183cd0b72177442987ef082e1dbc5fa873717f9014e02985fb15f504c600682a902622b0c2db85dd10a61fbc3b78bfd08e6305448d873717e904c600682a915f2014e2db85dd0063214c3f788c8801b0aa4029800d006204c422384068c4716e49e644478b6e4e4c42987ef07524f343b78bbb175e0f34392841707da0f840bd86d113c62eb2098c3c9026220ea018c00d055200c420385b72726211c42991b70fde248c9e68938880f23bc5544031801a0aa4029803107521de2018c5b72726) (q (ReplayFast.packedGroup 6 0x212c3c48c6902de498c73a8971034e210c1ad8195032601bc09f82e505e6098c1c242f38ba20f940cf871d1d46261a172c3e5033e0bcc38b820319b5069e4218c9d0b6a176c4258789034e31a41ad819500de091c4fc8f0e848f1c5c4df41a782de31a2010c00d080e0082064c7d3003900c601d801d001a032401883c1034e16d42ed884b0f12091c5338a5d02de53fc4798a3114ea0f942e883f6848f056c63494ff1729069e0188a850042056e05e83c124c64bb44b888e0804313cc0104031806216d42ed88490f1e069a064c03b003a00340ad80c9048e09942da85db108e45ac1ef81811456262c3a68a2f286205bc189424787be0abc3a1415b801a007401d80c902b616d42ed88490f1e211c3e883b9048e17445318d810c5a287451086d105a305bc463424787be111c1a7945282b7003400e80c902b615d4105c5b50bb621243c7840082b7262c20940c987be2a141578743019215d45d240c98b76152a01dc03b0192056c53b801d07c61c741de82cb033a0e7c12382d106ce1fcc332830525ba082c1a142d1817a0f8c38e83bd059606741cf824726da07bc18c8367264a476c96e820b0cc60d0c95e874882b7032401d82cb077a00740068c9d0b6a176c424815b144629344c58a3102f2087a0adc01d0b6a176c424878f077a1c742038e0f02f2091c30d82cb02b60d9c182421fa2de1e3c76f41ed93162e520adc15b02a60d044048aae82f31c741de8e0f048e0f8c165819f26da07bc0f683190682390c1728aae819300ec16583bd003a0f8c38e83650192087c0ce81db28760e7c123817902cf059c51b421f80760324473801d077a0d942da85db10920b2c0b3945f1a5228620b3c98b14ad032601d800d11ce2a12018c8d1006100ee00e800d007603240b3821f0dd60b44721869d003a17ec97180d50d250b462038166843f0d3c00e83e303b609941b08a2d131629220edc2af1205059e10f83611871032606485b50bb621243c78167034d05e61a0926282cf00740b3874d086d032600e800d03b500ee00e800d007605e40648a770b6a176c4258789078202f41688407972a262c60640c9950a30e497680c8845716ec11593928193032464a432d81c22eca0bcc01d0baa059c3a683690a2a05e4892421f82ce2a1201dc01d001a101c01d85b50bb621243c7840728be069e61e8d811695032e0cc851b034e051c065403b950a32742e8819f07c60ee415792e324c614c41ff80e502e60cb419a83390682087c9b68e430d4e17fc37687a900761682203c1db080e059c223c5b50bb6212c3c488490f1e111c50c8d811459111e4c588b52945101e2da85db10961e24424878f080e262ca518bf1028a2ca2200c9471631076e5428d4910921e3c018816787720abc02bc74d080100c65a48d811871007600e80310a02177c025c8530fde1132018c03103b6007400680570096330c2da85db10a61fbca788447179e20d4603404b82ce53c4025809d14de111e2da844586b21e7a025c3c1017a012c2da885f0bb6212c3c48bab1cca06cc09f814f101605a41b18192809702f41e08c7f131a0d6473281b30ede04fc0a787e90096202a0b3d4f1123a059c2da879e82cf2a1462b92ed110e32e202bc03103b600740068057198616d42ed884910a645bc3f788c90a21015e66185b50bb6211c429916b0fde459c02b8a8b02ce02f41e08e650b2606cc2988591029e081e3228e0e82cf23245bc4057998616d42ed88530fde015c53285d3082d015e976893e8063076c5b181db003a00340188cc30b6a176c424878f03b635f45f640058b6a176c424916f2812214c3f7882b108e0f2490183ed031a062400240318062330c2da8057165a0e9ca78816680af16d402b83a716c5015e2ed88530fde0f241f68359190900c602b82070b6a00c459685b50bb6212416583bd06ce34a2018c0310bb5081e5af8c2305960ef41b38d290fce232202bc0570b6a176c424878f040d0b2622184410a3a111a103cc5d1b022d8a02bcc5716be23446c040058d8e21d43ab82c9000a0dfc222820704fe015a226c3630a3d109e9008bb4872f23245bb437391923082146c8dd0a7907769ca87ec83b700741e685b90752059e1b18272821b076c0ee8cd3121d0076226801d122629da028c3e106ce0b2c36583bd033e4db4153932502e605dc0b491db00e2064409f938b060a1b341cb81ed00a2383a00ec44d001a007404e810d151616d42808962821b00341b9809d1516043414685b50bb6212c3c4810f87363212086c5b50bb6212c3c4810f00e20e6c213810d06c230ca087c5010b6a176c426877f077601c423891290532043c493809701aa059c8d3447180e216d42ed884b0f122eac0b6819506c23172213c07107362e34619816d11e10e6e0b7897686e70034545850106e624141cd8b5f164616d49e6439b99861cd4424878f1af10dce54585010fbe16d42ec88490f1e18e45b1410f80e2043c1518c2881971214299401d889a032c00e423f8dae4e3a0cbc7b914ad032e065823f0a0216e49e68131177104360868196847f032c006809d0b72176c423889d101e03ac1b4823f051b0eec8948f8706d2067416583730cd508fe09885010baa1454838836117f104360ca813f02d21622065c13114ad007622680cb0b72176c424916f003a140423a92011435) (ReplayFast.packedGroup 6 0x17248fc871d033a16ac9a788332502260c2aa43158ada2c1217ccb0715f20be44a482f915de0c5c18a9373064e2a942e483e51d4607440cf8d7b0e96060c0698cdb0aee04e432f94410a310c9e5708acb1d3e0ea41ab9492862b2adc34b868b06290c5e18b8af885e71d2c0698d7b0b560bca18bca151c262adc2e48327154a0f94565840f062e2a62193cacb0622485a18bc7c31f5d0c4e374849085f32c2c17c8af915de2c1c1898a15102e2b2a189c3cd26e62adc3458d39053a2b2a17ccb0b06262be45838aef079a2a6417c8aa507c23ebc56580d509321ee4351864d1f310c4e57c8b0b15de2c1c5708acb06262c1436b82a122c10c4e54c8acb15de06642e184990f7222843c7916f0ad21f6c8ac94090a5a2bfa186caa516160be62ad8aca85e717441f2871d10790b261ac82a127f20c9a139c7d7128108161df871d07ca174401892631d464b8c73a8971135e25e41a18e9b01a61be47214179859206140bc873510a61fbc002876f192105e6002817918e906160ad87d30551056e006815b013a16d40bc8005040a09cc6168c3507520612139c09d18ea05bc1aa827311be1fb4146c82b0e6909ce04e82f314e61cd44258789299a15e4643420586260aa41328272830b25ec401415b82f20aa40068273051a056c931816902f20aa43968005001a09940c285b5192225ec392879e830b270c6388c49191e2f7460b8355079e366c18688ff053a1a2434286c3040a0614355428d855209cc0bc8005001a0be439a884910a61e3c3f78317051a1dbc4ba43178ba218b43a6884324c6338c4b881f313f21c1c43542f9801a00140bc8273055231c45a98c491b0205143c787e70ede323c3a692e324c63f8c4b881e084e705e400681810552001418b838507a60be41b9898512f609ca1e9c16f02da2e1a1c2cc2d29fe2df2139c5b5074609ca1b9c981171d0c5e6388b9d18920ebc0b583550b761de464782f98e9a406a179cc8f186a33b46464179801a0c5c154817905f20dcc1cb809d0b6a00141798319264e0ea41c291fc85e70c5c1794397a4c614c49718173078a0b3c4044373862e0be40bc8005001a0dcc39a88530fde32446268417070b0f2460c4373813a3124052891b19590c5e154945f05f1064e3a691e10cfe064a17cc00d000a0aa40bc8cb10cb20dca0bcc00516aa003400282a9062e32c439a838505f221240bc8c9110a61fbc5ef88351831087e22084430eb905e61658179077a087a17cc00d000a32c439a88490f1e0be21c2c00d000a0c5c65883738e6a211c8b58b9f22ce324218cc6eb1c86199433182cb033e0f8ca204317801a0014658831306ca0b2c1db8735109234a45aa4313801a0014658873510921e3c5aa82f99b023132154c005055232d217bc3d311c90bce0028c9081370f6404d42a9800a0aa2172c6bf00410b2600282a7801a32c211fc80f02de08fa146c97d168909661b3888084170d6443641dd876e3e1a0d3c3df0dd63e1c1b4942c828305bc0b68b82821b0a6ca3040cb82de1b5c8c040a58a620be407283170c4e09641c180b7078a0d04416409b8dae160a029c6c529a500861de819f07c20d9c165938b29020c1c9b686cb05ee0a9c146401d82de006e1aa8618800b006c006801d0042001404d8053014a1cd442391b7034a032c49b40a59a9221248b788e28137003400e8021000a014c05285b50bb6211c8db810d0b6a176c04d8852821b00c4065d2e30dd603544a28e42814b027401892e30dd603542db93930ace390a029c021001a006c02985b5034e176a029cc210b6e4e4c423916b00a5026e3f788c9089a295a029d205174900c61e080bd0061006e2db81dc800b00144a1800500420074006843d00a61cd4424878f22b205041d488530fde387c6be8847236e16d42798bcd0dd6390c34e878f292235f48b78199233e12a44b0801b0fb5014e21e873510921e3c6be842316d10016010801d001a0014029401b8592138a002c5b50bb621248b794090d7e214c3f7876f0416001400d8937180a11d448c401b833e006c1b3817924d100162da85db109245bc8cf8683281218941d488530fde1dbc412878f1056211c28783c9082e043459b84990332032c8ac9491014a026c97b81410009082e2da85db10a61fbc0d3c84722d6459c1cb40c98792105a002c51d0009014e2db939310a61fbc1b94021801a008407a85010192014c04e85b512b9014e00e8053004203243a6826501ea033c28085d50a2a25ca0c9cd1f0d4e198c10840c9803a008407a80530fbe14042da85d9108e46dc5b7869d01ea1f7c2da92e109d1014e01080f500a622c45ca85010b6a1764423916b2941014e07a801d0a0217543a68e708043014c010800d193a16d42ed884922de48045e940538192069c0108053032616d44af41a7801a00840298c9d0327007413281930b6a176c424916f0dfa262c27993cd1771064e00685b72726211c424916b22de109c90286fc80a70084006819300a600742e883e5001a498c75186970e9a517c31686b9216225c40f981330df6493c4674053993a16d42ed88490f1e014c5a541938042064a0cac98b1631064e006843d0b6a082c4c585db10921e3c8b78b2b1b02233c4a6403b91b62cd40a48b568063498c971897103c206ca010c03b006203241de801d001a008464e85b50bb6)))) (q (q (ReplayFast.packedGroup 6 0xf24150876a8483038c8fe42398a12039c40480b10859089e0bc8b0a842b16dc281415382a61c02101c50115f107ee7f1852f211107de2a4909481f3181c62e404b81f20ea42ea804b15ae2854565873706220f2407f85b523f9012e07c81f714ae012c5fc41f7875217541e481f714c61cdc07f85b50e6a21248fe916f1b2a0b94a0441f7879217541528e330fca1fb444e87bb10561cd43dc80ff0fbe1cdc97c85cf178e317406a84410d3a0cca025c5d50e6e03fc025873481f307dc50a80f9159507de0fb8a6d12a23014719915b0fda2f3441587350fbd07de2ea876f04061fb407f882b03f608bc34e81f707e2295a0fbc76f0fca1eec10187df03ee250452241fb86b208540fd8a56842b17541f3875304061f7c99382b70ede1f9444e87b91e4a2a2a101c5b5078e11120fdc3a91b4907de488876e83eb2b7c58486d7160507ce1e58cd0835b067c38e83e501a6336c97181f324c5037e1d580a701be480444788990fb21e5416e41a7857e0f3ca6784d4821b0f549af40df8d16029c130920081bb316410a81ad2956069c3e382af053227c45f594d5184a2d8466283ab048a06641eb85c30f7207dc45088a3114a2c1c06e80df0f66089ca6787ad0f7e0d8408686850d120b0c16081f501461d720d6cc59042a069c15781ad03be0fe419792e30e9a034c9a2829703f608e20d6c215034e1f1c5b08199055e2ea40d6811b022e044c61283d505321d3406a8c2529aa2fac1ef825d0d0207ec9c191f70e8a4d1410141ad842a2ea40d387c716c206641578299035a1424090874d067906b661283d501c208540d387c716c230941578beb048a535414c8241012e49340d68fb107fa3ea2120c215055e5354432824086bb3df47f9433d89de2fac5d48c2519520eac12283d501c2171419e869d0eda0ccc64087c124121f8c2758cc0867b32a4a6a8483277a47dc2b18cc10b16165421f84751f550a5e93685ff2341097612283ab044e1ec43de82bf06660a5c6404215842a327a125c2bf03fe37ec0b89412848313a40934227875e097210acc5906ba069c10a8299140e0e8c61283c911221e043f28cbb113a192c3dc8cc4842b49cc1d1829907de1f9c8b79391197615b42aa8b06840311e42d741f584020a44323824083c7133c8ee842f1195069e0f181a7055e2faa0d3cc590566069c14c80a10a5a327c1d184710fce45bc9c88cbb1d8a4bb45b041e398b20a640f48cb303c6091461241a78876069c0ef9263042a0abc34b945b25c607d49a892bf218507d6113824b25ba17fc0fa4215834e27e40d382b30876498c2b98177067a085442e8e42867b069c93181df08760284159857302ee05ec29683f907ca067c38e8f01260e19c419e8e4308a61fc424b8ca88ae7077c93183e5033e1c744218f010ce204e419e86108877091c0d343f982364b8a197d26307ca067c38e83fd07f24b8c66d80d303e73a6c61741df822e4b8a0d3c43b055e069c97f8117024653540f941a788760abc197935103be1a5ca2d90c30cba083c96e874d034d0cbe21d874d065d089e2b98583044e08f478a4583a1ee08947a7424b8496160c11882331e9d160e7978235224d0cbe0ef843b055e516c34b94d5049607d42ff86010d4e120c37586948497434486c823d1e15077e38c81de83e7219481d41df88760abc1fe94d507f2516c34b81df25fe045c091903b241218ac432818115da40ec80e821d2061077e6eb83df0e3a077c2c181e503ea07cc2ff860100121a9c125832f0905160e38e929103e2120c33f887a83bf375c38e943103be4f440fa81f30c061804004800b133d0a260b582888ae7449c797822921d910ee050852d053210ea2b3c009000e21f22a5c00912d910ee21d854a8aab2ea43348cc08a972fdc61d921716fd10ee64f83a3184a10ec5d4452d86c20d8c61d451f826648aa28ed3c11cce049a28cc0cb106e1cea288c7131e01143e08992e289e7327c1508c2489db25c49244109a5a60422065c5bf019511361d58245089907ee0fd8bb689d34bfc66a44e386b65472254d24d25fe0492251c1ff20a9121661381ff19050dd61f0837488eb07ec9d684d288e30fac44883cd184d10ee74f843a889b1a8c259437187520d449c042d985b20dc4223c3cd0e7d0c968d5832488870d743c0444187c652fa21ec3e323b64c94a198748887725641f683c916e910de06d80d91535109e1d783b51521104ea0d84a30fb9103e122829d27d1097e345920104be225a203c5cb24c60f944a48d7b2a5110062de93ca85e7252417940e381c62bba1fbc5bd093213c44db438590ca02721b9cabd0dae2b1a1abc2ad1a8d0c9e1ab835d159d0a161e6878d0f1e0a149dd42f9877e369c0a783c5037109ee9ff939682974be40bd94a4821310ec13d40cf95262ba40a58ad081432c1c57c82f902121a5c55b868b06e628540508327154a033c2d583bb1d8e218a1b9cab70d160bb484c857b09e22bd2067c0cf1eda0dcc050809f15190dce50080a71409042657c8373021205761fa83170619042650a8a99076a18e404f878d22d60e1455283dd1aae075c5658109102e2c2a084c0d5077234643a78993042a100c7b9829902ba550c084821b208d0e169028aca86e71d4415793730772021c202834f07b62a6440a857715ae21dc3628afe864f0fd49cc43179a32) (ReplayFast.packedGroup 6 0x14454c40fb83261f1c07d8aa516162adc57c942909c9064e0c98aa482b71f4c1b58aa502b60f6c1658205108e1cd20adcaa50b6a056c8b5884718f21772102d16b17a2388c50b41ed886e280a0c9c3d502e23c220adcdfb122e282a058c13b002e262c02a8005002e02c40c9804b876e1c7402540b180aa001409d87d317160bdc5d540558276005c00280b102b62bbc02a8aa482b707b4102898b07921cd442987ef24062c6414c815a840b457c0bc40b18276005c00280b11316038c058832b15dd02c6058873510a61fbc9018b9482e305c4570413b800a005c09d832d174904ee09d832d002d080e14d8866835750f43dc413b8276005c00281aa835b16e427b87ea835721940c9c1311755056e1de83a91092214c461839282a304a49b2812c8277001400b825d065a2e52087ccfb28d903fe060827681632e5414e8b6880eb13ec51b405184b21392025c7f3293a19940c9859900b9005e00b8bf880431e64a5040178042001456587d316ee53fc2dd85db108e45ac61483d919be51f43688169002e3012010cacb000a2ddc2dd85db10a61fbc2c08c0c800b0084025805117f201d400287d305b901d66068acb002a1f4c1ee83b706d60ffc1578b2b185216e4281810f183d01460258bf901fe012c0a882dd1596295c05883b702b601d43ef813b108e2124425889d0f12014412c81aa80a32cb417b8051164d056e59583f110921e3c9eb8bb881630edc1b280b1058202720a8c7d301fd04ee39a8c2081ff012c0108c0c800b2afc0028c0881630b9419b404b8096056c0a880ff0ba202c43e3926302d20f94751804b033e1d34a4e86b923ee394467181ad02760e849fb85ad166e2b5c61884e318a105460258c5d0d4603fc02580b101e2054436e820d094630c20a8c1510f8e0cba0a8cc5d02a203542f28c550f720a3445341518f721a8c452889d0f7e2f1c1eb833309ce2cda07cc0a508f205440e69437024d02c6058804b01f203fc09ec3b90ba25274370874d0c5a17441f2871d033e394412488ba81ff012c0108c3c816303e42e8804b0042080c0588a091476297450f88b7048a0ec4432949d0c5a06645428a5b0da216d439a83cf02de211c4248755105e1e3c8b782c7058a1544a75894d0132028c3428689043d02c6025802101f2080c2e885d501fe151c2da813d293a1d3431680d30da21a74058413d977e4f9459840ff81fe219461e40b181622aac9f08a908163175407f85b50e6a211c05893e5177a05bc09e40b1963602c4597420384ca30f20fed23b11f62e2207cc04b01f2298a0edcff126550726a2792d682a70f74481407d887e1da447c869d0b0a22f4721404b8096008403e87d315de076c1de926325c603941f285d11d46067c0e48205063225c40c189af26da39440a987d303f9076e3e98aef0fa607241028c9d1696076c39a88490f1e45bc2bc880517a6322c4a684f7087e254c84583f920bd07263e980950ada07245a541fd96963274a8a8c9683b7192439a41c9842a325a03ec07d0fa6012a058c3cf016104f627d80db0a9d02c614f80db066622b43e0407d809617441f282b904c2210c97192631d4653047f89295030601d403e813d261219ca025c021009607240ed8a9903b62d8c154820303b616dc1eb83dd076e0dac1ff86a30f72228445288a722de1efc41582af16420a6412283b306660a4439480d50d0207fca2392d70bae25442c5859502ee05cc27780b109a1076e10181db0f8e089a0edc7c705521f1c1ee836b03b61ee4450916f03f9080e57782a9002a2d2a0e4c04b00420724101860714ed080e65081c9876e10345858a9906ca28542dc809d0392080c3f541c99ab60cdc8af82e518f2364c55881c9155910361db8179081a10b46ad80f7066e027417287b90c0e228c3b289510197032c540442d881a181c513440d82f20dac1ee8b63120646a414c809715160ff627d891e86cb03dc00642e587ba0d9431493e681ef16c496c840d0371012e010804b05ca2bbc07b8b0a83fb2adc9008af881ef1ee445287bf114245bc35183d7076e0f741b583ff055e06941da87270d7e0ff41db8ab712822f8457081fd05961dcc07b875e87fb1ee4453882b0b6e175c27b83ed8af22bd2172c2e50262328219ec56d19390b9609881790b6e0b942818cbe85cb0edc1ee836b07fe0abc087c6cd0b6e176c424916f0f1e0ed46bc8d230e52025c09f8681188d012e010804b02622a2a025c3f110961e24424916f0f1e181c38f8bed0fbe2c2c6508a8b076a348c393813f0d7e1dcc087402180422fe4010804b02b7056c56b404b809600841e483a9166e457c2db91fd053a2f1a025c02100960fb456b833d079216dc62a87350ed61a1c424884d053a1e3c8b78807178e4564a04919f018204fc0c686bf0d0215e42cd82e518890fb60108ad7004215b410a8c50867b3154a8a8c50865f0aa456b42e5883a3502010c25d00420b0a16ec2a915950b0e0bc8aca85831cd4423889d035730a44078c048043012c12e8021002a2caa010c25d004217440d582618dd60d9c21e41ab89ba214c3f782611595008601084dd10921e3c5658f19183d00861d386cd05820d9c01084dd10921e3c8b781ab22b2025c09f830b233e1a045f942c189ba53c41d388530fde0fb456583591809098628b8c04840b0e5c102425d8b6e)) (q (ReplayFast.packedGroup 6 0x6141f285d10baa29dc60683af07e2211c42491b7105e45bc02b872919161a0421492df05bd092e00e8260804306542b6801d013a29dc5ca802115dd065600e8c9712362bba0c2c01d074202720b1c13702c5059e54082ab17c904f650a82ab156d01f627b8b5d0ad62d3a03ac0d50c41015e06d807c803b00740288057000a005c4328c5513162e0202bc01d030a015c3e38075027a21945ae413d803a061402b87c700a205143a68865027a50ac93184ed1fc504f6432801d1b021e348b58075061e2e9203ac01d030a015c3e383df0e3a151c3bd8ced00ea17443a6942b0c5a034c6718e510da21a7433e893b0b5a2cac59e8273163d01d600e877b030a015c3e381951655015e1c2801d00ae00141ef81850ba21b943bd8735108e1f443a6942b0c5a1b4459582d112a1015e00e805100ae005c432809d069a537c5c04057803a219404e8ced02ce1d340108ba10baa03bc31780751e7e3ef200ec24b003a15d4125801d000a0b5409e401d959600741a9805714290076565801d00af537c552401d80a2092c1dc8ad7142a0abc4328057003a2c12125c24b04ca2b2c125800500a2109c55b8a9904f2285406f8865160909e60cc824527ae1e34765874d28562b82125c74d10ca16dc0288aa515962adc122827907662c149d3824b15ad09e60288ad715322a945658ab704f21a74902848f10cd09e65658865090647843688a99075a2a942db8b0504f2092c3cd837d048a1edc6338aac84970f54162824a86a71f1c006434d931628b2196d47d12462b5a192c53516090c8e0a48b5885c353745e042df8af244d216ec05b02fd0b160cd832c84e709cc16242db88963b0430586ce858b0d4c19141b5a49a3df40da41c387ba4d220dfc3b502da066428d81471e0649ac3c6916b105e10040df81c284072e041018bc684972e2c57082db12a1007616e8051058a092c00e8aa485bb01442da8b8b058a2b8416dc3d502da188a162cb2b166e25441258b1885870e0ca7442818a360fdc20f86f11025092e1a9824a84f337ec9028abc84970f541254241819e08ac49641cda3964d2c03281cc845705140a48b46821b533c3cd810c844f4b348e5812580ca049210fc58b0371069606f80050ef616d42a3800d1656069438e85d107ca33b45ac85ad035a087c5a541ad86be0f243cf41a581be00143bd8b2b16c633b40d6857916b1037e002800d01be069432587fb027e0c920d2c1a501be0f942e8871d0a8e00345778a9902fa2bfc2d6821fa8be24ec24d874d1ca106962da8a9915960f2416e40df843e00343fd813f124a332c1c0915f0f8e16d42a380df039a05a40d28aff014a089a10fc21f153203c40cc83af05aa00345778b0b15961a8c1eb87b9114245bc40887270d0208ac55b844d299e2b8416f82e105b60da41ae90d284570ee415786dd018209e457082430965087e54c85b516160f3416e40f999960e043fd80bf01f108560cc88a1113a17da06fc0d508f22ac45748ac5081e2c02053c0e1281d0036006817915f208ac161400d86f6003405382650429029e0bc8471001a0d3410a80a7058500360bc8aa502f22bbc0bc847106e600341d180df0ba2498c1f28ea30b6e10b456583c923fe0a6416280e281bf05e423880df043e05e41d185b515960f2412040df82f211c41b992ed0502037a1bdc17915490dce0bc847102f22bbc0bc85b7085a2a640bc844515950d361578179042a143c1fc8af902f210b434b8ab72a063dfa192c92515fd0a060288299001a05e41bd80bd1ae604fc192834d0b160a0406a897f22e248ec1b8c3e112e10d365758afd119a110a192caf715ce1a7c22142c586f600c409982a7078a0dec1e0814d0fea0d32153c5d10881037e0bc8471001a05e4582817915f20a9c06f8b0b132224e456542a7801a05e41bd80bd1ae604fc2c5828101aa26444cc4281924a2c043978ac4844f2c145778b0b058a2542053d26302d24b8c07280d50ba200340bc8af928be1d34316884312e2338c04380d30da203441a7869d014d0856161822702f216dc21687ea81bf0a9c1308179161605e406f8179042a2b0a130c17915dd037e071826115c1029e1b88199064a091405380df1ef20a047bd4325955a20ec15f83cf06490dc6546883b238e480210ac00d02f22afc5548373042a4802153c00d02f22b1c5758ab3054e233456e868b053a0dc2238c051000a2a72229c8af16ed111e64b94b3187911161e485dd075a2124a568852887b1a8c6064109a672042221dc3cb07d108fe2df823e886f1714674436587760d92217c0010ce103ee07d80a0885b31b405040f7877603da206c01717ed0f0e1d78586876315b404e43a1992e0e4e333873486a34e444568898865f1b149c892230a6d0b1e3c6878f058e4a7a196c2bf28d237ea18cc84722d60c069028c0c85ef0f5407084f709f90b962bf920485bb1a1c36f85da858f45ac44e84da858b0afc1a89234835b06b45a7426187460982160c3a911a90a469f08be6851b3a6c93f82d307860e7a130c351088d06fe0df84df0a99097627d8766849315b45f2405185aa014210fc179001a2c1210ad1950c3d0816386830a832718cc916415b8312211209dc4ef24160c0207dc8950d4102c61a181b280ab180c2ff86f680a3001400b813b00aa02c43e9815b032603ec1db8aa51616) (q (ReplayFast.packedGroup 6 0x309a04fc00518b2092462e91f90d3a34643a785c904722cdc06c8bc713260a645fc80d7013e16a42f784ef0b8a218456b409f989a027ca28807115ad03660028239166e4f5c3c9880d0f1a46dc8b58c590b92036470b84b71862313437a85a918aa17bc3b485071889092656b800518b20f6411c8b371cae1e6c3c78d23028e207a11cc00518b215c462a824b04723174a268c3104924e9c61e424b840230f4124c23918ba0924531865117f109260028c590b5635cc11c8c5d037a2fe4351820283830d640b583cb054a035c0e04239800a316418b8c3d0b922b5c3a5823914c60bec2bb8571189a31443fe8c548473001462c8317187a2b5c4a48c3106b205ac1d483cb17f20a9406b92b708750866002857118b10806002875118b107f687c90db043244aa0f3c1470501076636b835b204906ee1b1835b14cd06b61d482a106c610ea0d2c3a70cf63c620cac5bd0a36347206fc00501be300a0c2c5ab1b4d05e60028b6082eb0014257416789864ce209ec0051bbd04ee00281ba826300145f541058896196c16d40fb800a316207cd2d103a20e0476340df800a037c64140e3853e091442b40df902e31ca053c5bf272d01d60028ba880af00145434051854a0f247408e2280430014612401d800a32ea00bc0051989003664f8005804216e406f8017000a029c02b80e306a6005c1b2809d000a037c0108969003a301402884fb01be038c1a98017001a0aa400282d5020a0eec91885b1234e031404b93e700ea44a2028c0e306a60142071c0df003a005c00280210b7230341e680fa81bf00745654057803a2caa028c01d14ad0086010801d82620072015c20101f1007600b800501be246c00e80f5005601443ef809d00ae038c42a8d8081c700341f88b23109a036c14f877f03b215ac5a84057801a0a445ad402b803a003406f82a90056457c8d48097001a23d41fe402b80ae007600b800501be246c0068cbf003a15b40068cc2803b005c01581a5003900ae00680df055200ac3e38a8a805700ac00680df0552005c00280e301921fb44158735003a0804661402b802e001406f891b005504161ee85b1077646a496c81eb03f9015e06f8017000a038c48880c880a300343bd8b628057003465f4017801a015c028801716f22a6c2dc802b161a029e9f18d808057015c006805116f216e40158a9b002e0d4c5b683a306be5094006845280a3015c0288b810276041405383d700ae00342298ccf1142095c58c413b80a2015c5c08105014e16e402b802b02760d4c5ca413b8d4611ca082c0571549029e02b800d1755015e08280a7002e16ec09d80570056029c082813b16560f642dd8353002e176c07d83188277029c56541058042029e2ad8051014e037c082800d18b904162918d80814f029c0068b62814f156c05340fb8746242a053c02b06a6014400680a701c7003465040a781be31741ea85bb07460d7c05340df801a2c2a02bc2c71b0100ae006802b0db6015a03ec3a305cd015e51b802b805633c401094df0057295c2ad801c80430034614401d95160036006800500a22e04028800d002e00741e4819b0b762b5c21183a91316041462a89510dd20f8c2ed879f06564f6c784882b069e09fc0b482bd06fd0076006801d00a230f2006c02100ae05e4006877b1b021e5c44d802b06be33d476283770532523c0f3891b129a1a0412a80ff04922fa2015c057001a1dec00e833d05aa111a006c02b0042015c006891b16b215b40d28b5c8057003458c800d027a0e8c02b835f12362d642dd866912b21fb4415807d0bb9008602b802106be037c93181690c32003402b80df0ba20f94010817924ea4b7c0bc85d501c652f409d86810055038e48d8b5881bf008402b80df08461dec76287df047228da06fc0570042003406f809d0ada246c0ca8b1481bf19a458c405781f6015c06f80e329660c5457f405780ae03ec1f2819f001a0b5400e871d24c64b8c0718a15062222cc39a809d0fbe08bc9f88175051904f600e800d169503ee55280570b76038c2c685da81c7003454c4057803a2bba006c0fb001a02fc02b82d501c6246c09e864b24c6307c3fd923b0792011c20b831b0fda1a042db882b1262133a09ec05701c60d7c09e856d0b6e059c46c879e82cf16dc02b80e30cd206b45bb413d81c6246c5d080e300ae0d7c2dd83cb0f3d038e07d800d00ae007409e864b22be2b2c1e480e308862bfa09ec13d062a2a942dd876315fd04f609e8aa515960bdc1f6413d8726015c0c28aa081f703ec02b8261027a0d7c48d816704ba0ec20b3c167049504f613983b101f6015c09e8acb0b6a0b02139c26106a22bfa130ca1512362a041d8805701f628541af825d803a1cd442987ef264e0dba07dc25d0fbe16d402b83a30baa098450a80fb1cb2031c63c85dd109245bc39486810a820b7a07dc7df04c216d41d180fb0bba214c3f782e7159509862da83a302f20d7c39a8e59018e1e7c4248853027e0ddc3e4916f0fde0bac394836f03ce1a0414c827684bb1f7c1c9915f02f22bfa125c91106dd08e61558b68832b0f2c12e8a81110e28520c2c66915fd015e02b8021001a17540c285d107ca192c93192e31d46457c3fd813303060a9c14b82390af9061600e8c9d003a1cd4423916b06022e52010c02100af15b40ca40218042007404e85b50496) (ReplayFast.packedGroup 6 0x2440d981b92476164417a83ff0532037c0ff8292800b0f741fa800f008a01740468e751d0e174406382db04ae09fc00280e305d5031e022800f013a0fd406380d905ce0b7c36b86a30e76146445182ab0faa356c168828c81b3031c1ee800f013a01140468e751d0e16cc0b483f501fa036416040fd818e0174022800f013a0fd43518d9304c225a428c82971ab60402063c3f507ba003c022808d1cea3a1c2e88016811b0174022800f013a0f741fa92d703a2498c2c591a724720724031808d027203f415e816f018d03f61fa805d24c6023409c804501fa04d209cc2db04fe364c17541358582364c13040fd81fa003c04e816f011a0f740e885b300ba0fd436b8969101e228c3b291810202356c6c982968203364c12e40fd801e02740b783dd03a216cc93183f501ae036636b8969101e10344518d5b0eca460415440c7861e01c476e408da4c6011400783f504ae0364173405d808a0f741dd805d12e2030c10f81d080bb003c8af80a1008a0fd402e820d011a39d406382e705be0d6c97d40c787ea0eec07e81330402031c10f40fd8272549202ec00f22be01741dd83dd008a054c059800f22be02841fa80fd08ee018409c88f70caa0b9c16f813505560f3c12183c306d60a3207ec3bb07ba01140a9800f22be02841fa944725c6162c96c813301be031c06cc045001e02741fa82df01fa03643518d5b0201060e1fa805682a706e4101858b1d45040628c82aa81fb095c173828d12d20362022c04524c6003c1fa80fd22be005c01081311b26015a07ec045011b003c02ec3f507ba07441dd92d70b163b1c8d394c1018e015a022c00f077605dc02294470b16165c8d392d9007e0d040468e0f247601742bc8bc080bb05dc02294470b16469c0b988f7118a1a5c0b98177118a0fd402294470b16469c47b82f7001e05dc0228173118a0fd477c85151f42426407e8056808b05cc0bb88c501420fd4022952511ee49741b482f70d2e41d477c818d1fb901161b483bb07ba100c1ff8477037216440bb8101001e06740c1927b03ca48ec022815304ce0174288415388ee0fd4007817302ee231493d81530202078402b41e5837216440bb8173059e081a0f0c0a100e203a48ec8eef049e0d84148418384ca054c23b81770202003c04e8173118a0fd434b82f71eda375484c81f501b209cc16282ab0b7e0ecc28d841282a705dc0078173118a0fd428a400f8776003c10981e10372162ca23811b2251003e007821725ad003e007899b0f8e0fd410b944725c6162c96c81330eea394c0c18067043204840a992ef0e2a0dac25482f70d2e079210cc0f1062a0bdc34b85f4842f003c0898786801f0f741dd81b30372162ca2381d101ca25c400741e187ba0fd41dd8531042606cc0dc858b288e074407281e1068600e406e812c84270eec05b80ad0e660dd2101c1b30372475411d40df81be0b9a100c3dd288e003c0e8413981ea02cc1ee840b25b104d61ee83bb033a04d4a2381d10272003c1cf859125b104d61ee83bb0b16165c09a92d8818f23dc1f380c703ea03d428a800d07ba3a8c2e880f1062a426a0fac4f50495079e82a82291df5041e9028020809b086c82a8107009a122485581e72109041e083871920ee08c4961904283cf1194180404d809a1d82083d30b1df5013632e848b2136115423e8489092a42448428efb005a079c83381070099079e24a8efb0912421422a87190e1a1c0c83b90b3005208c435690432a4621c47ef404d8c6208b411b904320ee136430e92671f463f7c80c8213030e013401440fb89b24242069c0d50b86103a04fc0fb0aee086462a8c5101a631742df851b15ae027c5c080fb03ce0fd461e823f18620f844108faf078203545e3840f17f1079e6288ad7166e05840a380d318ba086462a80fb013e2e042e58bf903ce30c41f081d101e21a8c2bd9531188a10fc80141e797f2034c62e821918aa2b5c351851881a72b5c10c8c5501f6027c5c085cb0e3a0f943a580d30d3a498c75182010d72298c09987850af607d46268c4503ce2cda100c0f5013e2e0407d874b01a650ac1f2871d15ae08642e592631d461ae409981f5166e051c2bd8d3f188a01cc76841f58b9616ac360860f1306222a094c5c102da17f204fc09f187a0f2c11c8b3715ae086462a80fb19ce1e6c3c78f19103d027e0de80fb013e2f1c1008129010e0a645fc8203042e1a748fc8c5c825307d40948c5c83eb355407d412981f615c4383836918aa00a436b8c30813f080411c8b3701f6027c53182af05da07d406a8129012e35e43c6916b13a631741dc840507b60cb20fac0fb013e298c4e98c5d12de1e84453879b22de1e3c157824d05da08e459b89891af2025c6c3894d277e4b04364864f0d0219dc31286ad107221a4983824f24ed001600281f4862b0014a554311800a13ca187c0050909037600280dc814300140504301800a141217bc00528b503a600280e885d7001455a42e7800a29aa16fc00514a90b6e0028ac8858f00144f842c5800a29ea160c00518050af60028c828557001453f42a9800a3072150c00519790a7e0028cc0852f00145e24291800a312a146c00514c10a060028c5a84ff00145844279800a2c1a139c005148509860028bca84bb00145f14257800a284a125c005196509260028c8081b3001454440d7800a))))) (q (q (q (ReplayFast.packedGroup 6 0x200202ecbdb00b9064680a81871fb5060e7698ed708c63b62094c36306b62e0c59c8bfb18c615c41ea812918c9055e806935b27b905361e9816b1739051e174809e80d701ac217412f8a1603043c281270a96034a085c9210216119422b8f4082173ce422f912e81fb202496840d78b1e4b6a069c5a905f64e0c2ca93868037092c0288c91003632d406983b7025e32c406b8b9f0ea23e1c63a89331831035e0698051192203dc12540d3849602840698051192205a40eb8b9f02da4d62069c0511922092c3a8801b196a034c5cf85c707b2027c0288c910142092c3118b55077651f43ce87d526b2006c65a8051192202843ac8f8718e9034e04f801b196a014464880a10496172c0028b55028a034c02b82ed0bde03c460c85a70d4632bc0b086c5200e1c441b08ff281a7092c0288c91000a2d540508d810f22209c2bb8caf0d8a014c0c18cb127e231d200dc0d3013e0144648824b01ae075c0b4831716aa028407e801b18e903f60288c9128be035e125805119220c5c5aa8d190da202845cf80d3013e36043c687d11172252463a40d380a21f4c648405180a2027c06b8b5501a632d40858d5b195d034e60c80d716aa0284069805704960bcc4a4874b01fa2e7a085c0a1025e32c460c80d716aa034c02b824b0ca204d45cf405181a6015c60c812f1962092c06b8b5501420d7c1d18051173e0bcc65a85bf05ad03f60e08c7481af04bc069805701ae32d407e82a5183103f60508cf9013e034c02b83cd1a662f7c1de8cb1074e0fbc8b087e70dae096463a40d78496252463a80d300ae02841d38cb107361e2c06b40d38496447c08580d3196a02841258f190f1a45ac417812f1962459c5cf857b24c603f4651412f8ae2092a085cb5501a632d41258571129215dc09c857b196231d46578b9f1946146c21f840881a7028412580d3173e15c42bb857b196232bc6908ca281a7034c5aa83a70216028463a835918321a8c474410b8496306439683e127e203c43518cb10af6328c0e6843f2121034e1258c1926e62f7c0858c7507c2034c7d7410b81420d641258c1926e62f7c122829d074a0f3408583ea81af0f1c1ab40cb88963b04330849081470c8c04f4099879a09ea02bc057028e1f9c8b78099013e4e440e44099828e1f9c8b7878f0fca22740a68a450322289c0cc8d791a464b044a680a30132094431289530d0a1f9444e87e701ae29dc1d480cb146e015c52b82b707921ee43aa8a8b025e1ac44a4874b108629b40ab90e68323015c0658191146d05360a387e7019628dc02b83bd029a29b44698259144d05360a387e5113a032c51b8057029a289c0c8c101032e2a2a0a6c0d714ee0ef40a387e70f1e1f9444e8057019628dc2e58d79012e285478c8a810ada2a144078a8b0e960f943a2874705721b9c0a6414781ae29dc02b814715162524536876f1429051e06b892f14ed035e0c8809f142a032c51b805703ae05a42bb8a8101ae29b49f88a8500a6208c417857b028d035e0c8809f00ae032c51b857715021b140028a27142a0bbc3e6881900a6035a0c8c0cb146e03dc02b40cb942a032c0c88a85035a19a453b41ad83222a142e080cb00ae06b45458d190da21bbc0dc41ad83222a1406583d9035a53f451341ad83222a14065805712d229b40cac3bb0821032e065809e828f065453c40cb80ae032c4a48a8b0ab6295a065ca15037a015c53680cb15161d2c0c88181028d032e0658a77075221fa0acd16b0fca06b20a3ca15150a05b480d40cb8196015c3a881bd03ba15c40c040cb8fa62a2c1ec85c706d6015c3a88a15037e51f40c8879d150a1d940a38a272746206c1ed8159019629b20a3c05724d6051c0e4c577150106fe0b5816d14da148454241b9929229b20c8c57100ad060e0c194970f221f2c1778324830715c409d4153818e4ab2080c5c907ca0bcc751833681372fa4098857b0aee2adc5ec8be502022da40a98b210262026c09f8149030a08e204dc5c102da146c0a98b2101362f4c8b3879d0eca15343c4879b104a064422d8532813704c43a883bb062e3e1c5f6809b1799054e2e081be82731df417941018262172c2bb8be50af62f6455b8be902022c840028bd3026a2fb417983e51292498c4fc8247100a3a8c5e691d506b21fec69f87aa826b146c6b7823f013e234c0754101826215dc5f2851b0af62f6455b81470202027c1da8d230f1a1e4444e8789104e14cc20f8bdf026a0d3c09c8a4500e606440b4816f03ae2f345e989490a7a2fb436880a6827304c455b857717ca051c691878d113a1e145dc874b0f722fb209ac1310b9654740b4816f19d62f32080c1310ae215dc5f4817d17c903f60b4819481ef1d4417f40e3827e157206fc74d002d036633991df24a1035e2b88a84818f17fc33c40918c1a3b6c0c68fc4811b25945cf407182da05bc5c5405d9ada335c0c38d8e808b0eac122829b03d21ed412d400f86aa0afc362872a800b00141fa800f012a03743c3400f8306001443283f500ba0eec1ee80050b9e074448a81b90b2206cc00780f501ee02842358ea30bca4fc415e82a111fa0a040228e3500e2083469d80d680bb00141fa80f705ee1a5c07a851503ea4262022c19d0686024417a400f801e0fd4010400f8e5a03d400285e501aa0f742e781d108d603dc9f883f5077606747f88e8725be) (ReplayFast.packedGroup 6 0xda4006402f805e046e02b8717027500be1a783a9005e01d408d812182d217143bc411b84f21fcc04f802f00ea0d3c083c3a90e42221c14f80fb8ada0072017d26304f20ea41f3834f02d20ce40bd833519b60a7c017809f19da007405281791b0233d4762814506f21e441bb822d26f503968b5810681c3156c01040d9a022061c7eb40af829a0f4c63840a3848208ac598407b813e0514051406b8b561e8c7c9404da22a446c22d8f2a805f19943a94001855e00040178049862a0122017c02f033e000406e92e307ca0394073806b25c6039c93181df01b226c40d4404981e21d4c85b402f80020abc0068075004200b613c8159020d0006000869d005a20c400081ad26e60abc14c80af06c600bc2bb88ef034a1aba017c3c9079a30a2016c001035a0abc01680af08a61acc1b1857b0ae21b4c382807702da1294673402d80021a740d69373055e17243a58441062615dc248857b00f6032c01685e702521c0c3838048805b279c09187030e0e4f72000c12f000200bc01680e1009a42943818490809b13bc39e804d110a4a8c85184ab00350386842908100f31cf4026c57b251100b6097802f0e3a093403c80e101f6376c27780f51df6079c016804d047a410c83b826b04c609a40f8851c81c313bc070873d110a4a8c00d89eb095609ac77c82352081038639e8001023a055c442801a80f304bc0178001210a15ec38e80010236038403c8ef081c31cf4277811d022e077c0ab8f9b01c24c3424384d920f9046e234845d1de24a9c83e402f825e1c74000802f210a41fc39e81230a1a4a24778908100f3370c11a823d045240e483681e1209900be0008147023615ec39e802f2512425a017c02f08ce116477a92a7211500be39e824d01ea04847b481e3005e413c0ab80790fee1ddc05480891f3a045c1148ef482af1284951824e824304741358ef5046a40f208dc50b0036051c285850d025e0fe438e873d24fe048c9449373035a048408d8157039606e411a823d045207347ae8d0f1ebe3d8c0f0c26304d227da0e6c50d094e2e6c21b8c1283731cf4944811b0242048c75f8ec301c212c40dc8ef88397119c2938cd7258a1984a95867d0045055e9448ef71ed63e7c0e581570a4d072e94480e10962428c0dcc26d1a9e36220abd2c5254a54c42b494850321051e09785c92136048c090811b0a1614341fc8efb1ede3e8c0a38467214a1c0c2f68740828f038425890ab04da410c10d823520aa1d8485240e1982203845cb404d809a08d485240fb824603ec84d412f81e200048428ddb028e04bc83b81b92136048c0ab41b9a0ee376c12680fb02af3bec1129055275e019c19d833f23be10bc92840fb81ea047408b80fa828f00040789085035a093480c8147025e41da0a3c0f503163bec091811d022e426c07dcf6f1f4600bc256808901521ddc3fb8b99214a113c07d412f81e21c5c85b410988fe4b32057c43d194100062bd857700010126246815720e641bc22e8b8480030124057811d007a10d40699261244218d40419373290a156498b8117021200040d682af0ae21c5c37f903b26360d2409481b9028e3f92057c049000215dc2ac80af018216a409781270e26152c9c2929b0e2e0802084c04900021fe42bd81090bd215dc05780c1024e152c3b89385253504263fc8049000215dc09780af886a4ce42b340498a1a142c8e881230aee10cc21a91e7039500062e580010242046c285850d1f5e073c0e991d1071a065c1f08109248e15a44b84001815e172c2bb8049000215ec0fe8719086610d40e5c5ff000e4a3c6c440af809200042bb81cd0c76072c05780e5032e3eba0e6c57b0865072e00085ff0c6a072c2988613251e00f478041cb8c7600042e581cb0172065c0e8857112e1072e2bb80490af610d20dfc5410a3d012606085cb03fa049c073878500021c5c06c40018b96067c000826b04c609a43218049260e07f409380e5039506b605080c10b52142c0d681bf000209b4131826925364c34268938300924c1c2d181cd03fa049c0e5c0e71012261c0e582cd1b210736050850b035a06fc13681cd261906fe050850b0b5203049b982af03c2133424e80d703ea028428585a90ae2279c2bb857b0e2e1bfc38587130402045c81d81bf00720c2c5778acb154a2a64172809e837f0a640419317290a06fc1a58348837f0c2c0df8aee8403049c4a78f0083eb028428585a90182078426680d70b2a15c42bd871315ea07d410092d1022e0fcc0854201aa620d2c08541f5800e472c08581171f5e0dc40e741e1835a07d40f041fd822e1fe40e741f581421e14389850b0ae215dc2bd871724422bd421c8007239607f40fa8b0483fb18140fe90cd046a44720fec45f263107d621f81f51e0e08f486b41f5846608c47a041e5864e2b6c56841e3a68a484409341e1835a028428581cd818207262bb857b2442159c21c41ad8142142c2d480c126e61a3c94d930d09a24e0c321842b0862035c2b889e70e2e1bfc0cb81ad0392253c98b812683930284347930d0c7e10c421586350c8610742ff80c10c06078c15782991e02045c3fc903b01060d24a42931b037e2b44067832f15d106fe1938fe503720ba456c8a9d159e0b6456a41b9a1e208740fe41ad814210c431a86430bfe184c10781d10ff23c020cbc3812801042e08589210902)) (q (ReplayFast.packedGroup 6 0x310c1db836b1f0e2e1401a40319bf6194c0184099801a01f40108b4f01322bcc2bb817d15e10266006807d0f22209c2bb8ca700a63292018c03118dd024e9028ac080eb1d44006401d803a322a010c01d0042322a035cf9700d6402a010c00d15ea001418b8571032a03c43698181170a406200ec01d169e0e9c0068093129231bc03a85770ae2329404c809c803b304c049800d00ea0084049800d00ea0bcc00e80a080eb00342bb800d279201d4049800d129231bc052937302722f6457a8b9b074a0d640f940a581263294006894918de2d3c1d3809984162bd203ac00d18260a741d48bd90aee4dcc6528af5169e003403a8cab129231bc10593c88043008457a409380ea32aa048c82106da3bba03ac0751a02304a03ac07500ad02262bb800c80eb2bd403a8b9b0ab6304a03ec571001901d61e6800d0aee32946b7809f00ea329c9f8809518de1f845a74075801a304c1d48135169e02ac781403583ba31bc0c0946e8063252465540118896182c3048010805f060c0178ff708d23fe2017c46708ca4012008d1cb0022004c379402d8c1a056c048402786b630aa010c0210ae202744a48c6f0e96336c8af81010da2027c8c787a680430ea42b8809d17362524637835907ce2c740f9401d929231bc3a58b9b0382015a00cc019077e0cdca6880b0802f498c03092e2801b0034098802f049209e400b807502d60f440cd8027057e0434010400d803a003406f802f049209e400b807502d60f440cd802706aa0afc75a947d0f361e743ea83af06421d541458020803b00bc1248279002e01d40b583d1001a009c16a813b00ae03742e2862302f200d48dd4017801a005c09d801d00ae338c0984017802e1d34006401d802e00340028179033200bc1248279004e0d5466d86d10062069c0104017802e0034002817900421ee4450878f004e360413c400d8042009c00683a3005e092413c8355005a01d400e8017062a23a200ec089001a01f41528057005e09241e38279004e0d5467a801c80fb02240178249001a0f1c13c802706aa01f402b881d003901f6006808901320f940cf871d004e03d406d81d500fa1f943dd822f005e09241e3802705aa09e434e927f052a0b4c121839f0782024a04cc027005e092413c829f02de07fc47f4093903a05e2044c00d005e0924013827902620a74144807501120f942e883c706aa24a43f287bb0fa2026414f82d10da2390c34e809281331f943dd800d005e0924013827902620a74144807501120f942e883c71202024e70d8332811300340178249004e09e414e824507460d5400b89290fca0c5418e4027813e009c13c802f04920d6c018836b201a00840178249275e4bea018c279005e09240b4816b02de01d40e1829e804f027c00683a901120a7c0498031004d022600683a9005e092413c8359078e022418883e8811300bc12482790fca45ac04492b900e90226017824904f200341ac83c701d2015c04a81791ace03ea018c54701d2015c1d4802f049209e41ac876f0e421f9c03a916f002a00c400d92010261009e017824904f205bc04f80e9001a0ea41ac81792a3a0f1c163876f004e1f14a7287e50fce18943c78d230286026436a86d90d8e21d443c87570eee1a1434180a901120a3c0104099875200bc1248279078e0b240104093805e092413c800d06b2005c36b85bf0131007600e817880a304c414e8020803b00bc12480bd25da0f040d980e30039012e049853a80930014006402f80a2015c0248075005e00341e5804b013e20fc13c40518096027c017800d0746012403a827901ca0d7c090402f809201d401080a500a200bc1ed804b01ba240c0bc8021009201d404f886504f221bc14f40a58ab6005a028c04900ea015c09d874d01c10126024945f04f20084025809f001a0f24028888719ea0074052817880a30034010804b013e09e41e48049054e33d434e8179005e015c09e80210096027c13c80c90fca1eec02486eb029602748db835f0b7a036c45588c100a2457c0984049804201240bc80170096027c01780f1062a1ee483b87b711410126024800502ea015a024c0490096037400b83e1013e00bc48186dd00420c540bc85c302620f5c10a8738809703a402b804b014e05e413c811b00ea0e5c02440a7814e01d408d8278814f0b2c0178f59053e0084074805700960034165802f0792041c09186d10dd6029c00b412381d2015c025800d07920f84017853d23b605dc18892dd23be50d433186bf054e54d2083c8a1113a041a08dc0e900ae012c00683a9059600bc1e5812902f2046c09180170ea651f483d81891a460a14010412981d2015c025800d075204a414f83630e4104a6017812901c3038400b4129877e067416583e31e0a1bd42e692bb28660d1a091c0e900ae012c00683cb0fe605a4165802f023617140e2411b8f3645ac083cd290d7a0ef4098404b8096005c01083b7059600bc0838075000a06ac0bc41079f0a000409885f309ca05e48b787c72402006a072c02f013e037408d8075020e0f6c48181791b0203943c64107823601d404f800d06be041a08dc11b24c6012208dc3e101ba027c017890302f200849318d810156005a017c11b04f2048c1b4800d005e005c1b3809f19f205e405293f1003a33b414f412386d200341a780750cde03943f2402f805e) (q (ReplayFast.packedGroup 6 0x16434b8cfb1df106d600281b5001a457499381cd001a45740da8005021f0aec08741cd801a45740da80590142001405882bb232d06d600693730b561a5c0da85710006094c9b9809a83970cc40e992d110e606da0e4c577247507162d5839107120fec0db40f98b56172c07c41c3a1fe3c6c090910280974d341c483810b9616ac66e888b033e0fec025884e838317b4006405b8e2600c202cc05900b6255c551888a80b3172c96881d100b20e0471a41bda6e6015a0dcc00506da0bf438c87ce835b16a494d40cb835a124c32b800d0cea3d548e28703019506ce285800c835b11ec0468153a106428c083908e8293000c09641438262006a085c10b221104e60a9913882173c84085910a81971cf420a40159de2046c83e400f8b5635cc5f480cb193a003c00a88930036025c12f8c20801f2c140658c9d001e330c2bb8cb71ade027a065c5ab1ae62fa400192d90f8e0bb440a8f750af630840da932f013e31f40a1895a801f04e418b85ab1ae6000c64e8be9001e027c00a801b0d2e1a2c832829d1841003e18b8c9d0b5635cc5f483a50aee279c4a48cb70196142c63e814900361a2c00741ab9de2048c77b41a99db2043476a41a78352069c09481231e5906a688a8f2b026a44820d3cf2701fe445a0d2c1292101066e8178129205505662d582f8804715ec01140c7801a031c2ff857b132e10e2063c57b0895008e26791b5018e23b424d844b02b2008a0ccc7190409064e085902c831f063c080811b1e79063e7a381292265060e77f9089021642520a2c3630289000e00180e282ff048477a417d9df64244090810b214a42142bb8f2281d703ac77a417ba1124284080909482f34ce4486812c82eb1d7c2b2821082bb05740ba9081020242320bac123021a41f20b8d06f20da041c8394169a4261c6a081c08502050576845907f020e425a0a9cf4d021644fa000c1530002015c0ae8aef1a022b2a000c17115c205a40ae8aef014200343c28acb0f721a6445088a9156e1fbc8af800111be2a6404f8717126905c60b493f102d20f84582872d02d200346d5857b2a622b2c07880990d4642420b4c1530e5a0c320aec00d0ea205a4552807d160a00340ae8a9901c202642bb8aff0a3605f4204809f03ba2b820b4c07d160a00340ae8a990aee03dc57f817d013d0566318803082a72c2c0a980cb001903be04c9094819717243a580a105f601f404e8949019605c455240cb8af6032c0f680ef00fa02744a4818102b1054e0a98b0a82b701f404d4153801a02843a58785080d052e0398ef4824f1c5c360411da0de41c408d8eee804f079456d8026822f3cec0808f44822744dc89e810b1e9502ee04780ba81d7425c09a907e819f033c7788ef7020e3bca073cedb0a923bca067c0cf2102042c84640cf824204d483e40bb897a127a056c9b10f9d0236286800c80f3001c21c4045a59a0fcc095402fa0ee3bec0c590188007003400087510af60bb42b880d70aee000c3c2814b02f2047405d815324be10e42ff8635005e0da4928402f8ea2083c0c74003800200341768571013615dc2bd80cf0142000c1dd934d1036065407580ad11ae037404b8113023a04fc0a1802f013e0afc1aa8044805f06542d5831710360eec3a8836b068a4e8c036838b29f205a41818f008007003417680010ae2026c3a885770af6000c08b808328c600bc1db836b0dc651e2017d2ff013e07a481d4003801a0bb405085770ae215ec00080792672539c8e580030062056c0174079801a0bb400085770ae215ec09380791aa610cc21a91e70bfe001c2a5928f03ae25c41b48f0080f300342bd82ed0ea215c40008697024e05d41f980a10aee033c018807905fe039c01740798d2e023403c4175803615dc0de854b086a093a03cc07923f222bc8554153818e054c9c2817482f316a428591b509a218ec0e441778e1a064a0bac44b006105a60b4871a819f00340008bb90ae215dc6108acb183e05d404f87d3019d05d61d981e906c2052436282f100a5033e6148acb18421d441db81dd06d603dc0c08c050806033c1c586fb02d30154916415b8ea20dac386950082b302647c641578aee15ec9c2414d8bd65374384414b9aa6497c13891b4828f01cc76d4145806a27320a1d3231e62399c018413d8ce63cc4928401d88da007209dc46f003904d6233801c826313fc00e412f89e20072094c4650039048e231801c8243118400e411b88be0072086c45d0039042e22d801c820f116400e410188ae007207fc4690039033e0b781d880ef0b2c03b401980260062051c0a3019d032e03e80ca81f7000407f40e98ac21ada072cc97013e52cc5a540e38566000415c40e18af6003206fc5770bce178499a40dd800a15c40ca818080e701cc00e40db89f20072064c5a9001902c615682a3181902ae02d943722fa05fa041c00b0026020a026c04d003902a6229816d0e0900be0b0807b005d029e5ca816d193900be00e802f10b23532019c01d00664222052c63b2441026621f801c809b01349ea8f2708be444a049cd5329dd01de1b394ee806b01dc00e400380063efc018c49702160072010c41f003b0074044803100422d3c57a8d25194900c604c878d22d600c4569800d01ee024c54f403181323114006878d22d600d401880f7173500d604c800d00fa310c07b800d0ea2) (ReplayFast.packedGroup 6 0x9405e817d0122135c8504091804a024484540a78ab218dc0184091804a00c40018089267203040ad809101fe4504886825521ad024678f8f4304aa3c1a046d14301fe3d1a02fc10d09ae4542027ca97038a2cfa024d227039100fe05c8fda804b06cc0468025007e1cf405d4025809e00fc012808d0006012432b91e504ee029a024c03f0006023401281b30036013c0e080490306032c05b80ed020e417411192112099013e0d9803f0fea49b2024c025011a024201fc07d011a00fc0d9802500060224027403f8006023401f804900be033c08c80d104fa03ca068c04900be00fc0d9801b011a033c08c8d970042022460f404f886610d43018601001614a4027405f804a023402f4049811a06cc06887f5007e006c0248025011a000c03e82268093009405b808d019e054c08c804901db3d9c258907c8093041c0248f9a81733f5c0838fd4807f02e432e8003007e046409c81b300360234044807d0002020c055812d00d900fe05c865b0366023401f404f81ea030c0048007093e013c0e440d18bfe02ee04484328173023433a8003004a1e9431b808d0366346c0128003014f094c0ad406d81e630345bb8c210ffa307a020c07d014d00fe0e0808923ce060a012c0f50186023401280bb0c1200fc03e844a807f009405d86090c02047c076808d0cea033a012c07d01720094046803f0112489c301860b0ce900fe046811f017253e4012859f0b3a045400080890e321c340168041007e04dc0af80ad035e1aec1e28307258601b205cc0250b3e1674076811f011a033c2a9844b2396182c00980890a510106044807d0b3e167406f9227005900960e480250d02000c0e4802501a202e40208db91b6209540ad40d18112059400181c9070e0e640d1819d0366034413a81a102be071c0fc8719070e0e545204165800607241c38399034606740d980d104ea06841ce80ed0c6e07bc320854502ca071e04681c901da047c0d9805d019d03b60d9808d0006210499c91d10086132430080ed017603d429c81c7039302cc2d241c7833a0e1c1cc842104ea539a0ddd013037640420e2c16f02d62c5a0dec021170d06ee080900e80bb0174050417387c205cc25a41239dca3b840918ee680cb067c096806507e64a5c2a940db800606c430a812a80cf036c02b400d80ce00320d6c1ad001905f60be800c801f003c0064023804600320abc1570019037606e800c815702ac00640df81be00320dcd25f001903de07b800c832b065400640d381a6003206bc0d7001906de6d5800c830b061400641b591ae00320c7c3170019022e045800c82ef279c00641758d8200320b1c6130019056668c800c82ab0fec0064151903600320a7c1d70019050e9a6800c827b3ebc006413985da0032099d373001904b6968800c824f227c006412591160032087c1d3001903f68fc800c81f3178c00640f58bc20032076c5a7001903562e4800c819b172c00640c58bde0032061c5e7001902fe2d5800c817b014401840b7a1463dac2589080816b550426740b3801a15ec04040ad8b4a14ec0b1409b80ae220c04d809f03d240d204ad3770019024e6c5800c804f009c0f240918cc2017e8e1800300be0492047c003008901ae7918051800600f4028406982023b8a033c0030a1602fc34d815080c7146c29f405b8286015a02cc18f02710146021812c8097521493e404989c2421408390a48073404480a8107201d00ae00180868033216c0ba4005801a0124015915f0b9616c40ce8059007207ac9a681b7016a0fec0e2838b00960cdc6ad8019000a1b0409380510126131c25f8d530ade14a490994d680a30144968806500b50146034805a800b01248af802b0096356c00285b1007206dc0f5934d016a4c9c15883fb0716071402c85cb033a47bc28385a500a24b441438425244e180c305922d0c3a19d40564051809216c48af802b00b200e40f5934d016a06dc1fd804b066e001499382b107162084031806a809701242d88039005606dc0f5934d016a072496880ed0aee23ea01cc0490056172c1c081d31d4600e4a6080c48073172c1c081d100924b5409980390012012a01cc04900560e040e985cb1d4603b2015c0030a1602fc665802b0ff604b41c0869b00720fea024c00d00920efc2e58185029e05540288159012a4dcc40480fd1d4602ac033838b011e024417e88be812305dc292408f809201440c28155029e2024001809501fa02ac2e581591d460e2c03383bf26e6234c035c1b902ee3c3a028c049030a053c46983bf269a02840028059016e024404788f70166014496880d5278202f482d8eed031601aa028c059000a019c02880bd816206ec82582211ddd014602c8eed017a0142047c0b7009206140aa88d3077e4d342d58005033a4c9c07c80cd125636ec04785568123362c0934049814201240068091017b15ec03940b7800a0ae2048c0f500b200140588eed012217e415d409186da009c7774049836a01240e5800c809301240da80050122030c0874091801a16ac0da808b00a251fc07c923711d6074c0e3923b036d01460de800c8093015c0da80bd00a201bc05b804901164934002813c80a306d404880bd039601260288048839702f492680b7000a16ac04581cb027b0db409e4091814200140068059039a0f042fc8091004f0d8c01341cd801a)))) (q (q (ReplayFast.packedGroup 6 0xb6050890d005900be00280b3018603d40e0802b00fa022425d85a5005e002c29493b70d6a1c6a017c005016600ac07a80c309761694044807d01c200240068079004a10e43018529002601fc00bc02d0001003605980c301ea17ac21c84350c0612ec1044009800a02cc06180f5038200ac070807d011200341f081d1027a005c00484bb016d005e01280e101123fc4791400d800a03d401280e100fa022400680451e4500360708005004a03d4006802b00f202240b381250982008c2ac801900fa00bc7f8800501860704070807d011210e435484350e3612ec02a872324c6005c35c402fa2e204b4087838b032e25c4a4193270562009c0e1400d807a2422002c07d000a00bc066800d006a01164b88ff1039d00d6044807d01c200ac0028045005e033401a800d0102008c2ac801908721aa49c284350616011c0288ea3032e0adc081805680a301fc01380b4808f180c06684c7244e14a4a6081ce808b03340408559008e150c3ad8439270a180c0229333098d0116064929b02aa0e04a6b814302c100be002800d01c20224017403581c2022438980b923cd00be01783e11fe204f2017d385086a058c04581ac801b00140668051001a0f840b981d0801b000c07080890ab201ac05d85ff041e185a002c0e1011200140da800d01120384002802f0872180c79180bf036a0204015802300fa027403486ff01f201d4009807f006a2144033403580460384044802f1e461aa403e802b010206d421c860300ea255400980bf097e00d40568045000101d601780bf109e14a4263406981120384002802f087218042ff80bf02ee008c352909509964282017c043008e0492002c02f00fa0274070802300ea1c4c37f800500cf00a4034854900ce422a03ac02f00fa027401180e101dd01a68089015021a404a017c0e10036000c070808902f201449c286a90ab203ec040802b003203e4000815b04a6131c71d830b013e01eca6380e4805700ac13780e10112156403e819f03020e1c1ca83051b1e35b46d882e31b7900ae0d0819f01c202242ac807d005617ac16e8f230be100ae1c78395068e1bfc6f2402380fa0224063401981c201f4044806900da026403a802b010e008c01780e10032034a04cc06900fa0384a7c401980ea00ac011814f00fa000404e807101c201f4034807501120064082406980ea00ac0438023029e00bc03e800101c2022404d80310e0600dc04e809900d201c40ca890680d301a481481931dc901a6034811b0252409a04cc04d0f060264054818d00d102660c58098813701d401580870046053c017807d00020384044855901361c0c932819902a21e0c04e807b015201c41ed893c81533f1c08d8ece81370384044855900ea00ac0438023005e01f40008045008e150c21c871b013606540c780548137058491583b7281502662a481891da9021e0708084804701d40708023010e000c042402381ba00bc03a80e100fa022406b80870132000c0b080610192031406681811f0e0ee40a6802301361342017c075004a021c15a802f00ea01f42018f8707ba0602049c0250125026603a807d01ee07740c0402f804a038428980c30002022404c802f031e1f4c07e86e728ba0584936873d298a0ee4016922105c2134a017c07d01c2053c012802f000102660a7802500fa00040708159005f0214078802f0152051c02b4077813201cc779404580ee011205ac0cb016a446c07f911c816b048408d912080ef01dc3c18187031a046c8104077808a032c3c181891dce0434771400580fa0012022c045016a400408d9004806b010c25f84390842180c1044005811203b400280770ab200d406a852b0e161aa406480c080c3028402d8282806b018404480ed2a62001403b87f90069026e0ab84c5018100d601a800080c30224076800500ee01842ac81b502a2457c0c282bb013501de2ac81bf08920efc03b40d586ce0c2a05bc5a5084a03a438d40b5808a02dc07f8ffe800b01f408580f301ae1c2c08580f301ae035407687f9011215644b88181086a4e14002871700ea02d40df830b004e0472085c0ed011203244b8843481e70354076808912e2106a06ac0ed0112010c99c84390c06489c040807d01aa131c066818081ab067c0c0406181da1fe40448149008610e43019227267203cc001812b0102018421084c701aa03e4264809081e7157c22885ff017503b6a98815c81a7048c0cd813501fe40a2034c0691dc1034607580ff03490236069808d01a2046c7a840d3a29244fc0908f4c81a3043404640cb9e563ca40868f2c818317ac06680c4814f029c0854015802a04040948ef2817b0c2418583bd259502ee0128051087102e606480c4814f029c08081291e3d029e78e811b220d01e606180f5265e150426184bb00f20722004c0c301ea10d421980090c06180420c849f039101e60238137109e38ea036d1cb089617fc03c405fa396112c0099458806b00d403d804583523b5a01bc113022e04a408d91308037006c012800300fa01140bd401b804a02240018179004a03240bb800300fa0114044805102ae10e40698091006e044400d919b004a425402f90a08037009404480d72336000c31a871903720d2c03e81270142006c096931700d9024601280910c6a0162048c0250112029c8cd8090816f04840868ed68123) (ReplayFast.packedGroup 5 0x38c02b80b1014d006e47d927c801f0384002800f01da000401180d2801f0014070807d02120572001c00501c201f40508003003a003c01080c300360424011c1a7031606ac77a40218006038403e8ec10166007400780e100fa000c42d80a1011200840cf80cd002100861a4807118fa05ac5d2401d81c254c4001401b81c201f400188590362022405f80c3290a036c030400f80fa003c07094f90005003e001800501c201f4044800f01a603d406180b31b1e004200ac0df026e4edc0b4400f800601f4084400381c2024c00180050376008c38987030126000c050800501c201f4044802b001e007400d802100b201bc00a8349009e009ca429282804f0e9c017802703123ff2013d0e9139a0c7c63b401581c20014389807d00b202244b5868d033200ec1b1801480431c4c381800501c202240b6816f006a2e840318b0f06921a3402c401b803a003c0118703000602840028089003600d4010853d02c1006e38980e100fa006a00ec0230e26038403e801d0037006c04e401d81420384044816d02de007401081bd1741008601180e1000a024c38980590046003c381870d000600640708089010606dca3180290716152405e802720dd0076050816d001e00ac001801d019a33aa00ec0a101c202245d0802116260ea40a2400f80461c4c381870d0126000c050800501c201f40448175001e05b45d0801d004202bc1a482c300b233b4346938b16f900760118713012605d404480a100fa003c0b68ba10e06000c00280e1003a00b4057401d800a1c0c03e800f006a04fc3898175011205b45d0851b0cda03842998829100e0074037812f027500d60178549222606247fa402fa23206247fd402d8a3619b41a482c3005a14cc4148807003a1a3404a401d809a00dc0c58549003900b609f80948057008c38987030e1a19b4049800301420064070807d011200ac0ba800f02da05045d08b8f0586146c010802d1052014c299894b16f500b6403880d005a28c40988073027500b6099814316ca025c24c84b8801f003c04e402b8126001400c80e100fa02240158c8f192a0084097907e8057038405080030126008c015802f00320224016402f8e1a001400c80e1011204fc0c480a3009a02f41c581b6805b02840b780cd19d60ca46318b390a361c3a015c0a100320102011c093000a03840ae400d831200e2001c09301c2000c0068084802b3fbc7f581011fd9003600280e102ba1c4c004c0e10035000e050800501c200240018149025611dc00a828280130284070805b0296015a002c02b0046038403e8089000a00940e08079013a0024006802d005e1c0c01481f72035)) (q (ReplayFast.packedGroup 4 0x224084806d01ae03ac0dc808f00b5001600080e100061c640029531011201f408491cb000e112c2ff84390022004c06180f50166002c02f800d039212f44279485004a027438880650e2e003a008d015201e04d476d400f82da2e840fd90b8801b022400280e100fa472c003844b0bfe10e400187190029002e8e580070022068c0ce81a100ba521400f4005804a000c38c80e1000a021c067826f00f1001601280e1010a001400187070052009438c80e100fa0274073800101b204840c84005804a000c38c80e100fa022404380cf000a030c07a8971030210e421a819f0c0612ec0244005804a022407080030e32021c0678559066a3622001c0e100fa00140078025003a005c0678003111a002c0ed80aa800702240708003001e009400e8005002e033c025800c802f01f4070800301120424a9891cb290a005a00acdd11b86041c09a8dc90212335a006c01d000a03840b8803f001a0002001c0210006003c0e0819d003a009400280e100fa022400a84bd02860efc082801b019d008600781c1003a0014070807d011206140828032802b003c07a80030192072400e80b3038201f40448014803b003c00e807d01c253e4012809d0032000200ec00f004a021a00cc07700ad003e00787130012038403e800f29f2038400280870032) (q (ReplayFast.packedGroup 2 0x1c00280e100061c6438b808c800f000400280030e32038404480a502b90006000808700061c5c0044001800a001c00187190062038404480012672052402d908b02fe425a000c00500061c5c06b80e1000e1c64018800100fa022406484d102ee010c21c809100320272003c00500061c5c38c80e100fa) (ReplayFast.packedGroup 1 0x280030e32038403e80890002001c0049385021203ac06881aa8013038403e8996800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33302 : (runProg 6 (evenMask 217) (s33302,get4 s33302 0) p33302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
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
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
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
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h56 h62 h64 h76 h80 h87 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33302 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7259,(R u1 Z14 1)⟩,⟨(R u20 Z943 20),(R Z4733 u76 76),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1654,(R Z5526 u87 87),Z1654,Z1654⟩,⟨(R u113 Z2507 113),Z6384,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3850,(R (R Z7447 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1153,(R (R Z4885 u56 56) u120 120),Z1153,Z1153⟩,⟨Z1854,(R (R Z5698 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2734,Z6578,Z2734,Z2734⟩⟩,⟨⟨Z365,(R (R (R Z4107 u56 56) u76 76) u120 120),Z7635,Z365⟩,⟨Z1350,(R Z5041 u76 76),Z1350,Z1350⟩,⟨Z2045,Z6016,Z2045,Z2045⟩,⟨(R u124 Z3085 124),Z6793,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4447,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z6210,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3397,Z7012,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,Z7344,(R u65 Z32 65)⟩,⟨(R u20 Z995 20),Z4756,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1734,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,Z3882,(R (R (R Z7467 u16 16) u64 64) u80 80),Z263⟩,⟨(R u20 Z1206 20),(R Z4930 u76 76),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1924,(R (R Z5749 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u39 Z2804 39),Z6656,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z395,(R (R Z4176 u56 56) u120 120),Z7706,Z395⟩,⟨Z1381,(R (R Z5098 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u109 Z2110 109),Z6068,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6821,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4498 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R (R Z5294 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z6270,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,(R (R Z7077 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R (R Z7406 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u20 Z1011 20),Z4804,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u39 Z1782 39),Z5610,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2557 113),Z6464,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z4023,Z7495,Z289⟩,⟨(R u29 Z1260 29),(R (R Z4969 u76 76) u87 87),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1962,(R (R Z5853 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u62 Z2952 62),Z6726,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z460,Z4235,Z7782,Z460⟩,⟨Z1406,(R (R Z5134 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u108 Z2177 108),Z6116,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3258,Z6850,Z3258,Z3258⟩⟩,⟨⟨(R Z745 u16 16),Z4596,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),Z5434,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3542,Z7163,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R (R Z7426 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1120,Z4833,Z1120,Z1120⟩,⟨Z1828,Z5654,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6520,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4065 u76 76) u87 87),Z7567,(R u39 Z320 39)⟩,⟨Z1317,(R (R (R Z4998 u56 56) u76 76) u120 120),Z1317,Z1317⟩,⟨(R u39 Z1996 39),Z5980,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3026 124),Z6769,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4353 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u20 Z1427 20),(R (R Z5183 u56 56) u120 120),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2231,Z6154,Z2231,Z2231⟩,⟨Z3328,(R (R Z6934 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4659 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z5480,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2466 108),(R (R Z6342 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3596,(R (R Z7199 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,Z7290,(R u65 Z20 65)⟩,⟨Z962,(R Z4738 u76 76),Z962,Z962⟩,⟨(R Z1658 u80 80),(R Z5533 u87 87),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2511 113),(R Z6400 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨Z1160,Z4897,Z1160,Z1160⟩,⟨(R u108 Z1858 108),Z5710,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 Z2752 62),Z6588,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4123,Z7644,(R Z374 u16 16)⟩,⟨Z1356,(R Z5050 u76 76),Z1356,Z1356⟩,⟨Z2069,Z6030,Z2069,Z2069⟩,⟨(R u124 Z3089 124),Z6800,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z568,(R (R Z4453 u56 56) u120 120),Z568,Z568⟩,⟨(R u93 Z1488 93),Z5253,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6224,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3434,(R Z7033 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,Z7354,(R u1 Z37 1)⟩,⟨(R u20 Z999 20),Z4767,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1749,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6436,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3886,(R (R (R Z7478 u16 16) u64 64) u80 80),Z270⟩,⟨(R u20 Z1213 20),(R (R Z4952 u76 76) u87 87),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1934,(R (R Z5779 u56 56) u120 120),Z1934,Z1934⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z6668,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4203,Z7719,(R Z403 u80 80)⟩,⟨Z1385,(R Z5104 u87 87),Z1385,Z1385⟩,⟨Z2133,Z6082,Z2133,Z2133⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6830,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4527,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5303 u56 56) u120 120),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2357 109),Z6280,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3496,Z7084,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R (R Z7411 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R Z4813 u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1811,Z5619,Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z6476,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z294,Z4032,Z7506,Z294⟩,⟨Z1278,(R (R Z4974 u76 76) u87 87),Z1278,Z1278⟩,⟨Z1969,Z5930,Z1969,Z1969⟩,⟨(R u124 Z2976 124),Z6736,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z475,Z4250,(R Z7807 u64 64),Z475⟩,⟨Z1410,Z5142,Z1410,Z1410⟩,⟨Z2209,Z6124,Z2209,Z2209⟩,⟨Z3263,Z6857,Z3263,Z3263⟩⟩,⟨⟨Z750,Z4603,Z750,Z750⟩,⟨(R u29 Z1555 29),Z5442,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3564,Z7180,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R (R Z7432 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1132,Z4842,Z1132,Z1132⟩,⟨Z1837,(R (R Z5659 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4075 u76 76),Z7578,(R Z347 u87 87)⟩,⟨Z1327,(R Z5005 u76 76),Z1327,Z1327⟩,⟨(R u39 Z2001 39),Z5988,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z3031 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨(R u124 Z1446 124),(R (R Z5218 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2269 108),(R Z6168 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3337,(R (R Z6938 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4679 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1627 u16 16),(R (R Z5495 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u108 Z2473 108),Z6350,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3616,Z7224,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R (R Z7298 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4744 u76 76),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5542 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6408,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R (R Z7457 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1170,(R Z4908 u76 76),Z1170,Z1170⟩,⟨(R u108 Z1862 108),(R (R Z5721 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6600 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z380,Z4138,(R Z7677 u64 64),Z380⟩,⟨Z1360,Z5062,Z1360,Z1360⟩,⟨(R Z2078 u103 103),(R (R Z6044 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6807,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4471,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1492 93),Z5262,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,(R Z7067 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,Z7383,(R u1 Z43 1)⟩,⟨(R u20 Z1003 20),Z4773,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1757,(R (R Z5594 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u113 Z2549 113),(R Z6448 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z277,Z3979,(R (R (R Z7482 u16 16) u64 64) u80 80),Z277⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z4959 u76 76),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z1943,(R (R Z5803 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2902 49),Z6680,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4215,Z7739,(R u1 Z415 1)⟩,⟨Z1391,Z5116,Z1391,Z1391⟩,⟨(R (R Z2157 u44 44) u46 46),Z6090,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3229,Z6835,Z3229,Z3229⟩⟩,⟨⟨Z715,Z4556,Z715,Z715⟩,⟨(R u29 Z1508 29),(R Z5420 u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3527,(R Z7094 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7417 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1105,(R Z4817 u87 87),Z1105,Z1105⟩,⟨Z1815,(R (R Z5634 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6494,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z298,Z4046,Z7517,Z298⟩,⟨(R u93 Z1292 93),(R Z4980 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,Z5960,Z1974,Z1974⟩,⟨Z2999,(R (R Z6749 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z492,Z4322,(R Z7839 u64 64),Z492⟩,⟨Z1414,Z5156,Z1414,Z1414⟩,⟨(R Z2214 u44 44),Z6132,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3309 124),(R Z6873 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4607 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z5459,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3572,(R (R Z7190 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3823,(R (R Z7436 u16 16) u80 80),(R u20 Z158 20)⟩,⟨Z1140,Z4849,Z1140,Z1140⟩,⟨Z1845,Z5674,Z1845,Z1845⟩,⟨(R (R Z2649 u56 56) u60 60),Z6550,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R Z4087 u76 76),Z7585,(R (R Z351 u87 87) u103 103)⟩,⟨Z1333,(R Z5014 u76 76),Z1333,Z1333⟩,⟨(R u39 Z2031 39),Z5996,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3038,(R (R Z6783 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z531,(R Z4402 u87 87),Z531,Z531⟩,⟨(R u29 Z1469 29),(R Z5228 u87 87),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6180,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3352,(R (R Z6944 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z929,(R (R Z4693 u56 56) u120 120),Z929,Z929⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5510 u87 87),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6360,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3620,Z7242,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R (R Z7303 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u20 Z991 20),Z4751,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5555 u56 56) u87 87) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6416,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3878,(R (R Z7463 u16 16) u80 80),Z255⟩,⟨Z1201,(R (R (R Z4917 u56 56) u76 76) u120 120),Z1201,Z1201⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5737,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2785 u126 126),Z6612,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z386,Z4167,Z7695,Z386⟩,⟨Z1369,(R (R Z5069 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2082 u120 120),Z6054,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z6817 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4487,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z5271,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6248,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R (R Z7071 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R (R Z7401 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z1007 20),(R Z4799 u87 87),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6456,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z4002,(R (R (R Z7487 u16 16) u64 64) u80 80),Z285⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z4965 u76 76),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R Z1949 u46 46),Z5842,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2934 113),Z6696,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4227,(R Z7747 u64 64),(R u65 Z446 65)⟩,⟨Z1396,Z5127,Z1396,Z1396⟩,⟨(R u108 Z2164 108),Z6108,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6842,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4575 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z5427 u56 56) u87 87) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3534,Z7124,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z1114,(R Z4825 u87 87),Z1114,Z1114⟩,⟨Z1821,(R (R Z5643 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6510,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4055 u76 76),Z7552,(R u39 Z309 39)⟩,⟨Z1310,(R Z4990 u76 76),Z1310,Z1310⟩,⟨(R u39 Z1984 39),(R (R Z5972 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z3019,Z6758,Z3019,Z3019⟩⟩,⟨⟨Z504,Z4336,Z504,Z504⟩,⟨Z1419,(R (R Z5174 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u108 Z2220 108),Z6140,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3319,Z6896,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4650,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6332 u16 16) u80 80),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3589,(R (R Z7194 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z163,Z3845,(R (R Z7442 u16 16) u80 80),Z163⟩,⟨Z1145,(R (R Z4864 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1850,(R (R Z5689 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z6560,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,(R Z4098 u76 76),Z7620,Z357⟩,⟨Z1344,(R (R (R Z5025 u56 56) u76 76) u120 120),Z1344,Z1344⟩,⟨(R u39 Z2037 39),Z6008,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3079 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z556,Z4424,Z556,Z556⟩,⟨(R u29 Z1474 29),(R Z5234 u87 87),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6190,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3384,(R Z6970 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4717 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1643,(R (R (R Z5517 u56 56) u87 87) u120 120),Z1643,Z1643⟩,⟨(R u49 Z2500 49),Z6368,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3639,Z7251,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3652,Z7261,(R u1 Z16 1)⟩,⟨Z953,(R Z4734 u76 76),Z953,Z953⟩,⟨(R Z1655 u80 80),(R Z5527 u87 87),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),Z6386,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3852,(R (R Z7448 u16 16) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨Z1154,Z4888,Z1154,Z1154⟩,⟨(R u108 Z1855 108),Z5701,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 Z2742 62),Z6580,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z366,(R (R (R Z4108 u56 56) u76 76) u120 120),Z7637,Z366⟩,⟨Z1353,(R Z5042 u76 76),Z1353,Z1353⟩,⟨Z2048,Z6020,Z2048,Z2048⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6794,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4450,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),Z5247,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),Z6212,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3399,(R Z7015 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z7345,(R u65 Z34 65)⟩,⟨(R u20 Z996 20),Z4757,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1735,(R Z5576 u87 87),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6430,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z264,Z3883,(R (R Z7474 u16 16) u80 80),Z264⟩,⟨(R u20 Z1207 20),(R Z4932 u76 76),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1928,(R (R Z5757 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u39 Z2807 39),Z6658,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z398,Z4187,Z7707,Z398⟩,⟨Z1382,Z5101,Z1382,Z1382⟩,⟨(R u109 Z2116 109),Z6070,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z3176 62),Z6823,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4500 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z5298,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6272,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,(R (R Z7078 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R (R Z7407 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1042,Z4808,Z1042,Z1042⟩,⟨(R u39 Z1783 39),Z5611,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2558 113),Z6470,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z4026,Z7496,Z290⟩,⟨(R u29 Z1261 29),(R (R Z4970 u76 76) u87 87),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1963,(R (R Z5859 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u62 Z2953 62),(R (R Z6733 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z470,(R (R Z4238 u56 56) u120 120),(R Z7786 u64 64),Z470⟩,⟨Z1407,Z5138,Z1407,Z1407⟩,⟨Z2182,Z6118,Z2182,Z2182⟩,⟨Z3259,Z6851,Z3259,Z3259⟩⟩,⟨⟨(R Z746 u16 16),Z4597,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1552 u126 126),Z5436,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6310 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3543,(R Z7166 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R (R Z7428 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1122,(R (R Z4834 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1830,Z5656,Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z6524,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z321,(R Z4070 u76 76),Z7570,Z321⟩,⟨Z1321,(R Z5001 u76 76),Z1321,Z1321⟩,⟨(R u39 Z1998 39),Z5982,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z3028 124),Z6770,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4354 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u20 Z1430 20),(R (R Z5189 u56 56) u120 120),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2232,Z6156,Z2232,Z2232⟩,⟨Z3331,(R (R Z6935 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4660 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z5489,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2467 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3613,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R (R Z7295 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z982,(R Z4739 u76 76),Z982,Z982⟩,⟨Z1659,(R Z5537 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2512 113),Z6402,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R (R Z7453 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1161,(R (R Z4900 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u108 Z1859 108),(R (R Z5713 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2754 62),Z6590,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4134 u87 87),Z7652,(R Z377 u16 16)⟩,⟨Z1357,(R (R (R Z5053 u56 56) u76 76) u120 120),Z1357,Z1357⟩,⟨Z2071,Z6032,Z2071,Z2071⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6801,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z573,(R (R Z4454 u56 56) u120 120),Z573,Z573⟩,⟨(R u93 Z1489 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R Z6232 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3437,(R (R Z7053 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,Z7356,(R u1 Z38 1)⟩,⟨(R u20 Z1000 20),(R Z4770 u87 87),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6438,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z273,(R (R Z3958 u56 56) u120 120),(R (R Z7479 u16 16) u80 80),Z273⟩,⟨Z1215,(R Z4953 u76 76),Z1215,Z1215⟩,⟨Z1936,(R (R Z5785 u56 56) u120 120),Z1936,Z1936⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),(R Z6672 u64 64),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4206,Z7720,(R Z404 u80 80)⟩,⟨Z1388,(R (R (R Z5111 u56 56) u87 87) u120 120),Z1388,Z1388⟩,⟨Z2136,Z6084,Z2136,Z2136⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6831,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4538 u56 56) u120 120),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1505 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6284,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3506,Z7086,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R (R Z7412 u16 16) u80 80),Z88⟩,⟨(R Z1091 u87 87),(R Z4814 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1812 u103 103),Z5620,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6478,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z295,(R (R Z4034 u56 56) u120 120),(R Z7511 u64 64),Z295⟩,⟨(R u93 Z1281 93),(R (R (R (R Z4975 u56 56) u76 76) u87 87) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R u124 Z2987 124),Z6737,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z478,Z4251,Z7808,Z478⟩,⟨Z1411,(R (R Z5144 u56 56) u120 120),Z1411,Z1411⟩,⟨(R Z2210 u44 44),Z6126,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3296 124),Z6861,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z767,Z4604,Z767,Z767⟩,⟨(R u29 Z1556 29),Z5449,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3566,Z7185,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1133,Z4844,Z1133,Z1133⟩,⟨(R Z1840 u44 44),Z5662,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2626,Z6540,Z2626,Z2626⟩⟩,⟨⟨(R Z348 u103 103),(R Z4079 u76 76),Z7582,(R Z348 u103 103)⟩,⟨Z1328,(R Z5006 u76 76),Z1328,Z1328⟩,⟨(R u39 Z2002 39),Z5990,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z3032 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z518,(R Z4374 u87 87),Z518,Z518⟩,⟨(R u124 Z1452 124),(R Z5222 u87 87),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2270 108),(R (R Z6173 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3339,(R (R Z6940 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z908,(R (R Z4680 u56 56) u120 120),Z908,Z908⟩,⟨(R Z1628 u64 64),(R (R Z5499 u56 56) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2475,Z6354,Z2475,Z2475⟩,⟨Z3617,Z7238,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R (R Z7299 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R Z4746 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6410,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R Z7459 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1171,(R Z4910 u76 76),Z1171,Z1171⟩,⟨Z1863,Z5724,Z1863,Z1863⟩,⟨(R (R Z2782 u120 120) u126 126),Z6606,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z382,Z4151,Z7688,Z382⟩,⟨Z1362,Z5064,Z1362,Z1362⟩,⟨(R (R Z2079 u103 103) u120 120),Z6046,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6812,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4472,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1493 93),Z5263,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6238,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,(R (R Z7068 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R (R Z7398 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z1004 20),Z4774,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1759,Z5597,Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6450,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3983,(R (R Z7483 u16 16) u80 80),Z281⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z4960 u76 76),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R Z1945 u46 46),(R (R Z5807 u56 56) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u49 Z2907 49),(R Z6688 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4218,(R Z7740 u64 64),(R u65 Z434 65)⟩,⟨Z1393,Z5117,Z1393,Z1393⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6100 u64 64),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6838 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4563,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5422 u87 87),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2382,(R (R Z6296 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3528,Z7096,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R (R Z7418 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1107,(R Z4820 u87 87),Z1107,Z1107⟩,⟨(R Z1817 u103 103),Z5638,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6498,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z299,Z4047,Z7518,Z299⟩,⟨Z1304,(R Z4981 u76 76),Z1304,Z1304⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨Z3011,Z6754,Z3011,Z3011⟩⟩,⟨⟨Z495,Z4324,(R Z7845 u64 64),Z495⟩,⟨(R u20 Z1415 20),Z5159,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 Z2217 108),Z6134,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z6880 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4608 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2433 u103 103),(R (R Z6328 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3574,(R (R Z7191 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R (R Z7438 u16 16) u80 80),Z159⟩,⟨Z1142,Z4850,Z1142,Z1142⟩,⟨(R u108 Z1846 108),Z5675,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u124 Z2662 124),Z6552,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4088 u76 76),(R Z7587 u64 64),(R (R Z352 u87 87) u103 103)⟩,⟨Z1335,(R Z5015 u76 76),Z1335,Z1335⟩,⟨(R u39 Z2032 39),Z5998,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3043,(R (R Z6784 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z550,(R (R (R Z4405 u56 56) u87 87) u120 120),Z550,Z550⟩,⟨(R u29 Z1470 29),(R Z5229 u87 87),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6182,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3359,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4694 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5511 u87 87),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2493 49),Z6362,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3632,Z7244,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R u20 Z992 20),Z4753,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5558 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6418,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3879,(R (R Z7464 u16 16) u80 80),Z256⟩,⟨(R u20 Z1202 20),(R (R Z4923 u76 76) u87 87),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z1905 109),Z5738,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6614,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z389,Z4171,Z7697,Z389⟩,⟨Z1370,Z5089,Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z6062,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3100 124),Z6818,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4490,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6250,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,(R (R Z7072 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R (R Z7402 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z1008 20),Z4800,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1763,Z5603,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6458,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z4007,(R (R (R Z7488 u16 16) u64 64) u80 80),Z286⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z4966 u76 76) u87 87),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1951,(R (R Z5843 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u113 Z2939 113),(R Z6700 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4230,Z7770,(R u65 Z447 65)⟩,⟨Z1400,Z5129,Z1400,Z1400⟩,⟨(R u108 Z2166 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3237 u61 61),Z6846,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z722,(R (R Z4576 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1529 93),(R Z5430 u87 87),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3536,Z7147,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R (R Z7423 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1116,Z4826,Z1116,Z1116⟩,⟨Z1822,Z5646,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6512,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4062 u76 76),Z7554,(R u39 Z310 39)⟩,⟨Z1311,(R Z4991 u76 76),Z1311,Z1311⟩,⟨(R u39 Z1987 39),Z5974,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z3020 u60 60),(R (R Z6764 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z505,Z4342,Z505,Z505⟩,⟨(R u20 Z1421 20),Z5177,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u108 Z2222 108),Z6146,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3320,(R Z6900 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4651,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z5474,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z6334 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3591,(R (R Z7196 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z180,Z3847,(R (R (R Z7443 u16 16) u64 64) u80 80),Z180⟩,⟨Z1146,Z4871,Z1146,Z1146⟩,⟨Z1851,Z5693,Z1851,Z1851⟩,⟨(R u113 Z2714 113),(R Z6568 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,(R Z4099 u76 76),(R Z7622 u64 64),Z359⟩,⟨Z1345,(R Z5028 u76 76),Z1345,Z1345⟩,⟨(R u39 Z2039 39),Z6010,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z6789 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z557,Z4427,Z557,Z557⟩,⟨(R u29 Z1475 29),Z5236,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6192,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3393,(R Z6981 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z934,(R (R Z4718 u56 56) u120 120),Z934,Z934⟩,⟨Z1647,(R Z5521 u87 87),Z1647,Z1647⟩,⟨(R u49 Z2502 49),Z6378,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3642,Z7255,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,Z7266,(R u1 Z18 1)⟩,⟨Z954,(R Z4736 u76 76),Z954,Z954⟩,⟨(R Z1656 u80 80),(R (R (R Z5528 u56 56) u87 87) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2509 113),Z6388,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3854,(R (R Z7449 u16 16) u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨Z1155,(R (R Z4890 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1856,(R (R Z5704 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u62 Z2743 62),Z6584,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z369,(R Z4118 u76 76),(R Z7642 u64 64),Z369⟩,⟨Z1354,(R (R (R Z5043 u56 56) u76 76) u120 120),Z1354,Z1354⟩,⟨(R Z2056 u56 56),Z6024,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z3087 124),Z6795,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4451,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1486 93),Z5248,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6216,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3420,Z7022,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z7351,Z35⟩,⟨(R u20 Z997 20),Z4761,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1736,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6432,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z265,Z3884,(R (R Z7475 u16 16) u80 80),Z265⟩,⟨Z1209,(R (R (R Z4933 u56 56) u76 76) u120 120),Z1209,Z1209⟩,⟨Z1930,(R (R Z5770 u56 56) u120 120),Z1930,Z1930⟩,⟨(R (R Z2834 u103 103) u120 120),Z6660,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4188,(R Z7711 u64 64),(R Z400 u80 80)⟩,⟨Z1383,(R Z5102 u87 87),Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z6078,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6828 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z671,Z4510,Z671,Z671⟩,⟨(R u29 Z1502 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z6276,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,(R (R Z7080 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R (R Z7409 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R (R Z4809 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1785,(R (R Z5613 u56 56) u120 120),Z1785,Z1785⟩,⟨Z2575,Z6472,Z2575,Z2575⟩⟩,⟨⟨Z291,Z4027,(R Z7500 u64 64),Z291⟩,⟨(R u29 Z1266 29),(R (R Z4972 u76 76) u87 87),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1967,(R (R Z5865 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u62 Z2965 62),Z6734,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z471,(R (R Z4239 u56 56) u120 120),Z7787,Z471⟩,⟨Z1408,Z5139,Z1408,Z1408⟩,⟨Z2187,Z6120,Z2187,Z2187⟩,⟨Z3260,Z6854,Z3260,Z3260⟩⟩,⟨⟨(R Z747 u16 16),Z4598,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6312 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3553,(R (R Z7173 u16 16) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R (R Z7429 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1124,Z4837,Z1124,Z1124⟩,⟨Z1831,Z5657,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z6532 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z328,(R Z4071 u76 76),Z7572,Z328⟩,⟨Z1322,(R Z5002 u76 76),Z1322,Z1322⟩,⟨(R u39 Z1999 39),Z5984,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z3029 124),Z6771,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z510,(R (R Z4355 u56 56) u120 120),Z510,Z510⟩,⟨Z1440,Z5211,Z1440,Z1440⟩,⟨Z2235,Z6160,Z2235,Z2235⟩,⟨Z3333,(R (R Z6936 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4670,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2469,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2469,Z2469⟩,⟨Z3614,Z7204,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R (R Z7296 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4740 u76 76),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5538 u56 56) u87 87) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6404,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R (R Z7455 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1167,(R Z4906 u76 76),Z1167,Z1167⟩,⟨Z1860,Z5718,Z1860,Z1860⟩,⟨(R Z2757 u56 56),Z6592,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4136 u87 87),Z7654,(R Z378 u16 16)⟩,⟨Z1358,(R Z5059 u87 87),Z1358,Z1358⟩,⟨Z2074,Z6034,Z2074,Z2074⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z6805 u64 64),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z579,(R (R Z4455 u56 56) u120 120),Z579,Z579⟩,⟨(R u93 Z1490 93),Z5257,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R (R Z6233 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,Z7059,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z7362,(R u1 Z39 1)⟩,⟨(R u20 Z1001 20),Z4771,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1751,Z5589,Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z6440,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z275,(R Z3974 u76 76),(R (R Z7480 u16 16) u80 80),Z275⟩,⟨(R u20 Z1218 20),(R Z4954 u76 76),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1937,Z5796,Z1937,Z1937⟩,⟨(R u49 Z2895 49),Z6674,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4207,Z7733,(R Z405 u80 80)⟩,⟨Z1389,(R Z5114 u87 87),Z1389,Z1389⟩,⟨Z2146,Z6086,Z2146,Z2146⟩,⟨Z3211,Z6833,Z3211,Z3211⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4539 u56 56) u120 120),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u29 Z1506 29),(R Z5418 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R Z6292 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3510,Z7090,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R Z7413 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1095,(R Z4815 u87 87),Z1095,Z1095⟩,⟨(R Z1813 u103 103),(R (R Z5621 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z6480,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z296,(R (R Z4035 u56 56) u120 120),Z7513,Z296⟩,⟨(R u93 Z1286 93),(R (R Z4978 u76 76) u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z5956,Z1972,Z1972⟩,⟨(R u124 Z2988 124),Z6744,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z483,(R Z4314 u87 87),(R Z7811 u64 64),Z483⟩,⟨Z1412,Z5150,Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z6128,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3297 124),(R Z6862 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4605 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3569,(R (R Z7188 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,Z3816,(R (R Z7434 u16 16) u80 80),Z139⟩,⟨Z1134,(R (R Z4845 u56 56) u120 120),Z1134,Z1134⟩,⟨(R Z1842 u44 44),Z5666,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2628,Z6546,Z2628,Z2628⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R Z4083 u76 76),Z7583,(R (R Z349 u87 87) u103 103)⟩,⟨Z1329,(R Z5007 u76 76),Z1329,Z1329⟩,⟨(R u39 Z2003 39),Z5992,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z3034 124),(R (R Z6781 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z519,(R Z4382 u87 87),Z519,Z519⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5224 u87 87),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6174 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3340,(R (R Z6941 u16 16) u80 80),Z3340,Z3340⟩⟩,⟨⟨Z926,Z4690,Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5505 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u108 Z2478 108),Z6356,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3618,Z7239,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R (R Z7301 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z988 u87 87),(R (R (R Z4747 u56 56) u76 76) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5552 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6412,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3876,(R (R (R Z7460 u16 16) u64 64) u80 80),Z244⟩,⟨Z1172,(R Z4911 u76 76),Z1172,Z1172⟩,⟨(R u108 Z1864 108),Z5732,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2783 u120 120),Z6608,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z383,Z4155,Z7689,Z383⟩,⟨Z1365,Z5066,Z1365,Z1365⟩,⟨(R (R Z2080 u103 103) u120 120),Z6050,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3096 124),Z6813,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4479,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1494 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,(R (R Z7069 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R (R Z7399 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u20 Z1005 20),Z4777,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1760,Z5599,Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6452,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,(R Z3993 u87 87),(R (R Z7484 u16 16) u80 80),Z282⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z4961 u76 76),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R Z1946 u46 46),(R (R Z5813 u56 56) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2927 113),Z6690,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4219,Z7742,(R u65 Z440 65)⟩,⟨Z1394,Z5121,Z1394,Z1394⟩,⟨(R (R Z2159 u44 44) u46 46),Z6102,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6839,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4567,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5425 u87 87),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2383 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3530,Z7107,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R (R Z7419 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1108,(R Z4821 u87 87),Z1108,Z1108⟩,⟨Z1818,(R (R Z5639 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6500,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,(R Z4050 u76 76),(R Z7521 u64 64),Z300⟩,⟨Z1307,(R Z4985 u76 76),Z1307,Z1307⟩,⟨Z1976,Z5968,Z1976,Z1976⟩,⟨Z3015,Z6755,Z3015,Z3015⟩⟩,⟨⟨Z502,Z4326,Z502,Z502⟩,⟨Z1416,(R (R Z5161 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u108 Z2218 108),Z6136,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3317,(R (R Z6886 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z776,Z4618,Z776,Z776⟩,⟨(R u29 Z1567 29),Z5463,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R (R Z6329 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3575,(R (R Z7192 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3842,(R (R Z7439 u16 16) u80 80),(R u20 Z160 20)⟩,⟨Z1143,Z4852,Z1143,Z1143⟩,⟨Z1848,(R (R Z5676 u56 56) u120 120),Z1848,Z1848⟩,⟨(R (R Z2677 u84 84) u120 120),Z6554,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z353,(R Z4094 u76 76),Z7607,Z353⟩,⟨Z1336,(R (R (R Z5017 u56 56) u76 76) u120 120),Z1336,Z1336⟩,⟨(R u39 Z2034 39),Z6000,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3044,(R (R Z6785 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z551,(R (R (R Z4406 u56 56) u87 87) u120 120),Z551,Z551⟩,⟨(R u29 Z1471 29),(R Z5230 u87 87),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2279 108),Z6184,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3373,Z6954,Z3373,Z3373⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4695 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1637,(R Z5512 u87 87),Z1637,Z1637⟩,⟨(R u49 Z2496 49),Z6364,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3633,Z7248,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3691,Z7327,(R u65 Z30 65)⟩,⟨(R u20 Z993 20),(R Z4754 u87 87),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1712,(R Z5567 u87 87),Z1712,Z1712⟩,⟨Z2522,Z6420,Z2522,Z2522⟩⟩,⟨⟨Z261,Z3880,(R (R Z7465 u16 16) u80 80),Z261⟩,⟨Z1203,(R Z4924 u76 76),Z1203,Z1203⟩,⟨(R u109 Z1906 109),(R (R Z5739 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6616,Z2787,Z2787⟩⟩,⟨⟨Z391,(R (R Z4174 u56 56) u120 120),Z7699,Z391⟩,⟨Z1375,Z5093,Z1375,Z1375⟩,⟨(R u45 Z2095 45),Z6064,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6819,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4491,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z5279,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z6256,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,(R (R Z7074 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R (R Z7403 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z1009 20),Z4801,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1765,(R (R Z5604 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6460,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,Z4016,Z7489,Z287⟩,⟨Z1254,(R (R Z4967 u76 76) u87 87),Z1254,Z1254⟩,⟨Z1954,Z5846,Z1954,Z1954⟩,⟨Z2942,(R Z6708 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z455,Z4231,Z7774,Z455⟩,⟨Z1402,Z5131,Z1402,Z1402⟩,⟨(R u108 Z2175 108),(R (R Z6112 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3242,(R Z6847 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z724,Z4587,Z724,Z724⟩,⟨(R u93 Z1531 93),Z5431,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6306 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3538,(R Z7151 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R (R Z7424 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1117,Z4827,Z1117,Z1117⟩,⟨Z1824,(R (R Z5649 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z6516,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 Z316 39),(R Z4063 u76 76),(R Z7556 u64 64),(R u39 Z316 39)⟩,⟨Z1315,(R Z4996 u76 76),Z1315,Z1315⟩,⟨(R u39 Z1989 39),Z5976,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z3021 u60 60),Z6766,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z506 u76 76),Z4346,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1424 20),(R (R Z5179 u56 56) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u108 Z2223 108),Z6148,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3325,(R (R Z6932 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4654,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),Z5475,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6336 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3594,(R (R Z7197 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3848,(R (R Z7444 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1147,(R (R Z4872 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u108 Z1852 108),(R (R Z5694 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2719 113),Z6570,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,(R Z4104 u76 76),(R Z7629 u64 64),Z360⟩,⟨Z1347,(R Z5036 u76 76),Z1347,Z1347⟩,⟨Z2041,Z6012,Z2041,Z2041⟩,⟨(R u124 Z3083 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4434,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),Z5238,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6198,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3394,Z6987,Z3394,Z3394⟩⟩,⟨⟨Z936,(R (R Z4719 u56 56) u120 120),Z936,Z936⟩,⟨Z1650,(R Z5523 u87 87),Z1650,Z1650⟩,⟨(R u49 Z2505 49),Z6380,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3644,(R Z7256 u64 64),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z7287,(R u65 Z19 65)⟩,⟨Z955,(R (R Z4737 u76 76) u87 87),Z955,Z955⟩,⟨(R Z1657 u80 80),(R Z5531 u87 87),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2510 113),Z6392,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3856,(R (R Z7451 u16 16) u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨Z1158,(R (R Z4894 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1857,Z5708,Z1857,Z1857⟩,⟨(R u62 Z2751 62),Z6586,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z372,(R Z4119 u76 76),Z7643,Z372⟩,⟨Z1355,(R (R (R Z5047 u56 56) u76 76) u120 120),Z1355,Z1355⟩,⟨Z2067,(R Z6028 u64 64),Z2067,Z2067⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6797,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z567,Z4452,Z567,Z567⟩,⟨(R u93 Z1487 93),Z5249,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2308 45),Z6218,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3433,Z7027,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,Z7353,(R u1 Z36 1)⟩,⟨(R u20 Z998 20),(R (R Z4764 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1737,(R Z5580 u87 87),Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6434,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3885,(R (R Z7477 u16 16) u80 80),Z267⟩,⟨(R u20 Z1212 20),(R Z4936 u76 76),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1931,(R (R Z5775 u56 56) u120 120),Z1931,Z1931⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z6664,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4196,Z7718,(R Z401 u80 80)⟩,⟨Z1384,(R Z5103 u87 87),Z1384,Z1384⟩,⟨(R u109 Z2122 109),Z6080,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6829,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4515,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1503 29),Z5302,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z6278,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z4812,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z5616,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6474,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z293,Z4031,Z7501,Z293⟩,⟨(R u29 Z1267 29),(R (R Z4973 u76 76) u87 87),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1968,(R (R Z5894 u16 16) u80 80),Z1968,Z1968⟩,⟨(R Z2970 u60 60),Z6735,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z472,(R (R Z4240 u56 56) u120 120),Z7803,Z472⟩,⟨Z1409,Z5141,Z1409,Z1409⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨Z3261,(R Z6855 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z748 u16 16),Z4599,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3563,Z7179,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R (R Z7430 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1125,Z4838,Z1125,Z1125⟩,⟨Z1834,Z5658,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6534,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,(R Z4074 u76 76),(R Z7577 u64 64),Z331⟩,⟨Z1323,(R Z5003 u76 76),Z1323,Z1323⟩,⟨(R u39 Z2000 39),Z5986,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 Z3030 124),Z6773,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4356 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u124 Z1443 124),Z5216,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2241,Z6164,Z2241,Z2241⟩,⟨Z3335,(R (R Z6937 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z883,Z4676,Z883,Z883⟩,⟨Z1606,Z5493,Z1606,Z1606⟩,⟨(R u108 Z2472 108),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3615,Z7216,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R (R Z7297 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4742 u76 76),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5541 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6406,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R (R Z7456 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1169,(R (R Z4907 u76 76) u87 87),Z1169,Z1169⟩,⟨(R u108 Z1861 108),Z5719,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2779,Z6596,Z2779,Z2779⟩⟩,⟨⟨(R Z379 u16 16),Z4137,Z7662,(R Z379 u16 16)⟩,⟨Z1359,Z5061,Z1359,Z1359⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6042 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3093 124),Z6806,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4456 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1491 93),Z5259,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3452,Z7064,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7371,(R u1 Z42 1)⟩,⟨(R u20 Z1002 20),Z4772,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1755,Z5593,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6444,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,(R Z3975 u76 76),(R (R Z7481 u16 16) u80 80),Z276⟩,⟨Z1241,(R Z4957 u76 76),Z1241,Z1241⟩,⟨Z1940,(R (R Z5798 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u49 Z2901 49),Z6676,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4211,Z7735,(R u1 Z414 1)⟩,⟨Z1390,Z5115,Z1390,Z1390⟩,⟨Z2156,Z6088,Z2156,Z2156⟩,⟨Z3228,Z6834,Z3228,Z3228⟩⟩,⟨⟨Z714,(R (R Z4540 u56 56) u120 120),Z714,Z714⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5419 u87 87),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2362 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3512,Z7091,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7415 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1102,(R Z4816 u87 87),Z1102,Z1102⟩,⟨(R Z1814 u103 103),Z5632,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),(R Z6492 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z297,(R (R Z4036 u56 56) u120 120),Z7516,Z297⟩,⟨(R u93 Z1287 93),(R Z4979 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨(R Z2997 u126 126),Z6748,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z491,(R Z4316 u87 87),(R Z7814 u64 64),Z491⟩,⟨Z1413,(R (R Z5153 u56 56) u120 120),Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z6130,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3300,Z6869,Z3300,Z3300⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4606 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z5453,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3570,(R (R Z7189 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R (R Z7435 u16 16) u80 80),Z141⟩,⟨Z1135,Z4848,Z1135,Z1135⟩,⟨(R Z1844 u44 44),(R (R Z5668 u56 56) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u20 Z2644 20),Z6548,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R Z4086 u76 76),Z7584,(R (R Z350 u87 87) u103 103)⟩,⟨Z1330,(R (R (R Z5008 u56 56) u76 76) u120 120),Z1330,Z1330⟩,⟨Z2030,Z5994,Z2030,Z2030⟩,⟨(R u124 Z3035 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z522,(R Z4386 u87 87),Z522,Z522⟩,⟨(R u29 Z1468 29),(R Z5225 u87 87),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2273 108),(R (R Z6176 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3351,(R (R Z6942 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z927,Z4691,Z927,Z927⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5509 u87 87),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2485 u80 80),Z6358,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3619,Z7240,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R (R Z7302 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u20 Z990 20),(R Z4750 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5553 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6414,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3877,(R (R Z7462 u16 16) u80 80),Z247⟩,⟨Z1173,(R Z4915 u76 76),Z1173,Z1173⟩,⟨Z1867,(R (R Z5734 u56 56) u120 120),Z1867,Z1867⟩,⟨(R (R Z2784 u120 120) u126 126),Z6610,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z385,Z4162,Z7691,Z385⟩,⟨Z1368,Z5067,Z1368,Z1368⟩,⟨(R (R Z2081 u103 103) u120 120),Z6052,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6814,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4486,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1495 93),Z5268,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6246,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,(R (R Z7070 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R (R Z7400 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u20 Z1006 20),(R (R Z4780 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1761,Z5601,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6454,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z284,Z3997,(R (R (R Z7485 u16 16) u64 64) u80 80),Z284⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z4962 u56 56) u76 76) u120 120),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z1948 u46 46),(R (R Z5839 u56 56) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4226,Z7746,(R u65 Z441 65)⟩,⟨Z1395,(R (R Z5123 u56 56) u120 120),Z1395,Z1395⟩,⟨(R (R Z2162 u44 44) u46 46),Z6106,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6840,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4573 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5426 u87 87),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6300 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3531,Z7112,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z113,Z3767,(R (R Z7421 u16 16) u80 80),Z113⟩,⟨Z1111,(R (R (R Z4822 u56 56) u87 87) u120 120),Z1111,Z1111⟩,⟨Z1819,Z5642,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6502,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,(R Z4051 u76 76),Z7533,Z308⟩,⟨Z1309,(R (R (R Z4987 u56 56) u76 76) u120 120),Z1309,Z1309⟩,⟨(R u39 Z1983 39),(R (R Z5970 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z3018,Z6756,Z3018,Z3018⟩⟩,⟨⟨Z503,Z4334,Z503,Z503⟩,⟨(R u20 Z1418 20),Z5172,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 Z2219 108),Z6138,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4619,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5464,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z6330 u16 16) u80 80),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3577,(R (R Z7193 u16 16) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3843,(R (R Z7440 u16 16) u80 80),(R u20 Z161 20)⟩,⟨Z1144,(R (R Z4855 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u108 Z1849 108),Z5687,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2682 49),Z6556,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,(R Z4095 u76 76),Z7618,Z356⟩,⟨Z1341,(R Z5022 u76 76),Z1341,Z1341⟩,⟨(R u39 Z2035 39),Z6006,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3051,(R (R Z6787 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z555,(R (R (R Z4408 u56 56) u87 87) u120 120),Z555,Z555⟩,⟨(R u29 Z1473 29),(R (R (R Z5231 u56 56) u87 87) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6186,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3375,Z6963,Z3375,Z3375⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4696 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1641,(R Z5516 u87 87),Z1641,Z1641⟩,⟨(R u49 Z2497 49),Z6366,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3635,Z7249,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3697,(R Z7331 u64 64),(R u65 Z31 65)⟩,⟨(R u20 Z994 20),Z4755,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1723,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z6426,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z262,Z3881,(R (R Z7466 u16 16) u80 80),Z262⟩,⟨Z1204,(R Z4927 u76 76),Z1204,Z1204⟩,⟨(R Z1920 u103 103),(R (R Z5743 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u39 Z2801 39),Z6654,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z392,(R (R Z4175 u56 56) u120 120),Z7701,Z392⟩,⟨Z1380,Z5095,Z1380,Z1380⟩,⟨Z2107,Z6066,Z2107,Z2107⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6820,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4492,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6258,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,(R (R Z7076 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R (R Z7405 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z1010 20),Z4802,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u39 Z1770 39),Z5607,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),Z6462,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z4022,Z7490,Z288⟩,⟨(R u29 Z1255 29),(R (R Z4968 u76 76) u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,(R (R Z5849 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2946,(R (R Z6716 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z459,Z4232,(R Z7775 u64 64),Z459⟩,⟨Z1403,Z5132,Z1403,Z1403⟩,⟨(R u108 Z2176 108),Z6114,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3246,Z6848,Z3246,Z3246⟩⟩,⟨⟨Z741,Z4594,Z741,Z741⟩,⟨(R u93 Z1532 93),Z5432,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3540,Z7158,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R (R Z7425 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1119,Z4831,Z1119,Z1119⟩,⟨Z1825,Z5653,Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z6518,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4064 u76 76),(R Z7563 u64 64),(R u39 Z319 39)⟩,⟨Z1316,(R Z4997 u76 76),Z1316,Z1316⟩,⟨(R u39 Z1990 39),Z5978,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z3023 u60 60),Z6768,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z507 u76 76),Z4351,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1425,Z5182,Z1425,Z1425⟩,⟨(R u108 Z2224 108),Z6152,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3326,(R (R Z6933 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4656,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z6338 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3595,(R (R Z7198 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3849,(R (R Z7445 u16 16) u80 80),(R Z189 u76 76)⟩,⟨Z1151,Z4884,Z1151,Z1151⟩,⟨(R u108 Z1853 108),Z5697,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2720 113),Z6572,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,(R (R (R Z4106 u56 56) u76 76) u120 120),Z7634,Z363⟩,⟨Z1348,(R (R (R Z5038 u56 56) u76 76) u120 120),Z1348,Z1348⟩,⟨Z2043,Z6014,Z2043,Z2043⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4442,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5242,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2302 45),Z6200,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3395,Z7011,Z3395,Z3395⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4720 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1653 u80 80),(R Z5525 u87 87),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2506 113),Z6382,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3649,Z7257,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33302 ok33302)
