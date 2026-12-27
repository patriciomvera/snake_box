import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530458210348) (lf 57349) (lf 57349)) (node (lf 12148170899) (lf 9150404810258172526636) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164759) (lf 1130538756467507222) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956299961) (lf 738671709728833556) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1006739467) (lf 139649252048936) (lf 1006739467) (lf 1006739467)) (node (lf 516157) (lf 1080976074177347656) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 107764488822852) (lf 15101321375) (lf 15101321375)) (node (lf 9482770506747171569856) (lf 891802890870767652) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 819742003734659206) (lf 139651399532616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575609) (lf 1130480481410842632) (lf 12953575609) (lf 12953575609)) (node (lf 13282196222757367775272) (lf 1130537662727225452) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3227973) (lf 17180721190) (lf 3227973) (lf 3227973))) (node (node (lf 57727112241161) (lf 8265105202209998159902) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490503876) (lf 666610811988508686) (lf 13490503876) (lf 13490503876)) (node (lf 9224480056519836713138) (lf 76972793577484) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))) (node (node (node (lf 1335443) (lf 98966985932852) (lf 1335443) (lf 1335443)) (node (lf 134702322573461) (lf 819750795330633774) (lf 134702322573461) (lf 134702322573461)) (node (lf 794709) (lf 1130533259848810532) (lf 794709) (lf 794709)) (node (lf 2056427) (lf 891813891221798932) (lf 2056427) (lf 2056427))) (node (node (lf 43433863667727) (lf 105564793733166) (lf 43433863667727) (lf 43433863667727)) (node (lf 2056371) (lf 1117004865827618892) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 1107975676205858852) (lf 3293449) (lf 3293449))) (node (node (lf 10551816850382935736334) (lf 15033172052) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1613893) (lf 1130511267736879112) (lf 1613893) (lf 1613893)) (node (lf 132507057873069) (lf 630578721601978376) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244369) (lf 1062958370958917680) (lf 3244369) (lf 3244369))) (node (node (lf 7181033515) (lf 1080959579355201576) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 137998239596558) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028021) (lf 666610813397794830) (lf 139104933028021) (lf 139104933028021)) (lf 1335374))) (node (node (node (lf 13221568645) (lf 139646433083459) (lf 13221568645) (lf 13221568645)) (node (lf 65424633258023) (lf 131953072963630) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 10402529318) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 738672805482364950) (lf 2089087) (lf 2089087))) (node (node (lf 1155209) (lf 123157382692916) (lf 1155209) (lf 1155209)) (node (lf 16980091061) (lf 131955757334606) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 108862053875782) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 9076689887159191650340) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 17047617662) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 140754333794312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007368015970476) (lf 1062924286098194440) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195235) (lf 107764488405060) (lf 3195235) (lf 3195235))) (node (node (lf 130304812884133) (lf 8265042157312772997160) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784527) (lf 138001058529300) (lf 52232238784527) (lf 52232238784527)) (node (lf 69826975031351) (lf 8781388847497343172622) (lf 69826975031351) (lf 69826975031351)) (lf 17046683715))) (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (node (lf 1107989974287310998) (lf 8265105215404137693238) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 15101305037) (lf 107762541953072) (lf 15101305037) (lf 15101305037)) (node (lf 141304358969537) (lf 140747555078166) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 98966046916740) (lf 12885540928) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575583) (lf 1144052852273938516) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 138004682096720) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 6979715110) (lf 3359031) (lf 3359031))) (node (node (lf 8412490009117514285188) (lf 7896017198347805163550) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 891797947766325260) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144046262788374758) (lf 74773770665992) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3309941) (lf 1107993268392362052) (lf 3309941) (lf 3309941))) (node (node (lf 61026049777679) (lf 1080981569588084776) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 1130493676490096662) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323383) (lf 78072305549326) (lf 140204310323383) (lf 140204310323383)) (lf 92369916117032)))) (node (node (node (node (lf 548871) (lf 1144008874291871788) (lf 548871) (lf 548871)) (node (lf 16308920467) (lf 1080973873275011116) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951430) (lf 137999715450916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 81370840088596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1155085) (lf 105564659515436) (lf 1155085) (lf 1155085)) (node (lf 94905178124558540946620442) (lf 1008916274136907848) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843297) (lf 16845832272) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1071946878649942052) (lf 3162371) (lf 3162371))) (node (node (lf 963870386419851398) (lf 16107798604) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 141300197728441) (lf 1130484879457419272) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040960235) (lf 1108016360619688046) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 12348686384) (lf 3211591) (lf 3211591))) (node (node (lf 57727649128457) (lf 1117024659587399710) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490503816) (lf 85221680922638) (lf 13490503816) (lf 13490503816)) (node (lf 68727597867093) (lf 76972793659404) (lf 68727597867093) (lf 68727597867093)) (lf 11275624488))) (node (node (node (lf 1409359877) (lf 1135006073083625524) (lf 1409359877) (lf 1409359877)) (node (lf 101716973625493) (lf 1080969475362652206) (lf 101716973625493) (lf 101716973625493)) (node (lf 991329) (lf 1107975678689460260) (lf 991329) (lf 991329)) (node (lf 14020088513050675216444) (lf 7305793440084505690132) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9961593105864873598982) (lf 11677630510) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9224227824150015983770) (lf 1135019264605585484) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 138001863475268) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 101166076461092) (lf 3162383) (lf 3162383))) (node (node (lf 10671546511) (lf 17046683732) (lf 10671546511) (lf 10671546511)) (node (lf 97926681115941660810297348) (lf 137997836746760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091621) (lf 5534689829625983565832) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359067) (lf 129749620490288) (lf 3359067) (lf 3359067))) (node (node (lf 11745452171) (lf 7896017203845363302440) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 1130538755930636302) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298276040563618513076) (lf 6051207674188580175886) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 14362632278))) (node (node (node (lf 11074183301) (lf 1144050655733727352) (lf 11074183301) (lf 11074183301)) (node (lf 11437260579116744491030) (lf 1080987067548958766) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056403) (lf 129752774836262) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 738672809240461334) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 139654083887182) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 1107975676206120996) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 6346436652957855711262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007083520135) (lf 1130484879725854732) (lf 127007083520135) (lf 127007083520135)) (node (lf 69826438324303) (lf 74773770403848) (lf 69826438324303) (lf 69826438324303)) (node (lf 3228009) (lf 135252279214160) (lf 3228009) (lf 3228009))) (node (node (lf 1062944631225090188) (lf 9371846801737359360040) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 891797948303196180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905775538391) (lf 78068547108878) (lf 136905775538391) (lf 136905775538391)) (lf 810737553727979550))) (node (node (node (lf 10134610055) (lf 139648580960286) (lf 10134610055) (lf 10134610055)) (node (lf 136901614297269) (lf 918839882737614912) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 10402529328) (lf 1826911) (lf 1826911)) (node (lf 141304224751857) (lf 882787997316579350) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 3691241495) (lf 16107700288) (lf 3691241495) (lf 3691241495)) (node (lf 17114325175) (lf 1144046261780856928) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 17181925456) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 17180262438) (lf 3391803) (lf 3391803))) (node (node (lf 30239321546759) (lf 9371765731446508404766) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729259986953) (lf 85221547245580) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144046262788341934) (lf 6051171644292049518604) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3342711) (lf 1107994367903793222) (lf 3342711) (lf 3342711))) (node (node (lf 130854635823274) (lf 1135039058768003112) (lf 130854635823274) (lf 130854635823274)) (node (lf 7852433477) (lf 137998776008726) (lf 7852433477) (lf 7852433477)) (node (lf 9372063017957968363702) (lf 675621310516346900) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1134999476013858856)))) (node (node (node (node (lf 1138821) (lf 918841538044854318) (lf 1138821) (lf 1138821)) (node (lf 64324987297813) (lf 9371864818334892130348) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 138001058660388) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 81369229557780) (lf 2056315) (lf 2056315))) (node (node (lf 13758472331) (lf 117659287601196) (lf 13758472331) (lf 13758472331)) (node (lf 1548443) (lf 1144024264971288648) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 138004682702958) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 101166076002340) (lf 3318163) (lf 3318163))) (node (node (lf 172041) (lf 688206) (lf 172041) (lf 172041)) (node (lf 565315) (lf 1130493675550572552) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 1108019659154571380) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 17181376560) (lf 3342663) (lf 3342663))) (node (node (lf 11342741640) (lf 7379472340983537303592) (lf 11342741640) (lf 11342741640)) (node (lf 15772262603) (lf 138001058480142) (lf 15772262603) (lf 15772262603)) (node (lf 68727329169461) (lf 882782498147827724) (lf 68727329169461) (lf 68727329169461)) (lf 12080930868))) (node (node (node (lf 2483134469) (lf 1135012670153392192) (lf 2483134469) (lf 2483134469)) (node (lf 134702322458773) (lf 9150485876150976970798) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 10402267174) (lf 614427) (lf 614427)) (node (lf 141304224719069) (lf 9002902902068126203924) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745222791) (lf 136351119769646) (lf 11745222791) (lf 11745222791)) (node (lf 8389140541) (lf 1135039061183922252) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 1098986071620747332) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 7305793448880598712356) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140077751713934) (lf 138552827412566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026932878649893058) (lf 1130533257969762312) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104396091565) (lf 828752500516749320) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539291) (lf 130849266532400) (lf 3539291) (lf 3539291))) (node (node (lf 33538393350181) (lf 1080963977401778216) (lf 33538393350181) (lf 33538393350181)) (node (lf 990904631520952460) (lf 137998641709076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135043461982748852) (lf 738668406764765198) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 15033172035))) (node (node (node (lf 1006706695) (lf 98966650126366) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669491) (lf 963869282075787316) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956932425629850) (lf 134150821412902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 891795194289373206) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 131955757334612) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 140748495061028) (lf 3326247) (lf 3326247))) (node (node (lf 99517145063557) (lf 1080956280149180446) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 85221546704908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503584176538450182190) (lf 101164197412872) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3195245) (lf 135252279214184) (lf 3195245) (lf 3195245))) (node (node (lf 1433647) (lf 131952670261288) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292552) (lf 85222084116500) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140204444672183) (lf 78072305287182) (lf 140204444672183) (lf 140204444672183)) (lf 774711505823563816))) (node (node (node (lf 1122313) (lf 112161460944936) (lf 1122313) (lf 1122313)) (node (lf 106115288703145) (lf 1116998268757901376) (lf 106115288703145) (lf 106115288703145)) (node (lf 6376054863) (lf 129752774836272) (lf 6376054863) (lf 6376054863)) (node (lf 141304224686273) (lf 82470352060438) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 47832447049751) (lf 112163608428616) (lf 47832447049751) (lf 47832447049751)) (node (lf 9371810785588483047582) (lf 16844718107) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577847527) (lf 138004682096744) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 107757508788262) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120682653817520134) (lf 918821191039942686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 1071941932861472780) (lf 7047028805) (lf 7047028805)) (node (lf 140753663541484) (lf 738667307253137420) (lf 140753663541484) (lf 140753663541484)) (node (lf 3375485) (lf 135247849914448) (lf 3375485) (lf 3375485))) (node (node (lf 26941189365801) (lf 9372080988917983051816) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 1130512368188047382) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 675621313334919188) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 810742501865848876)))) (node (node (node (node (lf 1204359) (lf 1116988376039227438) (lf 1204359) (lf 1204359)) (node (lf 101716973740197) (lf 1080987067414741036) (lf 101716973740197) (lf 101716973740197)) (node (lf 794711) (lf 1130512369127571492) (lf 794711) (lf 794711)) (node (lf 1007723) (lf 1098959680723877908) (lf 1007723) (lf 1007723))) (node (node (lf 112711552835717) (lf 138550008840236) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564827) (lf 9372062992111659581512) (lf 1564827) (lf 1564827)) (node (lf 942183) (lf 138005219573878) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 90166933192740) (lf 3547567) (lf 3547567))) (node (node (lf 1302683) (lf 16643981390) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 137997836484616) (lf 1614019) (lf 1614019)) (node (lf 68726792233005) (lf 140753998405750) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408207) (lf 1071964470836232240) (lf 3408207) (lf 3408207))) (node (node (lf 1400875) (lf 7379481348182792060968) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1130512367651176462) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028083) (lf 1062926485121794060) (lf 139104933028083) (lf 139104933028083)) (lf 12886237248))) (node (node (node (lf 4630814725) (lf 109962102161480) (lf 4630814725) (lf 4630814725)) (node (lf 9002839869819446395028) (lf 9150503890549486485550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 107762541953062) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 140747421319188) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 783713206178758790) (lf 109963242962996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953559221) (lf 9372081008709192351820) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 140750642962500) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 891802891542118436) (lf 3473695) (lf 3473695))) (node (node (lf 15033958558) (lf 138553498501216) (lf 15033958558) (lf 15033958558)) (node (lf 1026932878448541828) (lf 1130537656016338952) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497500845) (lf 1153011673687425032) (lf 130307497500845) (lf 130307497500845)) (node (lf 3490145) (lf 140753461166128) (lf 3490145) (lf 3490145))) (node (node (lf 59926672416781) (lf 7527172394363048755240) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 137998641790996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69827109511223) (lf 7305649321597894688782) (lf 69827109511223) (lf 69827109511223)) (lf 16643981379))) (node (node (node (lf 2617368583) (lf 112160789856286) (lf 2617368583) (lf 2617368583)) (node (lf 855785096552530070) (lf 900819986669961270) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8389402717) (lf 17181138982) (lf 8389402717) (lf 8389402717)) (node (lf 141304359002337) (lf 891795194289455126) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 98966046916740) (lf 138550679928886) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341871) (lf 136355548954708) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 16845176912) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 12348424230) (lf 3244337) (lf 3244337))) (node (node (lf 125906229502117) (lf 7084333437505344225310) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 101165472776204) (lf 4899528773) (lf 4899528773)) (node (lf 132507192058031) (lf 882780299124572168) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342703) (lf 891820483728162884) (lf 3342703) (lf 3342703))) (node (node (lf 61026184060967) (lf 131952670310440) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 1130534358286712852) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 1071957875914293262) (lf 140204310421719) (lf 140204310421719)) (lf 819747502097350696))) (node (node (node (lf 11342520453) (lf 123156577386536) (lf 11342520453) (lf 11342520453)) (node (lf 864792845495992488) (lf 1117024661869101120) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6375989279) (lf 138005084799024) (lf 6375989279) (lf 6375989279)) (node (lf 141303956119745) (lf 9076861016248450646038) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 100615985488007) (lf 123158724870216) (lf 100615985488007) (lf 100615985488007)) (node (lf 175926223028284) (lf 138005084799003) (lf 175926223028284) (lf 175926223028284)) (node (lf 13282196222757368004680) (lf 138005219033192) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522881) (lf 6979977254) (lf 3522881) (lf 3522881))) (node (node (lf 22542605918217) (lf 1134993975838097438) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416009) (lf 1107970729880502284) (lf 5436416009) (lf 5436416009)) (node (lf 7986913395) (lf 738667310071709708) (lf 7986913395) (lf 7986913395)) (node (lf 3539325) (lf 9076897092324469669996) (lf 3539325) (lf 3539325))) (node (node (lf 1369121227842879528) (lf 8264925065921484406828) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 65427317907527) (lf 1062934734277804054) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147497) (lf 738671705970737172) (lf 8121147497) (lf 8121147497)) (lf 918828892922937388))))) (node (node (node (node (node (lf 90117) (lf 131952939393068) (lf 90117) (lf 90117)) (node (lf 16308936883) (lf 8265006130714777223212) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 140747891458070) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956283577) (lf 1153011674492731412) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9597722763) (lf 95669054717996) (lf 9597722763) (lf 9597722763)) (node (lf 499763) (lf 1117002666804363336) (lf 499763) (lf 499763)) (node (lf 17114587351) (lf 138001864130628) (lf 17114587351) (lf 17114587351)) (node (lf 9482770506746634698944) (lf 90165322498084) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 963857191810515078) (lf 13690847308) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 141300197744825) (lf 698136016694919176) (lf 141300197744825) (lf 141300197744825)) (node (lf 13282196222757233557544) (lf 140754334613612) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293509) (lf 1108015258624950310) (lf 3293509) (lf 3293509))) (node (node (lf 26940786647049) (lf 1080981568916996126) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514207752328) (lf 698140415144149006) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007157) (lf 101164465389580) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 1008905283517022260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447589) (lf 7896026214343152943150) (lf 103916265447589) (lf 103916265447589)) (node (lf 696393) (lf 1130534359360454692) (lf 696393) (lf 696393)) (node (lf 2072701) (lf 101165002522644) (lf 2072701) (lf 2072701))) (node (node (lf 9961448981879698046982) (lf 109962840309806) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1400987) (lf 1144026463994495052) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 107762542051396) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 140748494602276) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399830) (lf 1966164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943860034904130) (lf 891797947497889800) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139104127639757) (lf 6051171642093026263048) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293521) (lf 1071965570347876400) (lf 3293521) (lf 3293521))) (node (node (lf 11745468587) (lf 9371729708147047514152) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 1062934733740933134) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905641205941) (lf 828743704826249230) (lf 136905641205941) (lf 136905641205941)) (lf 639043))) (node (node (node (lf 10000375941) (lf 136350381572180) (lf 10000375941) (lf 10000375941)) (node (lf 65424633258007) (lf 1116988373153251374) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056415) (lf 16844980262) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902398014) (lf 828752501456273430) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9530605704) (lf 16107601972) (lf 9530605704) (lf 9530605704)) (node (lf 16980091053) (lf 131956428505166) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 138001997692998) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 90166933454884) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 698136016963354636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298226494919463764140) (lf 1098953083654029320) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342691) (lf 140750643200068) (lf 3342691) (lf 3342691))) (node (node (lf 130303739076749) (lf 1080973873006575656) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 882790749048438804) (lf 61028331806735) (lf 61028331806735)) (node (lf 113039213253971786519593014) (lf 9002749776382260445198) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 756694358199435294))) (node (node (node (lf 9597689991) (lf 16107421726) (lf 9597689991) (lf 9597689991)) (node (lf 1107989974220161174) (lf 1080981570527608886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980386013) (lf 138001863180336) (lf 16980386013) (lf 16980386013)) (node (lf 141304358904033) (lf 882806692101259286) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12080816260) (lf 12885590080) (lf 12080816260) (lf 12080816260)) (node (lf 17114341567) (lf 1117024663345496150) (lf 17114341567) (lf 17114341567)) (node (lf 7047274567) (lf 138005084799056) (lf 7047274567) (lf 7047274567)) (node (lf 3408183) (lf 129749620228134) (lf 3408183) (lf 3408183))) (node (node (lf 8412526037914533249156) (lf 7379517371482252951582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 1130512367516958732) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762366017710) (lf 1062924286098735112) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3162487) (lf 9076861041537218084932) (lf 3162487) (lf 3162487))) (node (node (lf 91277957943850287122169870) (lf 9150548923247225389096) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089988771729391762) (lf 85222217793558) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140204310192311) (lf 140747018469390) (lf 140204310192311) (lf 140204310192311)) (lf 1008898686447255592)))) (node (node (node (node (lf 155659) (lf 810743601377476654) (lf 155659) (lf 155659)) (node (lf 1482805) (lf 1080976072298299436) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 90170355744804) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708437688) (lf 140747420778516) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1207006482449645572) (lf 112161729380396) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1564861) (lf 131954817794120) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 12349300840) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 1098968476816818212) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 136353133035596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17248559293) (lf 698140414741495816) (lf 17248559293) (lf 17248559293)) (node (lf 15906726059) (lf 1130538762373087342) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 12348882992) (lf 3227975) (lf 3227975))) (node (node (lf 101716168319113) (lf 1144046257351671838) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490487432) (lf 137998239055886) (lf 13490487432) (lf 13490487432)) (node (lf 68727597867061) (lf 1107962482066325516) (lf 68727597867061) (lf 68727597867061)) (lf 11544059948))) (node (node (node (lf 2483101701) (lf 864791194952532022) (lf 2483101701) (lf 2483101701)) (node (lf 134702591025317) (lf 7527172397661583638574) (lf 134702591025317) (lf 134702591025317)) (node (lf 991305) (lf 1130538757407031332) (lf 991305) (lf 991305)) (node (lf 14020088513050138345532) (lf 882786896194338836) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10671480971) (lf 117659421818926) (lf 10671480971) (lf 10671480971)) (node (lf 1548349) (lf 1144026463994544204) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1062957274601717828) (lf 1990887) (lf 1990887)) (node (lf 3211535) (lf 1062950678135930916) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 123159664394326) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 85221278810120) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507057823949) (lf 6051198663690790535176) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391835) (lf 130849266335792) (lf 3391835) (lf 3391835))) (node (node (lf 15772016811) (lf 9150395800859894513704) (lf 15772016811) (lf 15772016811)) (node (lf 121509793800333) (lf 140754333843470) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135043461982863540) (lf 675618012652552206) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 14362001475))) (node (node (node (lf 13221666949) (lf 92369580261406) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503578646) (lf 1117024660661141550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728667) (lf 138004547862566) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 9076536757075279380502) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14161207443) (lf 109963377180726) (lf 14161207443) (lf 14161207443)) (node (lf 4362592303) (lf 1144050653250650190) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 1098987171132375110) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 140748494864420) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414891845003001860) (lf 6420223629252828135454) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789314) (lf 698140415009931276) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826438324271) (lf 1062924286098276360) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309929) (lf 17181376592) (lf 3309929) (lf 3309929))) (node (node (lf 1062952877763674252) (lf 918826688598081576) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523156041) (lf 1130512368053829652) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905775538359) (lf 78072305205262) (lf 136905775538359) (lf 136905775538359)) (lf 864780749256523806))) (node (node (node (lf 13355835527) (lf 94569274638376) (lf 13355835527) (lf 13355835527)) (node (lf 106115288719529) (lf 131954280874048) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338127) (lf 16844980272) (lf 6510338127) (lf 6510338127)) (node (lf 141304224751841) (lf 8781532967083465801750) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 5838725143) (lf 136352327729216) (lf 5838725143) (lf 5838725143)) (node (lf 12819226783) (lf 9372063005305799114848) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 129752774836328) (lf 7986798663) (lf 7986798663)) (node (lf 3473723) (lf 12348882982) (lf 3473723) (lf 3473723))) (node (node (lf 88858040197222780681601030) (lf 7896071241543333707806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 137998105378828) (lf 5436416069) (lf 5436416069)) (node (lf 1144045712696983726) (lf 828743704692031500) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3449251) (lf 1107994367903989830) (lf 3449251) (lf 3449251))) (node (node (lf 130853629149326) (lf 1144046258022760488) (lf 130853629149326) (lf 130853629149326)) (node (lf 5704818709) (lf 101165472858134) (lf 5704818709) (lf 5704818709)) (node (lf 9372063017957968232630) (lf 828744804740546580) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1144006675268616232)))) (node (node (node (node (lf 1204357) (lf 95668451000366) (lf 1204357) (lf 1204357)) (node (lf 11363464594523139899412) (lf 1008900880974069804) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798001593970114710) (lf 882795697320525860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 81370840170516) (lf 1024123) (lf 1024123))) (node (node (lf 11610988677) (lf 123156845821996) (lf 11610988677) (lf 11610988677)) (node (lf 2056381) (lf 1080981571735568456) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 134152767889524) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 882795691481890852) (lf 3326211) (lf 3326211))) (node (node (lf 153933104447496) (lf 14362001486) (lf 153933104447496) (lf 153933104447496)) (node (lf 581699) (lf 85221278269448) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 1130538762775740532) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391821) (lf 107757508788272) (lf 3391821) (lf 3391821))) (node (node (lf 101166412497032) (lf 7527046293573482151976) (lf 101166412497032) (lf 101166412497032)) (node (lf 13758980235) (lf 882790748645785614) (lf 13758980235) (lf 13758980235)) (node (lf 112434676557187077582389332) (lf 882782499758440460) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 12080144436))) (node (node (node (lf 4630618117) (lf 1144019869408149568) (lf 4630618117) (lf 4630618117)) (node (lf 6936804533563976614036) (lf 918829987132964910) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825608356753915930) (lf 16844718118) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719037) (lf 81370840432660) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745353871) (lf 138550143057966) (lf 11745353871) (lf 11745353871)) (node (lf 4094074925) (lf 1144046260438679628) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 1130537660042870852) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 882795692287361060) (lf 3359007) (lf 3359007))) (node (node (lf 1581215) (lf 139652339056726) (lf 1581215) (lf 1581215)) (node (lf 918844288368394372) (lf 1071941932593037320) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132507057627309) (lf 738665111048454152) (lf 132507057627309) (lf 132507057627309)) (node (lf 3318163) (lf 134148204068912) (lf 3318163) (lf 3318163))) (node (node (lf 26941055082509) (lf 9150404808059149271080) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 81367081902100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 738668407435853838) (lf 2023543) (lf 2023543)) (lf 1966243))) (node (node (node (lf 2617319431) (lf 100066161770526) (lf 2617319431) (lf 2617319431)) (node (lf 105015777091735) (lf 1144013269854961716) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 138005084799014) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 1107967979624382486) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3556941843) (lf 123157516910646) (lf 3556941843) (lf 3556941843)) (node (lf 4228309023) (lf 1117010363385823316) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 140750777180230) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 9076861023945032040484) (lf 3457327) (lf 3457327))) (node (node (lf 125906229469349) (lf 9150341752166807830558) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 137998104838156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203907735787) (lf 1062950676256882696) (lf 140203907735787) (lf 140203907735787)) (node (lf 3244397) (lf 17181376616) (lf 3244397) (lf 3244397))) (node (node (lf 26941189349415) (lf 1144006672785195048) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513254010252525640) (lf 137998642249748) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 136905775440087) (lf 1071934784022118414) (lf 136905775440087) (lf 136905775440087)) (lf 878296496611885096))) (node (node (node (lf 9740205152082650513412) (lf 11274928168) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136902151184565) (lf 1144019866924777536) (lf 136902151184565) (lf 136902151184565)) (node (lf 8523604055) (lf 138004547862576) (lf 8523604055) (lf 8523604055)) (node (lf 141304224555201) (lf 1107967979624726550) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 100615985488019) (lf 13422411848) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581121) (lf 16845176859) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 134150821412968) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 107759119400998) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120685952352403462) (lf 9150503881753393463326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899512329) (lf 1130534357749841932) (lf 4899512329) (lf 4899512329)) (node (lf 17181843694) (lf 738667307924226060) (lf 17181843694) (lf 17181843694)) (node (lf 3391869) (lf 1108015258624950352) (lf 3391869) (lf 3391869))) (node (node (lf 35737416622125) (lf 7379481350381815316524) (lf 35737416622125) (lf 35737416622125)) (node (lf 7986667591) (lf 85222218137622) (lf 7986667591) (lf 7986667591)) (node (lf 2039929) (lf 675621314945531924) (lf 2039929) (lf 2039929)) (lf 819749701120606252)))) (node (node (node (node (lf 1335431) (lf 1144009973803499566) (lf 1335431) (lf 1335431)) (node (lf 134702591025331) (lf 9298276000423524368428) (lf 134702591025331) (lf 134702591025331)) (node (lf 712777) (lf 90170356203556) (lf 712777) (lf 712777)) (node (lf 2072827) (lf 1107966880112836628) (lf 2072827) (lf 2072827))) (node (node (lf 918828891447050372) (lf 139649520484396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056383) (lf 9372081006510169096264) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 17181376667) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 1062939679261065252) (lf 3178761) (lf 3178761))) (node (node (lf 1269907) (lf 16912449614) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 101165472743432) (lf 1630403) (lf 1630403)) (node (lf 13429720636300764741676) (lf 140754334695542) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3457359) (lf 1098986069003108400) (lf 3457359) (lf 3457359))) (node (node (lf 3154485291) (lf 7527055300772736909352) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 85221681266702) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905641320629) (lf 9076861010750892507148) (lf 136905641320629) (lf 136905641320629)) (lf 12885450816))) (node (node (node (lf 9463472261) (lf 109962102210632) (lf 9463472261) (lf 9463472261)) (node (lf 9002857884217955877012) (lf 9371864819434403758126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 138001863180326) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 9076861015148939018260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9597722761) (lf 12080234548) (lf 9597722761) (lf 9597722761)) (node (lf 12953559213) (lf 16106815566) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 140754334285892) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 891802893152731172) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 139653010145376) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1107970729612066824) (lf 1630279) (lf 1630279)) (node (lf 139104127393965) (lf 74770012225544) (lf 139104127393965) (lf 139104127393965)) (node (lf 3514795) (lf 140753863868464) (lf 3514795) (lf 3514795))) (node (node (lf 59926403915789) (lf 900812289685913640) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 101165002088468) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528440148023) (lf 738668409583337486) (lf 66528440148023) (lf 66528440148023)) (lf 16912769148))) (node (node (node (lf 4764852231) (lf 10603839518) (lf 4764852231) (lf 4764852231)) (node (lf 1107989974287311026) (lf 7896107283534492270646) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6241820749) (lf 17181925414) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002305) (lf 82468741185558) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10000416900) (lf 139650191573046) (lf 10000416900) (lf 10000416900)) (node (lf 8523341855) (lf 139654083887188) (lf 8523341855) (lf 8523341855)) (node (lf 1099008066820014244) (lf 129752774836304) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375413) (lf 107756703318054) (lf 3375413) (lf 3375413))) (node (node (lf 125906229436549) (lf 7527055295275178770462) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 138001058463756) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735727) (lf 882780300735184904) (lf 140203907735727) (lf 140203907735727)) (node (lf 3482023) (lf 891820485338775620) (lf 3482023) (lf 3482023))) (node (node (lf 61026184060943) (lf 1116985074618368040) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 1130537656821645332) (lf 5839167571) (lf 5839167571)) (node (lf 140204310421687) (lf 882783597659455502) (lf 140204310421687) (lf 140204310421687)) (lf 900812295390167080))) (node (node (node (lf 13490004101) (lf 16107503656) (lf 13490004101) (lf 13490004101)) (node (lf 1116998273120780468) (lf 1144046259633373248) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8523603999) (lf 135250333057072) (lf 8523603999) (lf 8523603999)) (node (lf 141303419248833) (lf 90163175014436) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118208171532423) (lf 16107765832) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047702576) (lf 138005219033115) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282196222757368004648) (lf 17181925480) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3547567) (lf 17180524582) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 1144001175227056158) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 1130538755796418572) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577896691) (lf 738667311682322444) (lf 16577896691) (lf 16577896691)) (lf 3359103)) (node (node (lf 1369129474381430824) (lf 1080959579623637036) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 65426780905495) (lf 1071941933532561430) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121131113) (lf 828752501322055700) (lf 8121131113) (lf 8121131113)) (lf 918841537910636588))))) (node (node (node (node (node (lf 155653) (lf 1116987276527599660) (lf 155653) (lf 155653)) (node (lf 12282388627) (lf 7527172396562072010796) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 140754333909014) (lf 122609976533143) (lf 122609976533143)) (node (lf 140754200477940) (lf 81367081992212) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13624500363) (lf 98967589650476) (lf 13624500363) (lf 13624500363)) (node (lf 516147) (lf 1144024264971239496) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 138001998348358) (lf 14967038111) (lf 14967038111)) (node (lf 9482770504547611443392) (lf 90166933110820) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 963870386419851410) (lf 13690896460) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17248559295) (lf 1130481580922486792) (lf 17248559295) (lf 17248559295)) (node (lf 7449976939) (lf 1099009161364930670) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 140753461166118) (lf 3342661) (lf 3342661))) (node (node (lf 57727649128485) (lf 9371909846634584522782) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514207752328) (lf 738675560569667598) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727597867123) (lf 891789696731316236) (lf 68727597867123) (lf 68727597867123)) (lf 10940039198))) (node (node (node (lf 1089541) (lf 131953476263988) (lf 1089541) (lf 1089541)) (node (lf 103916265447573) (lf 9150404811357684154414) (lf 103916265447573) (lf 103916265447573)) (node (lf 991317) (lf 1098968479434702884) (lf 991317) (lf 991317)) (node (lf 14020088513050675347548) (lf 101165002719252) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9961593097067773902854) (lf 112161863598126) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2056363) (lf 131955086229580) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 138001863278660) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 891813892295540772) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613777399822) (lf 16643981396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926090784102505085681668) (lf 1130512367248523272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139104127639725) (lf 639585916427550728) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211609) (lf 1107994367903711280) (lf 3211609) (lf 3211609))) (node (node (lf 11611234443) (lf 7379508369780556333096) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 1071941932995690510) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664461493) (lf 9002677718788222386190) (lf 139104664461493) (lf 139104664461493)) (lf 1335380))) (node (node (node (lf 11074117765) (lf 138549404860500) (lf 11074117765) (lf 11074117765)) (node (lf 65425170161703) (lf 1080981569990737966) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826971) (lf 10402725926) (lf 1826971) (lf 1826971)) (node (lf 14093884496544365527102) (lf 7305649325995941199894) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (node (lf 1135012671898681516) (lf 1144037459110920270) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7315693637) (lf 1062958374113345606) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 1071946878650286116) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1130481581190922252) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007367613317292) (lf 140746615472136) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3178857) (lf 140750777417798) (lf 3178857) (lf 3178857))) (node (node (lf 846771849111306380) (lf 9150485872852442087464) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 1130511268542185492) (lf 61028197523471) (lf 61028197523471)) (node (lf 113038991888536552793096246) (lf 9076536752677232869390) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 774708756708950046))) (node (node (node (lf 10134560903) (lf 136350046027806) (lf 10134560903) (lf 10134560903)) (node (lf 106115288719541) (lf 9371954895824997842998) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 108862053597232) (lf 16980353229) (lf 16980353229)) (node (lf 141304358904001) (lf 101165136740374) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 1144046261109768278) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 138005219033168) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 134148203610150) (lf 3424567) (lf 3424567))) (node (node (lf 8412526040113556504708) (lf 8264961087021922041886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 85221547048972) (lf 7047028807) (lf 7047028807)) (node (lf 1080995317913796782) (lf 140746616012808) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3252619) (lf 1153056757691367492) (lf 3252619) (lf 3252619))) (node (node (lf 91277957943849737030778894) (lf 1080987067146305576) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158293) (lf 137998775926806) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805189939383) (lf 9076861011850404134926) (lf 135805189939383) (lf 135805189939383)) (lf 131952670957608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819750800632234030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412517) (lf 9150503889449974857772) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 137999715532836) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477880) (lf 101165002260500) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9887797121270128132100) (lf 11543363628) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1548467) (lf 1117002666804412488) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 16845832296) (lf 17248821471) (lf 17248821471)) (node (lf 3195139) (lf 1107975676205776932) (lf 3195139) (lf 3195139))) (node (node (lf 188437) (lf 138552156323916) (lf 188437) (lf 188437)) (node (lf 17248559289) (lf 1130485978969063432) (lf 17248559289) (lf 17248559289)) (node (lf 16040943819) (lf 140753461534830) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 129754720993328) (lf 3260743) (lf 3260743))) (node (node (lf 101166412497032) (lf 9372062969021915398174) (lf 101166412497032) (lf 101166412497032)) (node (lf 1663051) (lf 85221681004558) (lf 1663051) (lf 1663051)) (node (lf 66528305913909) (lf 140746883989516) (lf 66528305913909) (lf 66528305913909)) (lf 11678277678))) (node (node (node (lf 4630585349) (lf 105564055699520) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025301) (lf 900815588220796974) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691900407449786155080) (lf 140748495478820) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 114852565098911132447113276) (lf 882786897804951572) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745222795) (lf 123156980039726) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 1080987069562224716) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 1130533261996294212) (lf 1892547) (lf 1892547)) (node (lf 3244303) (lf 1107986674409717796) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 16107880534) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 137997836943368) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507057823917) (lf 666607514862911496) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473755) (lf 17180524592) (lf 3473755) (lf 3473755))) (node (node (lf 1417261) (lf 9297969753449839362088) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1130493676355878932) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117027414004498612) (lf 7305586271203111387150) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 15033172003))) (node (node (node (lf 13221798021) (lf 94568603549726) (lf 13221798021) (lf 13221798021)) (node (lf 11437512780695877238806) (lf 1144046258425413678) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056395) (lf 130852286480422) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106302) (lf 82466593619990) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14161436819) (lf 12214452278) (lf 14161436819) (lf 14161436819)) (node (lf 4362592287) (lf 1144052852273938510) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1130537660177088582) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 1062939679261524004) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414894044026257412) (lf 7084306415907579953182) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 738675560435449868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 61030076637231) (lf 1098953083654111240) (lf 61030076637231) (lf 61030076637231)) (node (lf 3342697) (lf 129754720993384) (lf 3342697) (lf 3342697))) (node (node (lf 8707709974640019669132) (lf 1080976072029863976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 137998642053140) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204444672231) (lf 140747018125326) (lf 140204444672231) (lf 140204444672231)) (lf 1116982328389730334))) (node (node (node (lf 13355901063) (lf 98967321215016) (lf 13355901063) (lf 13355901063)) (node (lf 136902151184567) (lf 963875879145603136) (lf 136902151184567) (lf 136902151184567)) (node (lf 8523620447) (lf 10402725936) (lf 8523620447) (lf 8523620447)) (node (lf 141304224751809) (lf 891795194960723990) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 5838921751) (lf 138551351017536) (lf 5838921751) (lf 5838921751)) (node (lf 17114325167) (lf 137997836312584) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 138004547862632) (lf 7986798631) (lf 7986798631)) (node (lf 3522875) (lf 135252279214118) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952419553314) (lf 1080969474288910366) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874309) (lf 1062934733606715404) (lf 57729796874309) (lf 57729796874309)) (node (lf 141303419363565) (lf 7231790286609372577804) (lf 141303419363565) (lf 141303419363565)) (node (lf 3187075) (lf 140750776762438) (lf 3187075) (lf 3187075))) (node (node (lf 1071961176664260750) (lf 9298275998224501112872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433429) (lf 1130511268676403222) (lf 7852433429) (lf 7852433429)) (node (lf 9150697582724241866934) (lf 7231799298206673846292) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 783720904101576748)))) (node (node (node (node (lf 1335429) (lf 107214061289518) (lf 1335429) (lf 1335429)) (node (lf 11363716799950764785700) (lf 131952938696748) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8120885333) (lf 1130511269615927332) (lf 8120885333) (lf 8120885333)) (node (lf 1040507) (lf 1062930883168043028) (lf 1040507) (lf 1040507))) (node (node (lf 13758472325) (lf 16107536428) (lf 13758472325) (lf 13758472325)) (node (lf 1564851) (lf 9150548940839411433544) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 138005085356148) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 891802890870849572) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 15033172046) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 137997836402696) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 140753864188020) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 107759119401008) (lf 3457357) (lf 3457357))) (node (node (lf 12349415560) (lf 7895981175048344272936) (lf 12349415560) (lf 12349415560)) (node (lf 1053954476615417994) (lf 1130511268139532302) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 112434676557187077582389300) (lf 8707754992490189996044) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 12215148598))) (node (node (node (lf 2483200005) (lf 918844286085726280) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424759972) (lf 7896125293534955274286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 12349300774) (lf 1827037) (lf 1827037)) (node (lf 141304224653533) (lf 1098959680724140052) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 96217938911371) (lf 139649654702126) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107765) (lf 9298276018015710412876) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 1107993270875504708) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 882795693897973796) (lf 3408159) (lf 3408159))) (node (node (lf 1843359) (lf 16107962464) (lf 1843359) (lf 1843359)) (node (lf 8412634141899923931268) (lf 1130534357481406472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127590605) (lf 8707601867903835865096) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375457) (lf 17180721200) (lf 3375457) (lf 3375457))) (node (node (lf 59926672416805) (lf 7379562412976084877352) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464460) (lf 85222083657748) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 66528440377399) (lf 828752500919402510) (lf 66528440377399) (lf 66528440377399)) (lf 1966147))) (node (node (node (lf 4764803079) (lf 105563719991326) (lf 4764803079) (lf 4764803079)) (node (lf 135802505339063) (lf 1080987067951611956) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321749) (lf 135250333057062) (lf 6510321749) (lf 6510321749)) (node (lf 141304359002361) (lf 140747554996246) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3556941829) (lf 16107618358) (lf 3556941829) (lf 3556941829)) (node (lf 8523341879) (lf 1117015860944044116) (lf 8523341879) (lf 8523341879)) (node (lf 16443547845) (lf 140754334302278) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 9076870031144286797860) (lf 3506479) (lf 3506479))) (node (node (lf 125905424130181) (lf 6420241643651337650206) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 85221546786828) (lf 1646665) (lf 1646665)) (node (lf 132507192090799) (lf 140749837500424) (lf 132507192090799) (lf 132507192090799)) (node (lf 3309933) (lf 1108015263054217324) (lf 3309933) (lf 3309933))) (node (node (lf 26941189349391) (lf 963862685006069800) (lf 26941189349391) (lf 26941189349391)) (node (lf 1513262256791076936) (lf 1062934734143586324) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 136905775440055) (lf 1107963581577953294) (lf 136905775440055) (lf 136905775440055)) (lf 783718705078321192))) (node (node (node (lf 11342520455) (lf 11274977320) (lf 11342520455) (lf 11342520455)) (node (lf 136901614280873) (lf 8265105220901695832128) (lf 136901614280873) (lf 136901614280873)) (node (lf 6376054815) (lf 130852286480432) (lf 6376054815) (lf 6376054815)) (node (lf 141303956250849) (lf 1107967979624923158) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 118208171532435) (lf 13422461000) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702576) (lf 129752774959212) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781959) (lf 138005084799080) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 108858631045158) (lf 3440961) (lf 3440961))) (node (node (lf 1384489) (lf 9371864810638310735902) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 1098963530625744908) (lf 57729259970569) (lf 57729259970569)) (node (lf 17181843692) (lf 7231862344203410636812) (lf 17181843692) (lf 17181843692)) (node (lf 3416479) (lf 1108015258624950376) (lf 3416479) (lf 3416479))) (node (node (lf 35737416622121) (lf 7527055302971760164908) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839052823) (lf 85222218334230) (lf 5839052823) (lf 5839052823)) (node (lf 66528440393833) (lf 9002686729286012026900) (lf 66528440393833) (lf 66528440393833)) (lf 864785697394393132)))) (node (node (node (node (lf 1597575) (lf 819754099167117364) (lf 1597575) (lf 1597575)) (node (lf 99517816152213) (lf 9372062976718496792620) (lf 99517816152213) (lf 99517816152213)) (node (lf 991319) (lf 137999715991588) (lf 991319) (lf 991319)) (node (lf 2089211) (lf 140747420860436) (lf 2089211) (lf 2089211))) (node (node (lf 1171471) (lf 98967723868206) (lf 1171471) (lf 1171471)) (node (lf 1466539) (lf 112155823816780) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 17181925560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 1071946878650023972) (lf 3211529) (lf 3211529))) (node (node (lf 1269899) (lf 17046683726) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 138001058430984) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 630578717172793352) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178833) (lf 140750642249776) (lf 3178833) (lf 3178833))) (node (node (lf 3020251147) (lf 783718699374067752) (lf 3020251147) (lf 3020251147)) (node (lf 44535388872717) (lf 137998239399950) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664576181) (lf 5534689832924518449166) (lf 139104664576181) (lf 139104664576181)) (lf 13423370312))) (node (node (node (lf 10000343173) (lf 1144024267454660680) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424645268) (lf 131953072914478) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 108862053597222) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 1153055654958497812) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1171597) (lf 12080283700) (lf 1171597) (lf 1171597)) (node (lf 16980123837) (lf 136347495596110) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 108862053679174) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 8707755005684329529380) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 16644964472) (lf 319523) (lf 319523)) (node (lf 98531217821735768226848834) (lf 1130538755527983112) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9298240007368016167116) (lf 101164196872200) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3539297) (lf 140753998102576) (lf 3539297) (lf 3539297))) (node (node (lf 95119232770189) (lf 900812290088566824) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806791) (lf 101165472841748) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826975260727) (lf 738668411193950222) (lf 69826975260727) (lf 69826975260727)) (lf 16912449603))) (node (node (node (lf 2617434119) (lf 10603888670) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925142) (lf 131953609785398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 12349300784) (lf 8389369941) (lf 8389369941)) (node (lf 141304358969585) (lf 82470351798294) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 12080816274) (lf 109964048269376) (lf 12080816274) (lf 12080816274)) (node (lf 12953575607) (lf 1135043453861691476) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 138004547862608) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 108856349163558) (lf 3391797) (lf 3391797))) (node (node (lf 6641602578041397330052) (lf 783713202218582046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 882790748511567884) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 891787498379329544) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195253) (lf 107759119499332) (lf 3195253) (lf 3195253))) (node (node (lf 25841409253391) (lf 1134999473396285480) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 1130538756333289492) (lf 16309215443) (lf 16309215443)) (node (lf 135805995245751) (lf 882783599270068238) (lf 135805995245751) (lf 135805995245751)) (lf 900812289283219496))) (node (node (node (lf 13490266249) (lf 136350717116456) (lf 13490266249) (lf 13490266249)) (node (lf 1116998273120780456) (lf 918844280381472840) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101321431) (lf 138005219033136) (lf 15101321431) (lf 15101321431)) (node (lf 9482770506747171700960) (lf 101166075920420) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 118209782210711) (lf 136352864600136) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223028272) (lf 17181925403) (lf 175926223028272) (lf 175926223028272)) (node (lf 13282128667113555558440) (lf 1071986464089030764) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178821) (lf 129749620686886) (lf 3178821) (lf 3178821))) (node (node (lf 26940786663433) (lf 1116979577060229150) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047028745) (lf 140747891376140) (lf 7047028745) (lf 7047028745)) (node (lf 16443662547) (lf 1153011673955860492) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 3691421747) (lf 7896017206044386557996) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 1130534358420930582) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956300021) (lf 7305649324896429572116) (lf 141303956300021) (lf 141303956300021)) (lf 963864889196724268))))) (node (node (node (node (node (lf 90119) (lf 1135001675037114412) (lf 90119) (lf 90119)) (node (lf 16308953267) (lf 7896107278036934131756) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 90170355662884) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 101165002178580) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7453250302387237781643) (lf 100067101294636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 417835) (lf 963880277192114248) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 12349300816) (lf 17114587295) (lf 17114587295)) (node (lf 9482761497348356702400) (lf 1062939679260983332) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 963870385950048390) (lf 123158993305676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559225) (lf 698139315229851656) (lf 12953559225) (lf 12953559225)) (node (lf 109412288176133265261412394) (lf 1130537662861443182) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162439) (lf 107764488110128) (lf 3162439) (lf 3162439))) (node (node (lf 57727112224777) (lf 1080987066475216926) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514207752328) (lf 1130493675953225742) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727329415221) (lf 76971183046668) (lf 68727329415221) (lf 68727329415221)) (lf 10603749406))) (node (node (node (lf 872488965) (lf 1116991674574110772) (lf 872488965) (lf 872488965)) (node (lf 134702859493557) (lf 9371765740242601426990) (lf 134702859493557) (lf 134702859493557)) (node (lf 794697) (lf 1130537657895387172) (lf 794697) (lf 794697)) (node (lf 14020088513050675347516) (lf 1098979474081218580) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9961593105863866925062) (lf 11677581358) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056347) (lf 1117004865827668044) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 107762542248004) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 101166076264484) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572064459407374) (lf 16912449620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 85221278613512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307900154029) (lf 639585920856735752) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277145) (lf 6979977264) (lf 3277145) (lf 3277145))) (node (node (lf 15772000427) (lf 810740297540993064) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 1130534357884059662) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135043461982863588) (lf 1153002877996924942) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 688195))) (node (node (node (lf 13221601413) (lf 1135043456478969976) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 9150548926545760272430) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 16845176870) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 738672807629848598) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 136355548954702) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1130533262130511942) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 1098968476817162276) (lf 3326245) (lf 3326245))) (node (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (node (lf 118210990497927) (lf 698139315498287116) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 101164196954120) (lf 1957999) (lf 1957999)) (node (lf 3211625) (lf 12348883024) (lf 3211625) (lf 3211625))) (node (node (lf 1062952877763674276) (lf 9298059825442386935848) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 891794094777655316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204444672243) (lf 1153011674090078222) (lf 140204444672243) (lf 140204444672243)) (lf 783715955963707422))) (node (node (node (lf 13355786375) (lf 138549069316126) (lf 13355786375) (lf 13355786375)) (node (lf 101717107974313) (lf 9371846814931498893376) (lf 101717107974313) (lf 101717107974313)) (node (lf 138553499295948) (lf 138001997414448) (lf 138553499295948) (lf 138553499295948)) (node (lf 141304358772929) (lf 140749837615126) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 2080563219) (lf 123158187999296) (lf 2080563219) (lf 2080563219)) (node (lf 12819292319) (lf 1135039062526099552) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 17181139024) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 135247849455654) (lf 3359035) (lf 3359035))) (node (node (lf 30239724216359) (lf 1080963976730689566) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528713) (lf 137998105182220) (lf 4899528713) (lf 4899528713)) (node (lf 1144046262788374702) (lf 9076861008551869251592) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3277175) (lf 108858631127110) (lf 3277175) (lf 3277175))) (node (node (lf 104465350082702) (lf 1117024660258488360) (lf 104465350082702) (lf 104465350082702)) (node (lf 6241820693) (lf 85222217875478) (lf 6241820693) (lf 6241820693)) (node (lf 9372063017957968363734) (lf 1153052356020912142) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1116985077504344104)))) (node (node (node (node (lf 1106053) (lf 864786796906020910) (lf 1106053) (lf 1106053)) (node (lf 33538661720085) (lf 9298077842039919706156) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 101166076878884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754200461496) (lf 891794094777827348) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 11610988683) (lf 11543412780) (lf 11610988683) (lf 11610988683)) (node (lf 1548459) (lf 1135017065582329928) (lf 1548459) (lf 1548459)) (node (lf 140752589668572) (lf 138004548485228) (lf 140752589668572) (lf 140752589668572)) (node (lf 3219847) (lf 140748494520356) (lf 3219847) (lf 3219847))) (node (node (lf 188425) (lf 139651667968076) (lf 188425) (lf 188425)) (node (lf 1153027620231151800) (lf 738675560167014408) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 140754334629998) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 135252279214128) (lf 3293511) (lf 3293511))) (node (node (lf 12349415588) (lf 6420241649148895789096) (lf 12349415588) (lf 12349415588)) (node (lf 5302231115) (lf 137998239137806) (lf 5302231115) (lf 5302231115)) (node (lf 68727329300533) (lf 140749837533196) (lf 68727329300533) (lf 68727329300533)) (lf 13087653934))) (node (node (node (lf 1409392645) (lf 131954281570368) (lf 1409392645) (lf 1409392645)) (node (lf 134702859460773) (lf 900815588623450158) (lf 134702859460773) (lf 134702859460773)) (node (lf 778333) (lf 140754334023716) (lf 778333) (lf 778333)) (node (lf 141304224719085) (lf 891794097059708948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671480967) (lf 16107552814) (lf 10671480967) (lf 10671480967)) (node (lf 4362575917) (lf 1117024662674407500) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 1130534361507938372) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 140749837729828) (lf 3408153) (lf 3408153))) (node (node (lf 12819095695) (lf 136353804124246) (lf 12819095695) (lf 12819095695)) (node (lf 125907840311429) (lf 1062934733338279944) (lf 125907840311429) (lf 125907840311429)) (node (lf 139104396091597) (lf 738665108900970504) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490139) (lf 129749620686896) (lf 3490139) (lf 3490139))) (node (node (lf 26941055131685) (lf 7379517376979811090472) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 85222083575828) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135041812513980596) (lf 9076473702282449567758) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 15033720928))) (node (node (node (lf 1105927) (lf 95668115193886) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503480342) (lf 9372062977818008420398) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1663131) (lf 138004682096678) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 101165136396310) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7748434236364146507923) (lf 12214501430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523358271) (lf 1008923970718318676) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 1107994370387132486) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 1071946878650482724) (lf 3309863) (lf 3309863))) (node (node (lf 99517413531813) (lf 7379454321087469649950) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 1130493675819008012) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438094895) (lf 140746615554056) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457387) (lf 134152767570024) (lf 3457387) (lf 3457387))) (node (node (lf 1062952877763625100) (lf 9371864816135868874792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 81370839998484) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204444672215) (lf 101164599607310) (lf 140204444672215) (lf 140204444672215)) (lf 1144003926154002462))) (node (node (node (lf 891795199122014343) (lf 109962437656616) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 136901614297257) (lf 1008911876090396736) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510338079) (lf 16845176880) (lf 6510338079) (lf 6510338079)) (node (lf 141304224686305) (lf 891795196571336726) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 30238650327059) (lf 139650862661696) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114325151) (lf 90170356359204) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 130852286480488) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 17181376550) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 7896107270340352737310) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 1130533258238197772) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175186156) (lf 828744804203675660) (lf 16175186156) (lf 16175186156)) (node (lf 3219847) (lf 9076861042636729712710) (lf 3219847) (lf 3219847))) (node (node (lf 130854635823246) (lf 9372062974519473537064) (lf 130854635823246) (lf 130854635823246)) (node (lf 64327135043605) (lf 891797948437413910) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957162926262) (lf 7305586274501646270484) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 878297596391964716)))) (node (node (node (node (lf 1138823) (lf 131953073610798) (lf 1138823) (lf 1138823)) (node (lf 11363716799950764785684) (lf 1144008871808450604) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 712789) (lf 891802896575283236) (lf 712789) (lf 712789)) (node (lf 1007731) (lf 1071938082557001748) (lf 1007731) (lf 1007731))) (node (node (lf 13758734477) (lf 136350985551916) (lf 13758734477) (lf 13758734477)) (node (lf 1564843) (lf 9150593976835685220424) (lf 1564843) (lf 1564843)) (node (lf 876647) (lf 135252279517302) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 90165322580004) (lf 3482023) (lf 3482023))) (node (node (lf 253979) (lf 1966158) (lf 253979) (lf 253979)) (node (lf 680003) (lf 85221278351368) (lf 680003) (lf 680003)) (node (lf 68726792478797) (lf 140754334679156) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359055) (lf 1062957271447273520) (lf 3359055) (lf 3359055))) (node (node (lf 101166412497032) (lf 1080958479843557416) (lf 101166412497032) (lf 101166412497032)) (node (lf 1679437) (lf 891797947900542990) (lf 1679437) (lf 1679437)) (node (lf 112434528969722038816768052) (lf 76972793921548) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 12214362166))) (node (node (node (lf 4630683653) (lf 918844288233209928) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759956) (lf 1080976072432517166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 16845832230) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 1098959680724336660) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 96217938911367) (lf 105565196386356) (lf 96217938911367) (lf 96217938911367)) (node (lf 8389107757) (lf 9372062994310682837068) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 1130538759554515012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 9002893903664964468772) (lf 3440927) (lf 3440927))) (node (node (lf 1843393) (lf 136354475212896) (lf 1843393) (lf 1843393)) (node (lf 1026930679425286276) (lf 1098963530357309448) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127590573) (lf 9002749773083725561864) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408225) (lf 1108015258624950320) (lf 3408225) (lf 3408225))) (node (node (lf 33538393350157) (lf 7896071247040891846696) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 81372115238932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69827109511255) (lf 7231862345302922264590) (lf 69827109511255) (lf 69827109511255)) (lf 16644333688))) (node (node (node (lf 1543626759) (lf 109961766567966) (lf 1543626759) (lf 1543626759)) (node (lf 135802102669463) (lf 864791189650931766) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 138005219033126) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002353) (lf 101165136478230) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 5704687637) (lf 136351656640566) (lf 5704687637) (lf 5704687637)) (node (lf 4228243487) (lf 1144037459110920276) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 10402725968) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 1153055656032239652) (lf 3178801) (lf 3178801))) (node (node (lf 99517413499013) (lf 7084324430306089467934) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 137998104920076) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735783) (lf 7305793433487435923464) (lf 140203907735783) (lf 140203907735783)) (node (lf 3285391) (lf 1108019661100728436) (lf 3285391) (lf 3285391))) (node (node (lf 26941189316623) (lf 1008898681950863400) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791060552) (lf 1130533258775068692) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 136905775308983) (lf 140747018207246) (lf 136905775308983) (lf 136905775308983)) (lf 810740302842593320))) (node (node (node (lf 13490004103) (lf 117659019165736) (lf 13490004103) (lf 13490004103)) (node (lf 136902151184553) (lf 1080987068756918336) (lf 136902151184553) (lf 136902151184553)) (node (lf 8523604047) (lf 138004682096688) (lf 8523604047) (lf 8523604047)) (node (lf 141303956250817) (lf 140747555536918) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702576) (lf 138004682096667) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 135255904018630) (lf 135250333057128) (lf 135255904018630) (lf 135255904018630)) (node (lf 3506497) (lf 140750776483878) (lf 3506497) (lf 3506497))) (node (node (lf 26940786663461) (lf 1116979577060179998) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047094345) (lf 1130537656284774412) (lf 7047094345) (lf 7047094345)) (node (lf 1990771) (lf 7305649320498383061004) (lf 1990771) (lf 1990771)) (node (lf 3441021) (lf 9076870070726705397868) (lf 3441021) (lf 3441021))) (node (node (lf 35737416605737) (lf 783720898397323308) (lf 35737416605737) (lf 35737416605737)) (node (lf 7986667543) (lf 137998776467478) (lf 7986667543) (lf 7986667543)) (node (lf 8121147509) (lf 738671705299648532) (lf 8121147509) (lf 8121147509)) (lf 900814494413422636)))) (node (node (node (node (lf 1204363) (lf 864790095440904244) (lf 1204363) (lf 1204363)) (node (lf 134702322573477) (lf 7527091332868290822190) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120967253) (lf 1062939682415673380) (lf 8120967253) (lf 8120967253)) (node (lf 2056435) (lf 882806691967041556) (lf 2056435) (lf 2056435))) (node (node (lf 25840603750411) (lf 100067235512366) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466523) (lf 131955086180428) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 1098968476816900132) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 14362001492) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 882790748243132424) (lf 1728707) (lf 1728707)) (node (lf 132507057873101) (lf 630578717843881992) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211601) (lf 108858631045168) (lf 3211601) (lf 3211601))) (node (node (lf 7181017131) (lf 7895990182247599030312) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162573) (lf 85221681463310) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104933028069) (lf 6051198666989325418510) (lf 139104933028069) (lf 139104933028069)) (lf 13691543628))) (node (node (node (lf 11074084997) (lf 112161125417036) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 1144009971320078382) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 138001997414438) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 738672804811276310) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1171593) (lf 117659824472116) (lf 1171593) (lf 1171593)) (node (lf 12685058221) (lf 1008923970718318670) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 138001997496390) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 9002902910864219226148) (lf 3178789) (lf 3178789))) (node (node (lf 1351843) (lf 16913399932) (lf 1351843) (lf 1351843)) (node (lf 98530627489893313900199942) (lf 140747891343368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167084) (lf 74773770321928) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162467) (lf 107764488208452) (lf 3162467) (lf 3162467))) (node (node (lf 130303739125925) (lf 7896107275837910876200) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523106831) (lf 101165002874900) (lf 44535523106831) (lf 44535523106831)) (node (lf 65428660084791) (lf 8707601871202370748430) (lf 65428660084791) (lf 65428660084791)) (lf 17046986878))) (node (node (node (lf 4764917767) (lf 117658348077086) (lf 4764917767) (lf 4764917767)) (node (lf 1107986675685277846) (lf 1144014369366589494) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389369933) (lf 16845832240) (lf 8389369933) (lf 8389369933)) (node (lf 141304358969569) (lf 1107967979624464406) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 98966046916740) (lf 112163071557696) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575599) (lf 1144050653250650196) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 130852286480464) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 5369102374) (lf 3424565) (lf 3424565))) (node (node (lf 8412526040113757855906) (lf 9371729702649489375262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436416071) (lf 1130511268005314572) (lf 5436416071) (lf 5436416071)) (node (lf 140203773452463) (lf 891787499989942280) (lf 140203773452463) (lf 140203773452463)) (node (lf 3228021) (lf 1071964470836527172) (lf 3228021) (lf 3228021))) (node (node (lf 61026049810471) (lf 8265105207707556298792) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 140754333892628) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323415) (lf 9076689875064563744782) (lf 140204310323415) (lf 140204310323415)) (lf 900827139132686376))) (node (node (node (lf 900812293645844612) (lf 138549740404776) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1116998273120764072) (lf 918844280784126024) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 17114603743) (lf 17181925424) (lf 17114603743) (lf 17114603743)) (node (lf 9482770506747171700928) (lf 882795691481808932) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 118209782145159) (lf 138551887888456) (lf 118209782145159) (lf 118209782145159)) (node (lf 175926223011888) (lf 698134917183275016) (lf 175926223011888) (lf 175926223011888)) (node (lf 108807751456828358694338600) (lf 1130534364192292972) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 135247849914406) (lf 3195205) (lf 3195205))) (node (node (lf 57727649128487) (lf 1144001175227105310) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 140754333827084) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577880275) (lf 76969035481100) (lf 16577880275) (lf 16577880275)) (lf 3408255)) (node (node (lf 12282405043) (lf 1080963977670213676) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 1107970730551590934) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 738671708118220820) (lf 136905775554745) (lf 136905775554745)) (lf 1008900885470511148))))))
set_option maxRecDepth 524288 in
private def p27034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100e82686a287fb100c1fe4351863601b420383509fe711b47f947518ede1d42867c4c907de165a354c76d0d5143360dc84c507421412865d02303f1432605c81d103f1431e00f80b883f704f40fd50c5807a01fa861c12902051b9e3be86e7051143061aa807ea17f0afc11d508b827a05f484550bd80e613bc18986a30d421bbc39987110d9e0d0c076908ca177139c1e28340a1730aec0e25095a12a17b219bc319066d42de1a090b5814e1ab438550b3888e110420450b1853a079a0fdc16f03f6408e81186c8a15f0a3c0f350ad8946179a850c319008e4282855c25704f91416282851aa15308b400550a787e217aa852c4ad095e008a851c313048e41848469077a0ee1c3a850c3ad0669427e1d583a708a10ff61fe8450a13b171c25b509b80aa420a3a0c073021e04440128ea71c8e37fc11690488e071dbc3a0849c8b2700b41f4906b0b261a463488702a13308b42d650978a12159284ac13304f9424e2bd862f0b4d42460d582a8a06740cc37f508f805a41aa846c13d09de05c2845c1d702dd42260e880b8a10f0314083508580864012841c31309d60fcc1a150818af2171283fc00f0032036a83ec0ed068541ee38d8708a0f308b406f50778e661b3a83ac441075d41ce27885f1096312c42b55071a0221d12837c1d902dd41b625885a6a0d70c4426483e9065141a66dd901b82520412208c31b06fe406a207c40f087e1042833c57b09aa12da832c3eb06511be618c86f8a0b7091c82d50638bf63a9c1168ec6a0c313ac1fd8342a0bf1ccc350505d80ca01fa130c4f500ce0d4212fc25f052a098282dc13d0695416609e81d702de028c3b1c6cd0d5b1d9435645ed8026003c08045c3801e040a1a5c4e500ba05c211ec57b0bfe17b211cc31b0695042611e828d047104160848019020916c627084bd0af213e43a2876d0ec6170a2d5c13f008a05722a2c5b1094616aa2a0c5450942150282bc4610771415627184fea0a713640b2505185ca0962827c0c702054136377874c829304ec01881bb0291412e2bd9042a093031c06f50478a12150a822c0c70106008a2f7c61d0c361a022f5c5eb095617ba3b5c31908c20ce2376c78305121bec37646e58ed61b92821c4f10c9217a2820c7090ebb1dbc3ae503f82820694011502780aa409a81ec01b096d40ee277834186260d027abc5fb1ead40e61898061068540de02580daa06b15a434d501986c64062360c0730d8240ce3b7869ca0631d2436cc7650db140be27e902d82de40ae2b487448e471ccc39150238eda1b5a80cd019204601ca814d0110e39409e1898341204b01cc38390238eda1a6a810cc790bea31f280fc37b06c22c9280ec1a303cd406e02083368aff12dc30f857f08a14066189813d0d921c1c0b885bb0685405e14486f10efa1b9a80ac2cb05ed404e1588626864f0c441934d6d806200e46b6433d86260cf2808c76d0e0d403e09d81488c4f184c313500d8c260ad4313457d8c3e15f2805c311097e0db419350098d4e1b0a2bec57d08a1401e25f837109fd401606380daa007121c1778650a003187424185e30c9d3ffe08b82d301d2048a7fec11705ae02840924fe385963f8a7fdc2b70a3218aa7fcc48b05f61ce439d86f68c7b1874171847f0cce193c27882bd08c618f4284808a9fef11fc30e866701c70b8c32840dd88ca18f2045c61b0c7618f42bd84cf096d002e06e801301c500160058005073a022a347c13f007e135c115818b02c51a36006868f0d193fc60368ff09feb18742e3864f087e16027f9c48b0c8a1dec39a46b18ed61ac27f8c31b080e13d41a94fef85da194a7f6c4df0a013fae26081489fd30ba43264fb98b8a125427f4009801200047dc4fe7840e0aa27f2c1ff04b53f8e15882fa9fc3012c06f4f499e8e17e47a44fdf803e040a7eec0c7020d194e30e86529fb70c6409f804d00451d8626883a906711a463488760974b2e9c5d284509fb3136402683349faf1ccc3814fd58ede1b02363c20b04f51a5634a86c6810f04740434fb9897e13fc7d983288e4f1d5c39346b39f721aca1a6c31b06993f4e18d834e9f973f2c3594fd18a8e07b234bc6970d71189630986249f9f14242b04fcd818e04027e5c77d0e693f260d181ec9f8f0c6c1a94fc5834614c40e54fc38e021a9e3b286a68e2f1df438b47538eca1d4a7e0c57b0b4d3efe23083b09f7b186c31e471b8ede1bfa34bc6970e353eee3b987369f731df43b84fb78e061ccc3624fb585763e82392c6ff0ede1c92326c61d0c993ece37f876f0e8d3ec62c582b50c511dde284853e8dbf1b7c3b587769f5f13c42b04fad834607a27d5c4ab096215827d4c49f094215827d3c4f10bd13e963bd87709f4705040a182a89f43068c0e54f9f872611427cec61b058614ec31f473f85921cfa7cdcf8705f13e667c382f69f2f053c7cac2bf03893e4e10b86f30dbb1dd436e4f9184323e227c7c31b09e601b41a74f8d83fe3e227c5c2b111fd3e260d182bf05513e1e3b986f28e7f07f412546f989aa0cda2b4c76d0d91159e2b384a90ad11a6634c86f88d171a2c39f849c8da71d6c3694f85818e008a3b9c7750ee53e0e3788f818efa1aca7bfc7810d771cec35d477b8efa1dea7bec2bf038d0bfe17d877b0efa1bc217ec46b08de25da140c2ff05020bf27bdc391075d2abe55783cd158d) (q (ReplayFast.packedGroup 6 0xbc04080a70d561ab4366816b02de08fc24d8107018a1a326cfc34f1bf2367c6fb8e839b7613bc0eb8dfe9b830efc1de8dc08ec7029c3b1816e9c8f07841e18a3c9bff1c4487e816e8efb08fc082477586ee0d7c75d476f89da40623b6c05920b1164e1b985928ecf1394817476589ca3fb22d8c5f50b611d6e1b28fe08eaf0144870474f80a6422a3a1c31920cd1d0603090a28e770c4c830473982763faa399c6131ff518f631e8ff68243045c0904125822e0492316c6130c59053609d814c829704ec0a5432386220c8a192c3110649049e08b81268247045c0914173827a05ca0b5c13d02d50d0e189834282df04f40b7416d827a05b2323c6150c8d190e30a86428e63184c7d846298c2618a219fc313067d18ae309862a8c8b1854322472f86e2418a37dc5fd0e811af637d86bc8dd71cec37546ef8e761ce2349c6ef0d251a8e37786a28e1f1ccc38745078eb6141a38ac75b0e291ba63ba86e88d131dd434447138eea1c4a394c77d0e511b863be86e08e5b1d5c3b347218eca1c82352c76f0d4900363b6800c8a0f1d3c283449d8e861272219c73108651cae39684328e531ca421946eb8e5e10ca374c72b08650a2637582888d131ba4144400d8d120032349c693001936ee2778061077e0d026bcc4f3047135b602d90ba936f0184846476986ce426a3b0c13f20a5052626381488eb3018481d474d806a35b206ec61b01b9194623c8ffc81c71874071464f86321d82067c11b019d160630f85808c971874325463b8c3a193a1cac61d0ca10c7618e839482cb04fc0b24163827e058a0afc13f02bd058609f816086670c64199433986320ce2289c6210a2518e630d863a8c6f186c31c43e38c3618da18fc31f07c5057609f815c82630464098463f8c3618fa19ac31906690cc618c833086a313d41a846ff85d24002368c61d20051b2618c8fd8892711947ce434f80b601846d84261853a0a5c12d41cf839e3ae4249805b0e9908f64f1860d13c219dc4db41cf847a3a0c761902d1d860d4c130837f1d660d5474184e5027a43bc8038dff0e8e1d143b7876d0dfe1b2475381cf000200cc0b78d791d2e075c05d8dba84c33a0c18d835304c20194761834f093e13cc762902d0da21d3687b8dba8da30d4c76184e5027a01640f0816f0da21bbc3a6900708223aca24ac37121dd08f61308ec30bf217ec7538ec91d8e101c27a82570479073e13080c706a600f483c417189ca04f487681708393072414781ce86970dfc7e942619c8e0d4c7618e83027a139402e849300ce3a5c0bf875906961b44377874d0ed243d41308494a1eb3b0c0bf849309ca0d4c1aa837f1d66439625f84fc8eb33b0c1a9805d0926019c74b817f09ca04f411f82471d9213d487b8dbb03ae05bc36886ef0e9a1d647e984f506a63b0c1aa837f21ca401c7595079a0d641e476344959fa63b0c27a8ec90bf2171424a84fa84c30c6c1a983f107ee098476450a180820dfc03f506580ce3f4a831c03720c940be0bf902e9d97019c383c4f31fa5124e7618eb906ca418c38385f31d723b0c75385f90bf63b247638ecb04ae15ec2498e82a0d3142429e50639c8e418c0868dfea0c73a5c75c8ec306ca391c38385f31d723b0c741817f21463b2483484b9097a3b1c2bd90630b5941a675c8ec302fe138c18990f50dde1b4484680ed06861c3c399874b21f11c1e7618eb906ca3a0c2718e9702fe42847418ec31d2e05fc3838e471d720d9409e84e3062641a2850c76d0e8a1402383cec31d720d94741810d0e0e428c6ff8ea7097a12fc7648ec721323aca83ec4d121411c1e09e84e3062641543a2876d0d921c1c83e81709f1b0b947c640df8416037a87ccec309c643e287ec6ef0da143ee32485eaa1f305fc27e502d82fe3a5a699c03d200915461c983b489273b0c8218ec51d2e04f4271831302fe0764817816f09261b4437787110eb20d0c69985509fdb05fc09e8fed03b240b2699c3f11a6543de05f8352a12713c484950f59d86138c3a684fca05f04f40ec902ea1e740ac27e50698d921c1c0b8816f068608fc0eb83f120d143c6186827c9fdf120c7f750ef806e401c7d99064a1db40ac27f50e9a0e213f284cc5ff2131419618884bf20c9439e18990e886a70d4c74b432986220ca2871c13d02e1424e32485e69a6719042f54741899e424a1a9cd331d8606241be835307e21d0475c90e31d0613940878e4700da101c76485f921ce04446ff8fb9047e3f3408f81291b76416400180729f73139409e81710da21bbc3a687691f71439e76184e503121a8c377874d0a01439676185f30bf63b1c765857b208617a4762864109be154424984fc8e833b0c1be81890626138c02a83430e1e1c1c399876d0e961a6c7f087411d8d3f8625e85fb20a90d4e7618d3306fa06248768ea721c6043c723806d1d0613941a986d10dde1d340888dff018e3f7412b8ec90bf2401c27f8eb3097a3b1c1168fe086a73b0c272831b031243948738352a1db34cc1c481911d8606241be90eb937e105c4de50e987ea0d0a873c4f31d063b14837c13d20dd4396761806b1d0643846dd50e380a63a0a870c4e52115437e0358fc6a1bb12fc26f84fca13315ec26a9098a1b714243248560a1b3012c80250d7805201ca86ac74b0d431ccc3508072a1a71424868c62f0a794136351904d09f9) (ReplayFast.packedGroup 6 0x36e41a78db31b7a0d540bf81fb1b82039c0bf84ef0a021d146e384ef0ad24044871816f210608fc0e88dc50c9241ca0fdc7591f3a404411f87451b8e140c6da85f321e1039e2f985f90bf6039c6e240c59b660d541bf8dbd1b6e13940bf90e50e8e1c6c34680c11ad102a6002835503f6073c1df805b01523a0c73d84b91c7e0fd419f870b0e420f542148e7b1d0a031404080c11ae112e61aa80c11ae2020474280c50be639f42fc8e8d1d1e0c3485540c580b60efc27183410e16404435687210e8a029c1e98ec709f2076c1cb8e87097212f47448e8f0a123a2c2b690d0815300141aa81fb039e36ec38890fd0e161ab4277805b077e0cec06281d7015205cc3ba80e91c890316002835503f6073c74c833b018a391474883810e1217e42fd8ea11d3e426483d470987ea0d546dd805b09de0efc7488ea306aa40443a28ec71d361c2c35680c11ae6020405381e11d3a15b457184f90c0612f474f40c59b761c2409e805b077e0c4c03280c11ff635cc08f8081209e040c6fc80c51d2d1dd63be80a883f700141aa81cf03f63a04033837f12de3a140608e7f1f6235c41e9902d0d1907ee7418005039e1dd40fd4d7b898a020401981b91aeb02347e1832683f73a540eb805906aa3aec7dc906720563fac0fd85f30ad20bcc3a284fd097a3afc75285f904fe09f46cf822d04ae37f40868e448eeb0d541bf80c100ce0164843877509ca2a540bf8ed51fd6418c2b480810e8a43946ba477583ae01643ba8eb51af602041ce80a70d521c741e950879d323a4c6b984e50d1a0e743808721210e3b541e950879d324206346871b0e8e12fc27c503b891204e23bec11f0efa05ca815cfb920552a560bf8a94a0573a5454a8eba9dab019c76a4fab8736402a76ac3c30eea3f1c2fc84f509e63b52767cfab0be13b1e25d84f89d83134419c4eb380ca413a758c4f31f8d3a0e03e80049b8701647414da98c0243ea6cfc0591d823a0c75043c187823faa54acfeb0ad240aa549c57b0bfa424a073cdc301ce371a503c461075d25be1e18fc709e63a224b1c5090c5e14fa3bac3c31f8e13cc767476da0520f4a346c0331d8d039e2bd9092813f1324194405d80ba25bc0748a5a80bb03b40758962800b1dd4002809f1b5236c46de8db302fe40646dc805d07ea26fa02ec09f1b6200146d487751b7a36cc0bf81cf203236e4272805d00f203046b483f5068640ec8088db70df21d143ad8dc2814b03b41a1409f8eea00140e790191b3e3914060809f077e3aec7408e951aee3ee42728081137e03ac3b6409f9c8a015c4dd8fb920b2027c7428d711cf6138c04083410e161ab439080a5014e0f4c07581f1072e3ec41cf8a93140e0104743852d0669027e1898057027a419c6dd8ffb0e121c3438880e901ce03ac39690fd02e6075c04f8e991ae61a3481d80251d261be474f85fb152a3a8c30090811d41367e80c8775000a073c0ba9087077e3aec7408d9f1d2a35dc2728feb0d9a15a4390874521ca140475880411d6610a41eb50879c8a015c0ba80790182421c1fa833f0e164044390874521163a146b884e3207639fc830c3d309fa0e5c830508b9f3a03a47fd50879d763a0474a8d7709ca3ae604090629c8b39141df8eb8a0f704346fc494f937e03ac4a7507983ae05ba83bc28b04c5419e27284ef1d75418e0eb87628eeb073c80c8774a0c312e419a4eb99d7238fa6cfcfb91b3d3ae602c8e451c9239040bf8eb8a0b33aa473e817f1d21414e2488326a07700cc2718ec7205f41ec1a1502d8e421c02815c7450a07140c2488500a033019c1a65003890e04c2800c393010d3b0e60b8c1908a106de1ce8326805f0c9c2488340800b00bc00980651d86041c11f81b70076010401281cf000a36f46dc8d691b6e36c476386fd0ad226dc0bf8db2800b0efc75d8d771d623a0404083111d8e04f402c86fd0e02003435380049ffb1c841e941b7805e073c02081b711e53fee02d8dbb0e161ab405280a90102075c6b94fb99d763a040bf8e94836f01940db4fb19ae20e7473f4ec380ca0d32355cfb321c90f0681590e4836f0d347618ebb06da3ac2017c06500fe01941a681cf0d5603040ba80e5005e06dc1df8db11b7a0d3c0c78175078223e409a8105047e095c6e285f907e63ee21e0c4e3085214043a2901108320d0a0dbcebb1b723a0474a8d7709ca0f0402c81d71fd602040fd86cd0eda0b3436c812303f23e040db8dbf8de20be26cfcebb1b723a0474a84e51fd615a43a284fd21ca12ec758907d1d791aae032834d0eea073a017c1750d5636fc73d802f1f3a367c11f8fdc9b7f3ec42148ffb1b7e36f27fdc34f1d7236fc742402f869e0c4c6d98e7b1ae604f43ac8f9d010200bc388823f210e1a4a7fbc39707a53ec67fb8db91b623ec43ac4ff787aa1c742b490111fee3aec3ac8e849fef3fac740834f1fdb138c1a04feb80b2075c272816e9fc317d427d4fd989c60d047d8d02907a93e763ac8ec9a0ee26da355cdb91aee02047408e9503ae016435580a7018e1ab408386cd047e05aa763c39d20153b16307857b0c193b0e1b083571d693ae627781d71bff37fc3ac4dbf89c614043a2874920221c841a083d300b60e5c6b4839d073e36dc7538dbe9d670e5c1ce839f1d623af4753c4d106693a5e017868c8d573a546dc8e811bfa35dc09e81d700b2))) (q (q (ReplayFast.packedGroup 6 0xe641ed84710dd21c641e3809d03ae079c3c7516b89de1d2c7468cdaa2d30e7466d516780aa01ca4cac185132a1ce28b2cb7116da12ec14882a303962d5408d8299023a2d440f481d90fde06d45a6813f1fb6008c5ae831b16c201841ad87668fdf046c08e87ef0fda008a8b1c1b51699057e115815ea2c3064409f802302aa12da28fc51f0a5612da8afc4591f3618aa37ac6e50de94576310850d08a1456e196838aa2b303d407d8022a2af06a40f651558a52147425b51538956127c2d65151868a0e028a7c44708821032743c2e105de1a1269acd351d9a0604743514d89ae05928a5c2ed2293173c0f7c4830c7507ae0f7829703d5451e33191438ab6450a8a2c26103d1450e1768394a283162c2c68a8ea27f0f7c067513d886e103289dc2db08f6191289cc48301c51bb630a85b903fa1bb43214fd1835e084a093c6471efe049a36ac09d1fa1078e36a81e2a26f134c0af51358ba218ea899c6890dc6092236ac6bb0da944c6324825a842b07f410a473388be1cca897c66b225b168431c512b8a5a148425b510d88e64432894c2cf0c85449e15a85910c5144161619104a24b024c0478022a24707fc11b512188820ed288fc1a30171447626883369f333e6431450e788f6439a88dc2f71f0e18aa88cc4470769445e161866b08c618e2288c2b50a2218a288ac6e50d6d44162319104a227156c17681e8a22305e4770510f8162079a882c66f220944362db8642a217134c0b15109829e08d2883c38f078d44162988fbca207062c74151018a6643fe04b81caa1f708b42a250f980da3f32767c4f11d9d43de16d864321eb3dfc09246df8a9e1912288c6df042d02160e580850a220c72878c23b21df0a740e350ed88ba162431446eb8dd61e02874c5c10c85439e16a85b90c85438605981eca1a3135c0af50c7863a1142861c0e50b660972860c0a1134142ee036834c9b3f13346cf4f85807e05827bac0691f093dce0638fda9e6f13bc0b74f038d82367a769c1d1047e042e1f8810a9c77417c3a585029bcb17cc281410b825201a4863810a9b3701a48614d75898200ac34e869b1faa15a439c814b07720acc0cd82889acf00ac360907a8513139402983b90512438a1eac3d51e6d0a260fe82d103c61b4c14443d59ee60f546b38f0300a635d471d8ed3005601cc34e8fd51bca366c83d8f74a16b1394851c4c109f9379605e8de49edf11fc31d4f5580d61c1a71dd0a31c763d547b1c229001539e6094810a813f0fbc04f46a18d421b3a6f2cd751ede0f546b38de500a239e47b1802d00e61a6c2b48f03216a3c0c2728f74a16b41e479b4f6f9cf23dbc7b14e799aea3dd41ea8d6706fa42ec85a804b07aa359c6f2805100e6043c0158e791eaa3ec476950bb9e060f546b38de50d3615a47ba87571e6d42d671d90a387aa04446b346c78d8e052a7fdc4d91ff5037e26680dea1370114061508d8092135c1188162a117011c199508789aa0ce283dc4c11b3d41be26c804d0671419e36c81f8a0c3138c1b4802b209b13047ec50318982137c4ca8d9ea057009c02880729ff7013419b4ff7804e137c7ecd04d00e53dce7ba83d51ace0dec7b94fc3872e0c9a7dcc1e107713ec60638f9d84520362744c4df077a3a227bcc04b0df11c56194832708b60f6c1d187150e553dde274906e9edf0f546b3836f1ee53b5611481629d2f133419341b7899a06da273c4e7004e3a5a75fc3910a253ae60ff825c9d4b01cc74ed03502dd3a5e1de90269d1b0d8427e4d759e6e35d47ba4e89a1d20d02742c3271f6613f26fec0591d71367e01881b3201d35c626b816287ab0f547814a9583f240c428143d5952a0f541bf8f751bfa367c6b84db5886a10321eaca9500ce36d41ea8ed31d0700fc03f4e81857e3e82722c097076537f654a80671b6a0f54769803f218136d61ea8ed303163d5254aca951ede0f5476980bf018237947b98d9b00b60d7c1df8f7509c60d04356870b1ec61c847fb86c8952b3dbc1aa8f371eea3dcc27180bf1bca016c1df83410e1e1d2c54a8d7582fe3c0a54ac3d51da61d6c7bc868f1ea926567ea874709f90f5605f8f731e6e265473c8dfd1bca35d41ea8f37084e10a47818a951ee90f561ea80591e050f560328e4507aa0efc1e18db51edd0f567ba8f3706ee0f5438e85691fd63c0a73fc0c10769265606089949c8b0d541bf8f6f1eea37fe1df8fd8932b37946ba89951ee6010479b86f91ef23dd478183770bf62a524cacf371b3606cc0a281c901ca35d41bf807d1ede103c7ba83f5030a26526bacf630072133479b80bf018237947b98d9b06d606cc1ce80811ae937f60c28f749b3f0d5479b837f1ec63dd47b9817f1b3d371e1fa835f06853716266900f1f6e0ca26e0c4d902c536ee14b81ca9b7313640b04db7807e05726dac7071eed367e27280bb0d56366a6b8cf631ae237941e08f3681bf00e406f814a878313941e04d7182fe3cda1dcc4e5030205ba1d9c3b308720ee26b6c4ef00c207641de8dfe9ad314cc2b7496f89c60d841a0870b20221c843a290608d571aac346477d80be439a3bac11f02711c2616e830e8d5b00cc1ce802f87a61c7c38e871b202200ba280c05b1ada076c85a44b983fe08ca184c1ab096d07ee267860e81cf3ecc28140c58e8e13e2054c227061209fa002c0a91b62073c0028e83018a) (ReplayFast.packedGroup 6 0x2c1e03087668a0302041e285008643061483d40e1976a0524151811b05220474070832115fe2c7c2688fdb038a2c3c0c2907b20623f5459987470a122c1c2fd8b37167e18bc2b6853e960f047408d8fdb161e06142814321976a06241908b0716ba140c01381890e96417c039805318712c1e5da8189023604747ed8b07169a130401585030e8e3f540a5820b021e04445a58b4716fb012c8244b07960e047408d8fdb031238ec013807300a6301a583c18920f63f5467e4321976a06240a4811b023a17ec2fc83211fb62df45838b75184a359c0298c5096fb06245bc8c291ace014c62a4b07823a046c7ed81890df62df46168d6700a63162190ccb119721bec65a40e1976a052407085fb0bf22c1c0c48320960f2cdc59f86fb16750c860a48bb501c231d4583871b0e8e43945da814901c231d4583871b0e8e43742fc85fb0642137427184e50292341463d8c870ada0e2c68c8351180531d62fc85fb0d3a417c38d874b21ba341463a84dd09ca332c2b68d1918b23452665c4bf199534166848d0d0df63412815c0550685038607081891c7603840c480e7160d33f63a38502990f31547f88c0321b62fee0878bfa9807043c6014b07831200b4397906b160e2d643468c86960f01cc0298c5121522eba070caff163603840bf8b1281c303842728b1281c300cc25f811b09fe12543a38b070e363f548358d9f166e2c3c116804901c1332e016908f064e0e5c6658d051a22436c68a4ccb899e316468490d31a31316637d8c5898f7333c66986fb19952ed662e8c6d023604645da8103020208fc12b8c3118f633f48b59167205617e40b8916500a61d1c58b871b214933f6225844508120c6c63d85f9023604748b68023027e302c260817b02e2014c02c8b17017e2e325dacbe722c633f45da516d86ee31a28b5c37d06e22c5c0208c60a2cf05ec0c08c0b007e2c5a8b1cbe722c600f45dac10d1769458e8b18be6a2cb13842fc84fea2c7043c58b50a5808200f4630872f17694226605817b186140ae25f84c118c201346054cfd8236036a5eac1910f111a8e1b686aa8b27046c08e90a4873313242c941b78952150a0a4c399036e1a8c630804d0082302c58b8149030e31b20a4c399036e31c45aa86a318c2013460581bb00822c5c01281490d861b14353905f18da31a41cf837b011a001c03946a3836e2d5463883990d4606ec605803f00922c5c0888bb48d4710f42278321076e06dc5aa8c7107420a4415181cb111506de351839919fa2cbc01f8c1f17aa32ac5b68025205606dc675836d19b540ae0c28cea836f367c3628fd7036d33f6351839917aa32ac0128ceb03120dd467e9163189133f6351839917aa32ac5b68ceb06ea06245d1902b0d3a1c6c3468cda836f06dc66d4bd58082012c597811117a91c66040808c8d470a4415181cb07321a8c38c844f087a33f41da8b2703720e7c4454cfd8e32113c21e8041076e010467e4719804a2bfc020803f16ba1c645a68b69030a1ce43628fd71f562d92351c3990d4642240248111168d422635180710732009438c8b4d098e060c8b28719201e2d327ecc055097606241b484e31fb11a8e0dc807107321a8c1cf908919ae01340c481cf20f6459636186d903f2074441b80c28d47113c21e83b505220a8c0e586a2a2c7014c2728ea4a0cf0d541bd8f55198135ee1d08d7aa04701c40614cfda1121a8a5d2c7551fae0c9a3c7d0670d851a8e0dc888a894b0764274805303f2408c0b74399823604741cc86a3027e12940118ba50f1e06e48b28b688f1f0a8c14c8cfd03d231240ec878e98eb100c8724ba585220a8c0e586a3094a0e6414c81e90fde047408c80b917491c6663a916316d91a8e351839905220a8c0e5829903d220dc5d287ef18ea1c645b64c75836606e460f4ba5974a076c0eb8c4c974b113c222843d08962e240ec8ba4906f047408c80b88d470e6414882a303960a6408e811918e22d5463a8c0b037607a461887ef03c202e45c6439985220a8c0e5844f087a0e646388b55094a0ed460581bb0ff60e7c63444a596aa31c414882a30396113c08d843d023a04fc7ed84a500460edc630817506360e84262803318ca45ac41b832700fa1c1458b86a322cd45ae1ad8c6ca2d330e40eb8b928e332d445a18b4d03ae06d43f744a5823604748b4439987320a4415181cb089e046c21e811d0e3206d40dc8b4d027e3f6c01183b716ba0c6c2528b6102c242245b28357106e01f41c24ea5823a046405c81d11d4945a60b0813f094a008a38cc2910546072c1cc8719087a113c1db90890ff5458616682f88ff7046c08e87f90ff6008a844d089073e0e6c5ae508996ca0e84651471985220a8c0e5811b023a0c643c58022878f0f1c0c2817f180d0f1e60d817718890e6614882a30396113c08d843d023a2db46248399004604fc2538c1f036605dc3e883c719561c641da83348e3312cc25784b50236047403e91608dd30dfc0c843c785220a8c0e5813f183e2db40d9844f087a0c841db91690ff10e6614882a3039631245b68547023a046418c831b1956331401984ef00c20e6460f81b3099a05dc80783c70d7d0e662528161073233aa1e3c56920f205bc8448ba2873305d4624831b198a01842778319195600cc57a82a3022a0a641ad84bf22d63f5c3878329064e1a341a0834308b6)) (q (ReplayFast.packedGroup 6 0x33141b08cea8ec705245b68045027e046c08e8fdb00460c6c6558357198905ae0a480bd16d905263b18c4902d62cbc0a4817d18e10526675816b165e009c02980730d3640442b4869d0e3623c40a48ba302360474272868d21c632ac7ed806b00d233140528bf891e305ac597802702922bd408a8c1f19d60dec0c384c11892014c7fb80731ace35d23b1c16b09d303bc597416b82922e8c04488f0829302240b58b2f09d20efc6628067029113a6624809d05460a6463881e703ae229a24dc39d06ae01dc53e416b813a022481140ef86f633aa051c1e109d20f0c3b1400d827a1aa42b4816f02d6028c24d80ef001927de0bc837b09ca41324cec0b10119266e23d812491e3018c0a4483780d620da41fc36320cd20e625d818109f9205663483bd18c9204e7c182f88ff71fec61e817f198120465cf817f17111fee4088cd7077e1fea408c17f0fde31023fdc7fb114d1fbe1b08dfe8fa71f4c618818918891f4e0be818118d91e3e23d90e71efe3ffa3a1c37b19791aae0eb898e8d3f0d8c27343fb83b2432c7bb429f811a1a7c581806b16462c4c277806916162bfc58b804f00362cac0bf829f03b22ccc59383610e821aac59d8b1f09e20fec2848743166e12f474687450ad240444db8343163608fc1f88da9167d0fee046869f160601ac5918b2b164e0d8458b8aff089e0a8c148843d03962cbc1da81b9073e0e24502429f96062c4c58b8b2b02fe01ac59184ef00d2013c00d816f0d961b342b4871b0db21d143528b2f01620a7c1fd8b2702fe13bc7468d6d0d1a12f45998b1f166e1424278874287f72c8c1b08b26853f2c2c5898b23088a0a6414f844b1676098c20983fb048e288a352c1b903f11a7e04e80c28923046c0148cb51f3a2d1a1a5c039099a0d2c6cf434f89220dc41a74491993e0d94653434f86b233021a5cfb7064d03863c78320800f0e74003408d8d4a0d3c14882a3102a0714070808d176a05243e98491078e1fbc01881b30ff60c8436186c50d4e3f5c1a5868d22d10d2e26880410d3e01f419a83970e322e5c020859306951fee5cf81d718891fbe60381d71709124614c82a303ce1e340708bb50fa60a6415181e7069e0a4440a81c5011a113c08d843d023a1fdc1d887ef0922008c1e387fb0366304c1b68c1a8ff701e44c747f78236047418c804100451fbe0708bb505320a8c0f3834f102a0234227811b087a04741d8849100460f1c03d807913311f4e14c82a303ce0d3c40a80e1011a2ed45b08b5116862d340bb81d70fa51f8632a86388fa70c6c08d811d0fa6164c0118fd300fa1f523e9c44f087a01041d8807b00f226744cc83cb13350d3e40a80e1011a2ed4151811b053204743e986a503ce0d3c5a88b43169a05dc1df81d7133a204c03c8022869f0a6415186a503ce113c3e98291102a0714070808d176a052421e87ef0fc20ec4408839d0fee0d3c0d9807b14090d3e603834f170a13bc1df808103ae42da3fbc11b023a008c3fd88f1107d1f8614c82a303ce1fbc08d811d0082008c1e387e100fa1fdc47888388fc31f443f088f183660efc5c247ef86ae204402087ee9023304c5c98c3903660efc0eb89f68fdf0d5488e47d38d4a0a8c40a844f087a0c641d880e1176a0a640f387d30fde0f1c4088c451872138c1b086aa902b03840468bb5089e0a8c08d8299087a047409f8fdb007e0ec401184910d4a079c3e987ef102231145c48c3906c20efc02d86ac902313bc0eb8b9306ae2e7c0bf86aa8fdf204440a839d077e2e4a3e9cb5116861d3e1df81d710291a9605f808c89230c6c0468bb516c2327c1ce80bf063630f4151829903ce2e5c0eb881081c3023408d811d01c232f418d8491027e00fc011449198822d940468bb505460a4414c81c5039e06cc0bb80bf03ce2e6c0eb898f00f21fba070cc41011a2ed4070849102fe335a248cb65011a2ed424881488d3f046c08e87d10fa6008a248c4ef00c2047408c80b91736020483c90630d960f147ea8cdf0a1212442b2859319ae00fc83d81ce892315b467340e185460a6405f81e6811b2ed4070874f0921001e1ab803307a61ab438f80070d4a0232248c44f023610f408e8b691656335c66083630d3e12440d988f089232da45958cd719821a7c1b1844f023610f408e849111e3306c7ed83b1070a23c2248c69f00aa0d8c013818300e63c0c34e84910d4a1c645cf8ea518891a7e02a8363004e046c08e8119073a329c7ed8c1b030606cc0398f030d3e124436c9027077e43245cf4d058b32160267ec1190271332e0e2854098eb01cc81a8f768e9f0cec0708bb5023604745b48b2b19ae3114013817d00a6332c677874f194e3f6c60d80c320ce3c0c2488ea48e9f014c0be8027073a0dbc039869d0d361c6c2b4832709221d3c0b78c75173d332e029817d004e046c08e81d91eee1b3436786d920be07e403981b306de306c7ed8ca696bb009c0168b5c997340240464cb58056009c5a64cb18ad21d3c5cf4c7b80aa40943b440e198f603841aa8cb1164e0d8462c8b229963038463d835506f60da462c8cbc98f7038408d811d18f63f6c643cc8706ea0dec6514c87964e0db458f4c7b81c22ed463d8377164d31ee0c4837b16ca337c0e781b320f61b0c36c81f903b2310263ac1d1106d31667aa80c2985b014c61e4c25993e304c601c05520c1) (ReplayFast.packedGroup 6 0x31140298491022a329c0168071029203bc0a2807318361a7426987630386059438d8195045208ac5e8809f19e50d4e0128c4500a612446368115194e00b40a480ef023a0d4c007806b028a2e7c0398c1b0d3a1a6c0e1871b0ad2026c83c839720a50d4e18d80250922046c08e8353183604fc022802286a712440128c450292014c08a8ca7005a01cc34e8fd50e3613340a283290296010c06b8bd0828b045465384cd005a052408e80730e9e1a740d6871b1f86026a08ac0ef009f13440238616804b124403880ef023a05140278025005a00ac3a1809b03860d4a027c145022a052439d804f00d631a438a8c408e770514620805318d205242728ea50e2b2e6c3508756889f014c3b341458922113c021814502921c54039805302222eba38ac491089e01140218047002a051408a814920be1d2c38a873b00a627da39dd05f0e961a7438d831b029203bc61c8a23175e1424279809f21ca314427084cf18aa15ec25b47159826301c362c4bf08e3139427e444f828a045418d8491029203bc08d811d089e0e5c1d684710d8a01cc34e869b0e3615a438a900b182630e409f8757004601ac39d46c5823604740278053004604fc603447189220514227814908e203bc1d6839702921a7482f871b0e96402c85a8c38889f04540a284910292047404d81ad089e1ce4362905f08e301cc0298051017a2e22227c0ef023a026c0e181491816301c02984e500e61a6c82f85690e961d5c1dc90e5089d0516248807101de0094016802b005220440a2444f8e76074441b414598262f0c2698763038605941148194822b12440a480ef022a0094016802b005205141d68c251786134c0e18165045232020a2c11d0136070c2274115828a11c40a480ef197a0154039869d0e3604541cb8a7d0e8504560a4805500e61a747ea871b01de022408e809b035a070c39c8115089f3b04609414588e205240a2869d00e6015402880bd172d0516044814901de113c222843d0896047438d8fd5102a05148058397013606b40e18739022a3b0a40ac0ef1023134430bc3ad067105160a480ef184a327c0a284e3204e02f41df873a88e30114021804701120524238869d00e601546164471829230947ea871b029212fc19481151792305c06b814a822b12fc1888149022a01542718073204e1a6c82f90110e960d0c23886170c322bbc09d868a8e2b0e5c1d68c6920163182238c47109c612fc7468327071e1c523a1c3ad19451cee08e8b93170a0eb40e1809a89cf014c00780251d4912460a4881109221d0c39d8b51187a31342738c408e7705240469023092220443a1873b00d220545ae802700522d545b08aff16e22d1c58384bd16b242645ba481589ca0234027814900e61a6c2b483b9107e07646328815204d20fe046806917f51cee046804f18da2da46228cef004e31d2248ca2d01de1424046902300d220440a4883f133a12446608c4517ea1d040b58cf689232044811883f011a013c00781490e761b3c82f849100e51cee0a48811204628b44ce80ef0a120234034909702d61cec61e8bef20b6333a39dc08d204601a4027873a907f20fc66b8369197928b60778509011a408c0348811009e28b458580b115e92c2e046881100360074038814901de12dc26884d3070a1d0c0c8886e945b0524278873b19822d8461e8bef197a333c013837b0d42416a39dc14915fe009c39d8a2d188a2fd43a08cf68e7713741b48c0300e61a6c82f90110e96140c27e85f3097a1cec5f18bf30ede2ffa39dc73b1852344464b822b22a52bfe5b48b4b16a22de41b4874095eb02340078af50923009c2488b5895eb0524046804f1022408c03480ef0ada334c57a8a2d188a42f45fa40a58ad2404405289b695eb12ac077856d0a1202340278149088a0a641b484e300e6417c3a5856b09fa18ec25e857b1a2929f625f83268e871d0c1b48a2d86c6335a3a1c7431981204604680711021288e6228c4d21ba30e2408c06b01851f4e62081d71735052607787d3029205d414f8b1716561d8c0c28b0e8ec701143b147fb90221fec59548f18bc6098a348c691219d20464088c4502f2306a408c181030e301a3fdcb1302f62c3a3b1c4d3038605820a4c7630292322a3b1c14918ba05fc61a44e9817602320a4c149078e01945f18be702fe2fd224dc27f0c5e08ea0a4c149001e00ec046434f81b608ea0a4c149069d0f1e060808c869f0f1c8448c6c829305d4269816302c2070c0a4808d00ee44720b5c4f10ac905260e1808d00ee05ac046806700c605220b5c44f087a0ec4046806300ce31a45c68b5518c231941df849a82930a6415181e7011a013c408814909121fea0a4c0e5088a112c08c8cfd04ca102c1a7805c81df336c077814901822db2077cb2f01de13a460f8c71030605ac5d18051005601cc34d856918923fac675474f899a00e4360c6c1201d13a60a48b6d0236047409f8045189213a43b18fdb004632ac18d8cc500c213bc638874f01762cbc016817d1d491d3e0a48b6d023a011408d876318e204fc011831b198a312415182991746079c3a747638ec62fe45118c708ec71d8c66284e9189203940b58ba311e231c2511c763198a13a4624806900ca2e8c597817d1b8523c61518299013a0efc0eb806f03ce01dc516476380da2fe4033810f165d13a6274876300ce)))) (q (q (ReplayFast.packedGroup 6 0xd141c4498181da03a44c04ff38a8e02740f546b18d621ada7f7c0f920a1090e12187709fd7133c29f4fc398ca19127dcc14103d13ea6828806903d53e7688a82489f2344ec16d847b21e93d5e0c38d469e6f08cc6ff81609e073ea40b04ec389a614fa760c5c10c8d3afe0ff85a316d13a96310909099ef12a429f42438ef633dc30a82d3022e3e043bd899b04860274373819903d93a5e07c80f30045371e28a8dc684870b5423d86430486048a5f9c61f17e51f8616085a10fc116162c2868a9d1b0f7c22842fb855e0bea12ec2e704b93a263b8862a98bb11ec16d8f810ef6317271dc2e9226937fe11984d7046d2de60ff8b789b8f30c435a4dc58e8e13ea605c23509a6302a6dcc2b721d936a635b86b1022535d63c086469acf1e0435d8a2294270b645094d65890a04c26a7c48501fa04c26a4c4f50bd1284e36f8a129a8b0b8c332830e9a77155c3264d398af21a42688cd111d3244446a44d119a2206040c38e7a9a5f1d4c3a44d1980c6079a68ac29d043e071a66fc61b057e2e6c0e3843d045618fa10cc2bf0432337a688cd2f02f634ea686c33920de011c0e24d09857e169429b863699fb06240be8eea99ef151c89d4cf387ba17242cd8c1298c30b6c23d8c61227532f616d8cbc99df35146a7817f1ac933ae0ff825899cf16cc0f74cdf837e0aa266dc29d0389329e6538d4499a70c7c2284ccf88ea0b6c57f80f118c133160ff85d104b533060328106997b068c0f38fad013a151c4cd8f7f227532d62e8899c96cb14b45b2425d8bae03f412e4cb181d2092a56ac42b08462b52655c47b1ffd329e69c817b1ac931c60ff8c3d18e1328e16482f8993f0804063823299170ac43144c878bc6194a640c2af112531ee2988669107d31c60ff8f8d05ca18845b44c6d829e07220a9c5a302a60422634c53303911cee36885530e75037629780dc8dbf11dc36f4c65970a1e0a630cf7f0245317632190c3024531560a18b8898a3068c8894c4d8ab61b4236ad13b0daa266a624c4352241311614a8232988318840d382a8987b0afc0ac85a3046930e62a3856e8d671acc3164c318ee618aa05bc11b04023e2205ac0b7016930b6456816710f130a62338450984b169c11b4c1f859a204c5114c1b86562eba60bc29d051e0a8c1844a61853a0a3c11a40b5816a008a4b2ca6101d62592609c2030b011a46348809e981708d411b8801809205823ffc7ff100212da603c2030b363fd2601c45f120d2ffe2e78fee9713080401141e38ca20b5c0f145e18bc22e225fdcbaf001e01047e3838897f3011c1c543099f460c241544bf5961e08ea5f9c20305512fbe101823a97cf0aa47d181a7096d2e6e15f8b9a97c705640e44bd190263ffa5e4cf8305e92f0e00f8106976b059c7744baf87160e040338fc69747068c15f80251f2207125cfc15703912e6e0e38b9784320aa25c9c48705de194a5c6c55f096d2e262ed84b6970b1a6417c4b838aba3afa5bcc2e70551253e35e894e96eb03c45b8c4750245065e0a9819696db2c3c0b0803f07152da612d85d58b96175425b4b65857e05645b0c1a3038d15562aa8559096d1ab61ab86ac96bb18547f9424f86b6093a051c059014520e6272883896b30ac48af4b5586ce31ea5a8c3611d112d362718e8c8997137c763444b897a112a222c4cb08892d2e23d90f6968f0afc8844b43830a40c259fc05f1b8d2cee0c38c02966f014c7dc40a98c0602a2599c0391b89186602c90788a0f1864283464388f6190a57fc2d515fd20fe160883e965f00e474b4b2380c23cda0afc4d702bd2c7e22e912696370dcc847409f806e027a58bc17f1fd52c4e2fc8f568653134c194471589aa1c52587c04d1b711d86026876096170b6c7c0877b08f6190c09185b301ca1032581c47b0ee21de47c0877b0d32049489d81db1fc5190e16d864295ff11cc8744af588fe0ba431d4aef88c2123a53ec66501c528b62ad865d0da1288e23a80eb024527de17281e6933b121c177863a929f0e3c22d8432907f168431b4837857e43bc11a4815857e09d40a790ef2211204615890ec8fa714ec06e475785da156c32647438b9a427239dc2ef090e1b4431d855721390ea61779002874b0b2417a4329808a070c0b24285874a0ea4228424f89c600b425f824f20aa109420e902f0651093e01687470e8a1c6c8088329082e40aa126c24f050a09321dcc0530771037e7ea80de8e2b012c19c44e780ca3f72225c4e10bea13fa222c21102950f060078fd2853f43cc0b740ef80d202e2012c025088a2c9c5958377162e112c581829f029203bc08e84e71626075c1e08feb163e1b341d686d9013613a60d681f889cf2c9c5958377162e0a7c0238b1f07822c4a248c4bf06e21d9a225c02509221116222806309d1111638a83c700ea019403384450896102c14c82a303ce052439d8cbd09ce2fcc1fa899e8e770d7c1bb8cc08e2b05241e382a3088a0a64225811900ce01dc032807503ce102c4cc894f17ce2f8c0eb8b82822b133408a4617812e14f208ac0390229139e3e98c68892302f414f4353818206320a2c039099a403a00ec01d207904561938fb7201d009603880ef092200941aa907d190e009424880ef06aa41f4653836f19ad00962488149004a31b408a8ca7005a31141a98cc1028a13bc029807309ce32c434d4145804a) (q (ReplayFast.packedGroup 6 0xd6c65246d783f21b5c36c85690e922c8c27d84bd18a547560c58c8ca3a7188430e91d09723062c5c88c8ca387310c0308cbe972302fc0c591c318be15a461b8b1717214746279856aa387062c62f8745031605d48e18c8ca39f188430f813f239612dc65484d7013e33d28e6c4f10ad5472e310861f027e0c6426c84b6a38f130c1f4839b064547160e8856aa387188422682a7088610ec09f91c306361b1426c857f23891b1661b86c51905470e8e191c7190a320c25f8b4d1911472627184e5187d471e310861f027e0c6426c84b709e2471664c85f90a05470e6428c91186e35b464451c1998632a41ae8b2ca37f12fc25e8cb28ce70af4339512f82fe018414f503580b205fc0eb829e8b8b19dc139903489d70fcc27585c4a18b139427f434186ae0e6c262834100020c9a14fc4e5053d1b8616682ad03fa0bd437086f09aeb11ec16c86510a9e1aec6ba47198582118c89746cd80ca4312353c6190e321a9c36651bd87220ed28ddc23f0ad226da866c027219944a602990cd82fa01ca81cc4ef20712e961d08033174a43320a6c03902993196033807e94ab31948944a19943229528dcc43f091d46de04b81c8a34b0ae48d2830ea36b0af431b46738ce618e28d4c2cf09162e165c2873ca2cf16848d440dd857a19c406e504b85da1932662c2ad05f1300e1348cc4849f015412747ef80b61fba5c1c2c322cd2afe2368abe8dbf17f4825444583562e0a1f0c45918050a4616c86de806b00d4222420984120f82144c2a3004a145414881ca80af0604144400d80ae0032017c357005d1dbe030876ea36706140bb8ef8a363175c2044b0385962c0a543c419084e10845434a27859e0b2c1648a26a35f109c21089bc9ef308d47bc82328c530adc31451ad803e036a0adc15b09b530c61588c3094470b3451151ab82b2136a8d4c2c10c7d469e2369128a34b0a541458234a34711b41678ff8a343032406d5197827e465a8cfcd11172e46766378b19233706046195199859e2d726a3cd4718bd2d0e1bd8b4296f304645bc4d47963a06246464cfd99fa351a8cbc141038d46562698542a3273fec1d9519181ca103a8c7c515004936660da81b31b3141b6267906d0a85463621089289aa3108420c8a6c9a7b115c22a89049a2b0afc68a4cfd99fa35440bf8d3c9aa333f46a8518b8c0608ea0c6c13f03194626626809aa30f0254011518589a63e120dbc49f036d460e14e828f15a92f9e15f8be6a30307d468850f1857e43c28bfc295051608ea8bec03d047525364a4894ca2f70e84502517985620be27e5c2af056222625cbc223172d3e6e7cd8fcb02f6061c69e4fcb9a62060473e4f9b9d523bac0bc8d509f330a74147823a9a8f3b646a381811e152e262148421084e2a324becfa317120aa2255c4ab093e169a4abc42912ad25661588f9892af10844be494d929a25640f88956902320441588f9a9bff1dcc3994aa989163f2c092495588521084538494b88b2115c22a8aa8929325544a581f3129125560fa81f712a9309611b857b1bfe30925e1c41915a710a42108ad2802f005c5e146e185ae045c3705177961e44dc2d583b28dc33e0437086e70242077412451759f4a18aa8b9c1fd21e525964c0896499630b4c658517189ae16a28b7c26f04c227da8b6c4d70b5d45ae269816482a709d40a9516985de32d48a481068deb0b2437a51678a6e167c31b503d85a640f28b1c11710c1457e26785aea2a73e1c80a507981d241e2358c1130d6204828a6c1811dd13b0616a8ec0a0ab0b9482a4a1993ca051c50c50d1a1a244dc31b513585aa11ec0748da99b52048a898c5d7020542d616e90b4a16f0af416e90b6a24f07847744217855a085a888c2b10c5544262e49108a21b17242e9912aa213174c28f50f783a609222bfc4f50afd43d665585b919631adc3728cb0a1e7066c1598688996307f465850ef856a18b2258c4ab09613fde13790509acf0b6c6b3910c8eef1ddc284909c95cf2b9c7fb8a188fa70b0c3e950ed8586166431c50e985860aa2873c4d30a79436e2b28b92a1230b8c3309090a0130b6c80450d385ca32f27e1c2cf1f850f861f08580a19f0bac25784b30ac23ee2865c4af0966158236acf810ef61b52288c59108ba035c2884abf88e611dc55f50c9855a423a760c4731d81430e06b8920a17b04fc0c750b78cda42d6136830ea15319b484850a58cee424284ec49f0ac5423e16782f88ddb16e43764a6585920b3c532506388ca423a5a5c18f20c60652376c2d5022e11ec5a586ed013a06640f3509985be424613b830ea11f14d4844c59f07c5321e1748c86976f0b74135830e97672ecc5db86889a9f0b9c6a7507b93ee07ac14e9130a0cf419c4fb507985a63e04090809d03cd419e14e9050a0c700fc8a65061838a058e269803f02c541567c0877b18ba0a7436a473f8a2a15d2304c5830c111bd639f86f505e91b5616d86d496eb0b4c5ba50538ee21cc2826c04d1b8140f6078847504964454091503585be0c3a818c1cb038e01146b8502f830a060c6a84c4d808a010c1194b8d8cae31322aec55d171940ae8028f36a04f08dc0248234a04b00f40c6502388f60b6c091499b85b6266a805c04107652b5679b803f04652a5e1aa8b2e95132b545448425152d402617c8f831955400e5c9825707513fde28c8aac9feb) (ReplayFast.packedGroup 6 0x2e440aa84e50652479458c84ad0e8a15a45a8823f0e8240443a38769167212f45d48b2506460d541b88a319ff62c82191cb39047e2fb459e857906361c6c09e86210c3e186c09f8a31239612dc59084d306220fa4598870315ba145c1914a31847e2fb459e8b19054a0a6c27981e9166a291c0ec834514612fb630f861d1a912ea630e806106ca420c81c90a71679291e58c82a5053618740f48b3503b2293c2e08a4696a305b44db81d103b22c948e98b348e832e448f2832902aa17cc3b485fb167112b65c891e50652055427281750c4211341538443087604fc2568b21063213643a085f30ed22ce425e85f509fa2cf42bf8b37a03e2ca23b4c61f0c361da23a0c15502ea140c367c329172205541bb8b28895b2e44194815509ca12b459c817509f717ec80344ad82aa13948f281750c3e186c11591e122e10ca68f2874102aa12b42b4874509f60da40ba832909ca46fc27e432982aa13ec1b484ad0ad21d1402991e502ea472c59b832916a231e2194d1e502aa12b4367905f0ad21d1427d8369166e1c3c81c83f100a6433441c815502ea2fb419485f302aa47940ba861d04ce2ea42f584bd0bea2d34672432998022d3425e8b7706523402600ccdd06522d9a5f6c15502ea140a27dc4ad0ad21d140aa84e523ca05d430f861b09f613643be869d89b20c64310844d054e110c21d813f17da12f434e8ccd06f615fc28185f91a2513ee3a091bf09ca13ec5fe837521c92ff62fd8cb289f7139427d4bed97da0dec27e4bed8c4211341538443087632fc671857f1fc23392256c05302aa05d4256835506f60da45f64bf780a62fb66358b171eee2f166708cbf1eaa2e7234ec4bd19c512b68f2874102ea47940aa869d17ee2ff43a5905f095a014c0ba91e502aa1a745fb874b20be1d148088f77162e1394871823f077207446578b951802416c5f6806923a6328481c83f11fba01cc0148bc4980332bc310861d239a32da5fed1bf02ea11c25fbc4e500a6318c25f874118f22fdc2fd84fe97ef00b486a47418c3e186c115916c8d3b05548f281750c42113430f82a7088610ec30d813f0632136434e874117b215fc63e844b18f208ac8b8860318fd2f663a091cb00a6319c5a88b3718f12d4625e844b18fa13c463b8b5118d52cde26c861f0c361df611585ae8e83472c272805321c608fc3a290110e8231dc27984f118ce31f47f6905b17d2406c5c783bf18d51d0659b8b8f0e96417c0298073004e02f45ab469d80a6055427291e502ea3ddc34e8741045608a46838bd9097a00a4201c4fd080644a23a0c0531eee2c5c5d384d906321394871823f0c42113415384430876187409f877d1a1615fc6648bf1219a2dcc1948cff10721d14808903901da2ff4034874097e31a6c82f90110e9640e428183f10be617aa3bec0531eee2c5c5d391cb0c3e186c2d9905b09ee2ff4035874116e6433482f874b0896140c68385f322e11d060298329010633fc7ed8839018e1d2c5ec905f21ad1a760aa8b17239605d4272805321c6479430f861b09e21d043b790cd0efa1a7441c844b17522fdc1948bf116ed2fde30f861b1a022fc66f2917097531364310861b0456053c6808b77075a150a34ec15502ea4794272805321c62c5c8e584f10e8208fc3a290110d391df602990cd047e2ea45bd807300522f74114832907aa20e43a2901120720fc40768e7918011dbe272861f0c361a6c82f90110e9640e428184fd0be616ec25e87691a251d068e584f109e62c5c30f861b1732334482d8bf10e82417c3a5844b0a0633342f98769845645c23a0c06900a643340398b630052020c7b98bca8d3b40e41f884e50efa04443b48c0117ba39e45d444ad805a44a20aac69d23ca2e445968c4700a631bc0ba815519e23ddc36783fb20be06b4039802d005232a45e982290ec105565c88cd90d3a055462381751b8612b42798f5523960e2a256cc6f172205d466184ad239647ac3b78cf8895b330c2778c6f17222cb40298175027e12b42788cf90e822fdc3b7804d208a44a4769869aa08b01a4013802916d641145e9476f998613bc5968cd900a618746548385005a44a43b7869b153215a480890e30b8240e26e1cc4718de1884152829b0c3a079c5d0856b1b8631d62798cc28d3b2e44596869d20e632a234ec3551ff505560aa8bf71722043c5964155a3ca09bc13a8c4717222cb4637817523de32a40168c7520e644a418d8b91165a014c0ba86210c3e04fc34e869b0e3615a47bb8cf109e612dc8e7815520922f4a839c36f19b131d65968ca9005a311c6378cc3238231d4277802d00a61874894869b0ad240440b7903903a20fc4839876919f131d6623805318de31d467851ef8ec247bc3008cfaa3df311c8f68cc300a631bc67c91ef16d633641b190cd1b861a6c5d0901ba02240e41f8901aa3df47b4661804d063204fc6378cd906c6370c5d080690106008c0638bd300522d528f6d1cb09e633c40d6805307f631ba73cc069018e39e28f5c61f0c3a179c2f483f1047e3b267649038a3d3188422682a7088610ec65b8ca1063615fa8f3c02700522d22769c569202226dc0b78ed3068547965c88194a3c70e8419351e18be6401a8efc5c1193147761b28c84a3ab0dc41bb8ca497232e440c591d523b70ddc64451d98bf232628ebd1d706c20db465051d7997e))) (q (q (ReplayFast.packedGroup 6 0x338c2fd8ca519b212fc03180890e8e1c6c3ef8b6718d640d405e8b9c8113139427c40458c3e186c26b877d1911001e66c836100c601145b3809f19ba02240038ce281130224644409f8c42186c8ca40898bf6329425f87df0e361d1c1d08ce90112180467284e109f1022650681b918d5011666c8ca500c6042c02285ab02c2082c26b8ce30bf632241148bcd097e027c348871b09320312001c00302b23364635817f1885001e085815f1911000e277810b00060e6c1ce8007146233b2003c00709de000c1cd839d0112042c05387630ada2dfa053c4ef00060e6c0ac8c7302fe312a044c3610b7e33b4264802e8007001c27783610676018c00185bf011200bc6378a81070a02ec67d8b6b0d5a13a2044c361000616fc003833b00c6042c15282930c3a00bc26480890396029c01f8f02814f0e14540402f854a0a6c30e81e70acd000e031810b06ba000c3b18b6b070613245a2400386ba13bc0ac80630bde33b46378b6b00062e84623817d01762cb2001c4c500b60efc1e9802f0e3e1c7400187510e3640443548341014e125c0f8851a8bdf0d740ac806309920e0c28044c982b227c42648c33031202ec58a44c982b206040bf80bb16310e0e1df876d07050d7600384ef02b20d742f7857500c6187c6398c6f098a1f7c26486fd0be630cc808818120722c6462f83f10d1e424c81045ef86ba13bc003815906c2018c2ba84e90be61ab4346817f0e021c841eb84890bde0c3461b46ad8be6022415282930396187c30e8ced098a1f7c0dc86fd1422311c808903907e216dc8498cf889d30224152829303960cec2648ced03720e04502435d89de001c031856d06ba33ec264c4e321010d76269815918b60d740c084e886bb316c0ac8c7f02fe2cb42f9815900c6042c0bf8c8d0d1e0da467a835d17a6132467c451780b60efc356450197422e3c0bf8b8a800f001c678800702b231dc0bf8c4e800f0d8427783bd000e145c28085bf8c42186c87340078ade13bc1de810b0ec60d84310861b09a6150c0d6800702b216fc1ce89f196ae05fc5a945bf89de0ef4085876306c2188430d84d30a8606b400384bf00c627c4193871b0b7d001e0038b6a93e3134c0858763006e00cc5a489cf86d22d6a2dfc3bd00c61c7c1e94501854a0a6c0f485008a2f0e6c54f4501989631cc0ec8a3c89df32a40ac8c3b02fe318a1c1c05b077e3fb20acc38306c20cec031810b0c42186c0ac8cad0ec6134c29e8b5f18c613bc1c28517195e140405f8b9489df13bc28bc56d197513be5238ca482b30e0c1b080630216186c30e813f1952138c25d84fd0e8a16fc4e389b90a3226440ac84ef0a2d0566031810b0c36135c0ac84ad196516fe19d83808a2f32dc61d90110ad20c4c09e89b7207216fc2e0868b13e2145c4e74a47995e0ef44dd438387060cec031810b07d60e044de4a318ec62daa364c10b1a021d8c5bb43838d920e0c7b18c888fbf00cc8f146c987061f7c36448719ada33fa3efc39d07363d8c5ad810b0ec6323a367c0c116dd1b261b0810b10e10e0e1b0833b00c6042c5e686c913722f044e5838307d21a3c5ed46c982160e6c1ce858597ae1d8c5a4424f89ae093a2a6c3f318ad13be80885690c42187c30e87df139212dc2788c3b195e1d642a78b22899332a42648c4700c213bc09e83130c3618741f7809f0dfa15a480886c920721d6427883f119e217ac11f81730a9e153456f858515c11b2630f861d0bce0fc481c8c4689d305f463744ad938e26f42c889a4878b18742b3436980923b521aeccfb0bea345a127c61f0c36169a031c35500c60da4364824f078a0d8c1ae8ca4878b2ca41ab8b20849f018c1aa83690d92093c5928ca106de32fa1b4c3551ff60d86085844d08760ec43b183ae8653407c5948369197d018e127806323ae330c127806323ae12b2031c329049e0d540858b0f0d9206b414d82a500c6079c149861d2202159c1b08cbf173230fc6338cc9078613a21b0c29b054a079c30e856706c20f12274c1d714790f1614d82a503ce31bc30e8567078a310c5c58c4f077e076c51e43c58c3a159c1e28b9d174e07641de8a3c878b18742b38cf103ae0f1451e436186c231ac5ce8c4307f63382256cca906ae3362194c3550959093e1aa832909d2042c127432986521b3c6548769988e042c5878c6f02fa47b2367c32906aa0dec36747418be617d4641876919651b3e7fd8ca489d30ca41aa8a30895b042c74143fb82fe01641fd432986e2042c8398b2d06aa093e0338e8282ab00b47d5410b821605545c88b15065230ec8f2817501ce093c61f40e786360dd4310844d054e110c21d813f095a315c2bf84d718a62c6c2fd80e6895b0dd425f802d0c3e186c27085f922ca12543a38bb10e3608a4835916d18a50ca65c8810b162a4794191c04d021e04445f28fb11761042e0aa8b9106520c8c59b8329172205540ba84ad0e8a15a458c8323164a01847bb8b351646074427484f1167a416c58684e5162e2c145a8823f2022042c81c44e98c4218742b543238e820ca45c88155095a1d142b484e502ea188430f813f06361b3c19184f323a6472c25b81d11642135c0b7800907d22ce2191c32917222cd45a08b9123ca0ca458c8175095a1d142b48f770002076419182750d9e1d2436c87470e36180c59c906b164213a43b0432382ea) (ReplayFast.packedGroup 6 0x33d45e9906f07da14cc0ac80bf005d05666238c6f054a0a6c0f48cf103b229020aac533191d001e000815502b2001c3b48cc2800f00040ac815f064600048e5810b209a0564003815f0456055400184dd00c6014c153807320be1d2c34e415982160004826815f0456055458781ad2396018c5928b3909e62c645968b15166a17ec0bf81591529057e58e81550006042c6478763190a00048e584dd00c613cc0af8c5f19220e0c61b415582aa31bc031800123960554596800309ba042c587861d049e33b4623876302be02240e885670a6641ba127cc4700c605f46b68cf082ab018c0aa824f16322c5459a817f1ad9093e19d8001239613dc001810b209a018c30e8055000e093c1938073004e0c4c3b1887118e50c9e34d91bb17e10c4e5ab8d6d16e5093e001810b1896313c3b1869f16a5055600180012396042c82684f102aa001c1278c4b18ae1d8c0af8b54849f042c000904d000e015419d800300c60a9c1278c5f0d422f62127c063049e44a2153c00109b2042c014815f0ec62f5c1b48c8e849f00048e584f100c61a6c82f856920221d2c4db90390a0616ec3b78c9882bf000426c810b004e273c8f341558002472c27885470626000c26e810b209a082c58781ad09b2018c3088aed16322c5459e813d02fe2c74115836916722c242bc85f5089612f436b87470e8a074c3ae8703202216542cb90390eb211741f283f90776141c39540e787da2aea053c40b0bd500b6279856e800f01c415282a70536351c0c4919e8007000428a810b161e0a9414981cb02160004587809720dd0006001815f0002001c031802d0976029c6318c3b00a60d043b381d123a632ba053c0070006018c000815f005a055438d8747107230cc0c480e70d8900b66548c6f188e00b4262839b014e0c9a001c00100c6000c6568ced005a12fc6258c73013f060427284028007093c0af831b0002001c1b080630216187c09f87630b7e027c89584f300060e745b58b7316ae2d4c25f844e800704fc0af84d30002000c0318ca9092247a46318c3b0e82014c3b2438383b20222127c00100e20e2c1b08063021626e41278001233631ba127c001031205f4623415f800201c400383610006018c0858ca119860e140af8cc70ec62d8c633839d031226e20afc0031942330c003800100e20e141b0806302160e6c4dc818918cd00060018001164a000c0038ca11986319c0af80c116c5057e61f91c9092d0006003810b02be0e0c0008b3116421d8c24c8b011632137c24b8b148003000424884990d9e00042488499049e12fc003868d0e361d1c03184f90993139462544998636001c08586210c3e04fc3b184d3096e13742798b7318ee313c24bc17f0d45124618d86210c3e04fc6568caf09a613cc25b400186c2000c031813f000232b4269809f23d2318c0d68c3b0e8205fc0ec8a948003137c0038063021612fc12784f90e8e1c6c346872f00021b2484685848003018c26f8007097e093c27c87470e361a34085906b00021b3c3b18b5709222d4a127c31b06c2187c09f85f3049e17ec2fc8d011a2616fc04f84f522550e0e0af831b000e0d84031810b0c420a9430f829b027e33b4654876309a62dac25b8c6f073a311c2798cf103d207645158345146a105c519415f80c6057c1c18497195202fc5d080c118de35ec5b54497892e32bc09f861f0c420c6c27984b709ae12ec0318bfd1876139427c87490db2318c25d903502fe2e548e980bb03a21a945af4497800e0e6c25d851506360d84031810b0c42187c09f849909e612dc26b84c91866314c8e383e90bf6132c38089cb154a2a9c24b87530aea19dc28d81f714d1132627284c902fe31e4265d1c70bf61c6c3a38ec68993139427984bb0c42187427e87470e363eac00091c5053d12666278c770ade05fc4e6438382be0c6c00380630c42187c09f8b2d166a2c8425d84f3096e135c59c85fb07063b1c3a3871b1f56000458a8b1902fe0a7c0e891d287072cb42728b1482bf057c58c800702be2c841cd85470a2a0d84152829b02b215bc0f48a3682bf001c2a3851506c2018c0858383097612642b784cb07362e9427780bb0992135c0af8b7689df27342a382a5053607b451b81db0a01132e25d84cb09d302ec5ca90351875132e28a82a50526072c5af839f0372282a24cc00706c2132c26b849882bf057c8e344998a8e1454631856f18f20e6c24c44cb807e001c2a3851506c2042c14d861d02c2318c2b78fad07362acc51b854f153d132601f810b02c206b425d80070006018c09f84c923d22d7c3a0839f099634bc28244c9807e042c0b081ad08860c6c09f843b0c421134153857f09be12ec0038063073614143aa87511fae1d1c3468ec70bf22dea1c1c0070a2a32a41cd8c6f1952151c1b0856f0706135c67a849987d22a921c1c06306c22a042a3810b05362db46238fad03b228da1a0c18106810d760c4919a8683014c14f416d8bf632520afc71b0bf61d1c265415983b22c52062c9bb0a8e153c0f48998814f40cc894408982fa014c74e9128808b41ac7d984fa800f000c031810b0c420a94226861f054e110c14d843b0c36187409f8361197e329418d8cd9000e011466e84d30a7a44ac2bf8c6b09ba13cc62181e919ca33840bf81d921ba268c4cc8745068a15a44cf85c102d901166218cd9008a)) (q (ReplayFast.packedGroup 6 0x6d41cd87f886b713948ea8c43073620d201bc043099210ec22683af00020a9414981c70c060d6c01b84e523aa310c1cd8a05036a30221adc001054a0a4c0e38c1d19b206d41cd836b140900de262843b089a0ebc00082a50526071c01b835b06da0dd40e78709165200e40c287390d7e1b0c2b4875313960e845b380bb0c322e724e5c7090a0a2f1430cc619188500de2628001132a073c1cd8a0503722d3c01b818901822c4201bc0010c363a1401b90fb175926562628039036a2652264c0010c3633746108ced007213340c2836d1396180c26490e50e8e3f540a5820b0a89272e6768d01099200046108039008926ee0dc8b4e937305dc0c18b1489c32b04522854f15c9010e0218cfa876f05dc63f417180824172021cc5b008633540b88d0f06ca000461784c109c105c60218cd518b60d940008c2f098205ec03081711a364594838908282e301840008c2f02f60d9427184c109e247ac2f990c502e21d1411f9011076d13865838c7e839b133c2d34043800230bc0218cfb02f6316a06fc1d901c1010e4dc8d1b08860a6c1508449137632ec0218c05081a0fdc62d8263048e296c1b88cfa808726ec4dc8d1b19f600046178cbb0072327430f861b09c217e41b88045092a401c68b8bdf0e8e08b406380df0086457c0e649bb9372346c0008c2f19f613044dd91650e8a15a44e58c0520b6316a4e5c9b91a3633ec0008c2f098226ec8b287450ad21d1c7ea89cb168200046178d1b19f613048b287471faa00ac0a5820b02222df45ef49cb800230bc62d8c7f162e0c845d580bb16fd26ee67d837719d126e627a89b920ca2d024dcc351021e30121dbc4f10c3e18742f883f106860d9467d41cd9976340c0008c2f054a1134149843b16fe07341db81bb22f526c614e828f0465268e0268b0f1d023702070c18503660382436c3190122461a039c07310d9267e4cf89d7083227524cfc421082e277a4a7cd51129d170e00985c2929f29bc20b8a7490e30a447bf865090731bc48b047e19f02288a3efc699092d1e7605982eb1f911df616791788edf0bac870476d88fe192a3b4c2e907291d4616e87508ecb09947f2475d9bae449c79c47598cb6038a3aac66d107d1d461328eb88e9311643144741994e05e40c38f008e5f0c3478546c9a0b21b240c281771dd51cae33b860c8e3f0af4854464d85c6193238ec1bb03663ca238dc001182a0fa461347098002073c0da8c6a8ce70a9433946eb830605dc0c28d3e8daf39f4748817d1a611b3e0c28f528d933b640bd8f0a8d8b2f2451145078572141a360c1b51af91ab675186a99da205fc74746a585aa2d72351c4bf0072061474246a1813a3e4234ed17522751a6e32d87d28ce700040e345f5858244b22ddc2b90b7517be1e6848a8b7f0bbc8a445bb84e60c3a1b0c26506c116ae622830e8b2b0b0c298863683c7066c05081e28b0b14c45b0457f9f0e45821edc479022e0f6c4a78a228a9b0ab460f451b85da3eb2283c2650e11140e1588c1e8a0311943f044fd858208da27dc58912b113be0fe85bb2079126674f8e8b02fa34da24bc2b11945124616e8258889f0ba4601434b88c611fc32c848e8637025c1d8431986360c641c0834b0f39112e23e8408882311f420544039e423a540dd8d8487f30b7c80e434b87f20d641b5834a87f30c6c18c83f91eb60ddc7ac43f986ca0d7c7ae43e788c60f9623e848e877b0ba483d43bb86ce0df41b98f5a8707120c2284361857235121a5c31b06323d641b88f66868308fc2f44327864e355c1af8d58864f0dac1ac8d5c86470aec848431385721712153c03b17f1093e284850b03d901ce06b887480a301441bd807282db015401586c082bf0e741a541598ade0724504410b8a12427429e40639f7a118c09c400388c619ca000c00319120564001810b0002413410591cb09b22c3c031822b06d2338c5e6906f07da336425e815f1ad2248a0afc4f309e232fc8e1824f19c90566001800102164134644822b19c617ec66c41558ba61022073c32718bd001e63383f318f9000e000906f09b2001c20881592396042c58782a50536000c0f484f71ad205540738c6718ee0ef462f8abb0d1e0da463c83ed177105562d9861b0c3a27ac4e889a102aa153c2e98fc113ce17ec68340e782160004587815920de000c6b484d9000e10440bf8327187e313c3478369077a314c0738bb082ab184430d861d13b227ac4f489d11342278422e84770a9e0b641ed8cc915ee191c1dd86ea8007110c00084d9000e104422491cb09e2102483781590006042c587829b0c3a0a840af8155062642341b4816d04b6182c62f832713ce278c4d989ef0a6617041ea415f8886000426c8007082211248e584f1081241bc0ac800309ba042c826820b161e018c1528293054e1a3c62f910102bd0556221800109b2001c2088449081241bc0ac800302162c3c14d82a107ce0fb4191868f04b6317c0aa861b0c3a0c9c4f089b113d627a457f8fa50c490c9e0bf8c3686272f2c5dc8bd717ba0c4c5d84323999a340463c8d1318a60c4e29983f302fe2782153c2a71a0231e4299815e854f12f42fd82a702be13e42998745198e312c1ea901100c2420a153cc67186631f4030824f8af2420c820859682bf2764568817f0a9a30fa0acc0070006000408584d9161e33b4646868f06d2) (ReplayFast.packedGroup 6 0x1e6378c6b06ee31bc0008c0d186605ec635861f006a011402a8c6701063b241f89093000d020e6378c6b006a011430f861d047e3e9c2fc8c7c80ab00046068c3302f6139430f861d1eaa13cc5c7805921461d142fc856918fa0d048714045806a31bc0008c0d098230cc0bd84e50c3a271454c84ff03221d142b49011008a3b2c63340458c3e01841a189b707e217048498c7c806b31bc0008c0d098230cc0bd84e50a8e17cc301860109fe31e463e87470e8a3f542b4803520b62ee45f48045007a1b3413a9048808b1d2c82f87450ad21d1c7ea8c6f000230342608c3302f62bc4308861b1632064401583b9138e014439c814b03360adc02b40279bfe1bca004c009004e010488e8009004e0104226843b01820ed419940298f861f1c0f887c4804f002401780430002009c014804500aa073c60e80df16210156000805519b233b45968cc3098e060c1b1816c808b00a401786210c36134483e853f0ada01140418cd9165a2dac6618cf103061a7a041c045000201561948185017501160008054805300bc00086210c3600a4268907d0a7e15b40228055839e30745888c19169e308c0c4869e808b06cc5b58b0116762d8a014c0010112042c0148c2119da2cec66340298632042c0628047000206d460e8c1906f6062425d8b4d09c601547ec874512de00a41df8bad170e020c0c88c090fb602947ba8be0804f00240218001004e0114085809f183a06d4676410b80022c440da8b30813f010c0048027008a0224000837b02163084260802b013e312a085c08906f6062400084bb036a064460489c3206a15bc7aa8b8681131c2466e404586760004044810b039e2ca40c2802b008a1ce2085c089000200bc013810b1622061408a8f550ade06444cb411581120004017810b162206145828001054a0a6c0c881e70d562c52085c00101bf0dec0c480bb83222642044c089004e0004310861d183a33b459684c7030600ac80786c30ea61b640fc81d121160e5c28291d119e10226013802f089a10ec1da80c5011233646768b6b073e282c62c856e8113009c062843b089a0ed401780010112037c0c280bb16622c041cf8191132502ee1bd80ba81bf00046108b11169e0e7c1bd8a04818b000406289bb184103160da81b316dd02ee62c815881130cec00081cf16522d9c0c28321008b1afc2b48bf71885009e01780010c42186c268907d0a7e15b40c88045004e073c5b38ce101be310a013c2a5053607a4044817f004d02260008b151812313c5a18b52804f000427280bb018a2c446118b4f06f607640138088818b13040d983c5160102ee4c8898f06f6076459a4045800230745968b6b19e2311c37581b3094900be00082a50526071483e8672801300040048c1d19b232a401781ad008a2cb41b781830e9e014c6234045854a0a4c00080c1038900be0048ca919b20dac004802f0073000401bcc1d02ee311a017c00919520c440008c1d099a00e466c80370086188430f861b005e33c402280bb0a860e5c59786fd0e021c1439086950296082c0858cf507d20312085c6030b51031618c820b0002307409d86210c3e186c30e883b0b5e2a3c54884b719ea161c26e868b0a920f4a05dc001183a133401c8af30c22186c30e84cf0a5633d483583e90e0a2ccc4de8a7f151e2a4434a81af03621ccc0a58771041a45043738a8d05aa09bc52c40458c42186c7f58cf507d22a2a017ccd9000230740af8b6b0c42186c2b68feb19ea00bc1f481911379002601b80430002188430d8009039e329401c81850176338426f80c523aa1a8c1cb8543099e011467140c58002073c0c28ca5007206b439c86c30db2310c0ec81f88177329400081cf0c3618742b680bb16520dd408581ad0a821ddc1cb81d1165e1bf42b480c482170dd42b68001039e00e430d861d022a1ce41cb86bf021615a40e880c58772310a05dc02f00020a9422682930876186c05d4009806e010c00082a5089a0a4c21d861b06b60314004856d005e02ee1d88cca805f02ec017400986da00040048c23030a03041d040098002051400481cd82fe3022004c4df06da12fc00081cd184e1c6c2fd80090ece30220e6c61f0c36180c0e6414589be0db4310861b030a057c35190a3072e1d1c7ea8145035a150c26780c1007201145bb43a18002308c0af8b72818b010c01b835b06da0004152829b0c3a06441d08c09030a270c4e4856d018a313a1d0c36d097e0004152829b02fe270c2b681e9133207646118b350072027a1adc001182a13041ad81b316be30ec1d08b21078b0dec015809e874330ec0008c150982475481a80bb17290d6e0008c1509820d6c590837b0056027c61d435b854a0a4c000835b038a0e846578c3b01760fec5ca43a18ada0f1461d8001182a1304152829b03a2079c7aa8ca123ae44ba1add1d5054a0a6c504856d195e30ec0f481d913e500de01b8ca923aa32a40008c15030a32b40da84c7194a10ec22683af054a0a4c0e38a0513220e7c0c884e916bd00de21d844d075e010c00084c9098a00dc26d835b0742132c0e78ce30e1200e40c287391faa17ec6e244cb874200041b689950996309a1d0c31900020a9414981c70c42187c60e8cd9036a0e6c5028a0b0ff20d5c2b78c75096d0d6e18c843b089a0ebc00082a50526071c310861f09ba12dc1ad8c1d19b2))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec58f444388860a6614c87a488871e9422186750f65110e25384b5041e16bc010801501b21e443dd85911c790a6606b8790841f1e943358463082e0f943d441d388c62bbc2979120814b102c3c88021002a102c06c8299088602943cc81d3193a3e8a0e9c1fd0036008409f82c705c20b7c17181010f0a1e343df811701d232ac30a8deb1c9e390c35a820f0d12074c72b40a58886008400a840b01b20a640a0801b0286327415480a50f7e0bbc17681010f0a1e340748e4f02ce112685e8788814b0ab4804878505920ab40fe82eb05de04bc3c687bf0c2a1e9406b8bbb1c0e368c0ee81d70149110e0fe87a50a221eec33584210f5d064e09f8f9b03261e2221dc7790d3233121ddc65f02710a6600a801b0042046420580d9053204041dd843b0f9203a45f5443b8042006c08c8299020204fc61a8c0f17d62ef41238211192e324c2fe8c9a87771e5414cc2990232006c01081430775102e00a8021028604fc06d823287f71a147de43d3900a1fc42c58806878b11bc23d847915890eee12c825ba262096a1cac51d07760e5421a84411f7a0a3c28943bb85160a5c7de84390a250ee60a28fe88743156c329405185be068c02883b90511014602880bd07f1014602882df1f12068c15c81c502ae0e840fc80ad03cd0e8616f80b120390c9e1dd832685430a843978f571d210a868178ea9031234c20f6c29b070102d60f68fb90169014616f82b9061e04dc09983a10542000411a8621054a187c30d85a70b8a01443398617038901461508001046a1884152861b1fd60ebc02883b9817a079a1d7c88f0842224a1d0c2a1000208cc11a844d0876186c30e84d50b46133c33e8673075e15bc1d0854700a2226c447884d111a224c445845505b60f345ae43a1a31231348d6439f9026048a1bdc54716b90dd67c1865086df07cc80a4089811218ea1b1c3df01ea10321aec5df0bb2020a1adc2b122350d362a3864c8683120c32541c1837e0704154432988fe159a08ac4a904d207fc24f811486332c3c8c283b286230b0c8768b831f7a1494041408989e23ef428480888613174457a429f80d60d3214dc50909e6020a122c6750ae508f6023804f0672135431f420d86322f9a0fcc31918a9078618c897c83bf0c6474b41cd863244220d8c3192219068618c8ebe82e30c642ae40b5863202d20b6c3190611057e18c8c1682b30c6439d414b863231c20a2c3190bc104f618c874282770c64895411586322da2085c3190aa9039e18c85d481bf0c648ac40c58632455205dc3190a3d029e18c9124813f0c6481f408b863218f2044c3190115020e18c84b680470c640114057857216aa02ac4830b9e192a021c2691fc900d67ea8320805f01041994007806a001c017804306fa2c72021c035000e0004017819301ce21ba017c007000200d40c780e7005e019403f804123aa21ba017c057000e000401a818f01ce00bc021829b0c361874150825900aa19d404189af138e272404489c1136a16cc8d382b10f061a646514083800e476c01a405585360a8412c8001031e039c221861d089201548ec840d011227bc4d989e30b820ddc6724057805e010c33b82f3000e000401a818f01ce0a4c150813301060194366807f0466015c020805323aa2692041c001031e039c221829b0c3a0a84224825900aa4764206823d13de254c66789b280ab110c30e8449013d00be01a80070002039c0c780831386010402a8001031e110c22480a7005e3194205402f85420104017829b04b2188430f861b0c3a17c424f83350a7e113421d8e7e814f1124221840d20324772041c00705360a84021803500aa0964000818f01ce020c05391d50111029e221861d089217f404fcbed014d022630e89c905360a8412c89af0886112420691df137d020e00382a1006a00040c780e70526186c11a8083095a3252041d1d500690156000818f01ce0a4c15086cd046605c4041805300aa269a041c6cd00020a841498233054a187c30d85af099e071c82e803b00a221aa02bc61b0a89015664183e91929014e0008c11192a08445e04051800203146068b57037631ca01ac007191900ae0008185039900260008c0c800f00040048055000e13046064007813e010c004803500aa0d740298c33047e0004308800708e21d1c3a28fd50ad240441dc82d1061a01446158afb0056052c39c81fd21e61b8c087824a80a3000430e8601011217ac1f89039183200ac363400780aa002401a809f06ba014c6198083000218740038747218a16e402b40078176001c02a80091866139409e8fd500a21c0a05dc03500aa027c1ae8083000206443ee400780860024003803500aa027c1ae80531866090412284e50c22186c30e85790b6a16f427f8a99153627243a2860304ee15a457c8d0714ce0ee40ef82b1014b405c17b405180860024003803500aa027c1ae80531866020c000861d00a2015e0c889c880a3139400086110b7213fc3a2874b0ad2417c1dc854b034233846118af70056052c39c80510566015a029c0430012001c63b809f00aa00d4004800100a60024619405380a6303426f90e30ad21d14851409f8106002458c40898c022fb2041c055006a010c0048007017e00046198c0d18ee2e3c260817b03c2016414f4055801231ba01ac00918de002401a4045a1e61bca01ac37718d5) (q (ReplayFast.packedGroup 6 0x15743fe847b0286132c804839f0fe603942eb851e8abb132c60f41db9336076c89d45558966129c0a0813f038a185c8cb454b806232e480744c5898a1524774817b1e6915260bb81851e0112462488028842f07f410b45438a62465a2a0c1412225091e7748e611e7a1d74123880c8a3f0b94131435b88b20d6a288c0fd103d12762c785870939132689e848e896f197c8a440fd81fa1efc16784b681fb14443d4851f01fa1e5416484b7896e13243db42e188fe0b8228fc4b70f6e1e1416684c88a231eec1588511183e1e12288c1350a21144e23f91468a2312dc3db850588521eba25bc7bb0f6612dc3d785110f7e144c3ca84190f521154282451388da0b3c24b8b590de214543bd8c390c8914463d7865d0a221e14177914908321ea2288c2f30ee912de33a84b708c214443df847f091d144609a85058f0a14143c688710f4112de22182b1028204fc3cf845f026a1e1425b87bf0a0a1e34581873322221e2c28a8f7c8a0b12ec27fc6f109d33e043bd84e489770ac48b044b7859a113c3ca80e9073e11e43d043c78cea2bba170c66315dd096e30190bc80c711bc7ff405380c61edc0148799005242f413a8053088604e41e3878a80a742f4031805304ea1eda029c053094e12d42d7406380a6160c85e8029094e12d42f980630b52099c12d87990b063f2c16682f90de21bcc7c087730f161e543dd8fff085e18a212dc7991f961e1409a878b0f2a328c37987730f761d243d741278232049a031c4b705c2186c2f98053217a00a425d825b04ce089c0318515004a3e8c010801b0202136c17687850f161e543c680e903e6398225dc02905c242f409c86590976099c26d44e593363fcc89d44df8fe61f143c7880889b71e143ca878f0f7d12ee02985f304b50b860148799023217cc02990bd005204fc25d812705de121c11386330c7609ec12b82e1026112ee1e984ba89970abc3c544bb8f161e343df81f305021bc43bd82910f4103f6173814301fa23c2029c05309761eda264c7a510221eea25dc4250f4912de014879880a700a4029879887a7050417584c680a7014c85e8275088600a409c40538f16014c1e3d0bd078e0abc13a844304de04fc3d98669032202fc2b985470f5e0f4c17c86f10f7e1dec236864487a7050416381e7144d0f1e00d8021027e19548b483a905c302fc0c84053804242f400a827501b204642218029027e0b1409382e10d06433c0298f3b1c3a3a8c108882485c3046401490bd04ea0b1409384430f5e05040a1813f032201f400382a9058e0bac3dd84b3095e2d6428a856b0add07662b081ea830711644ac41278c3a0bbc7d14053902e200c0f9882e8053014c16e818300520a2c13980a5078d00a61e3818300a60b7c16e82e305c212bc00d8021096a17a401488090f9e206c4248127020212dc13884cb0fd5049e0f887eb04e2063403e842b107900a625a805305c60b7425785e9078e060c16f82e1058e006c01083d304e2040425d802908f613243ea87e70b7203a472981d703b2049a264c13f099216e40748e4b02ee394a264c80503e2206225dc4bb099216e43e688190997059c0748e4c89933b9c72f816701d21f1a25dc7c30fce16e40748e5e896f3c3c72b82471db1126609f88190faa16e477681771d590f4e0c1813f00a60a2c0a183d2878f060c02982dd0516050c09f87f3078e1f6413883d38466005401080da878f0b7416f880d03e20f1c09f8ea306063a421e3c2dd05be20340f883c702f60c1479a43c79dd20c0c76c43b79b9237541238daa860f051c0f88ea2835f151c3ae81db03b237320c1c05305be0b7417182e1058e1e2c3df87910f0a1e543c681fd022e185487986b51955014e0c18307035e04dc02984a7096a186c2d484ad1a2d014e010801501b2129c25a861b0b520c3402988270852208a0d7c183078e09dc1e981af076e1f420d7c18307a60c1c22183c704ee09b40d783b7827e316c1db8c2e835f184430d861d027e1f5c3f487eb0fc61f6415a845903fa0b5457e8c2f18fe06bc0da86e71d110f4e18683c783060a4c1878677006e42f43f24307878e0c1c0c143c784e242f2183c789006f04fc01b8c6f181a05ec6194037827e00ac01b41838282050c0c182bd05520c1c09f84c884b7129c25a85ac83071e2c0c1825b060f050400d8143078e0aa212dc30b03061264060813f04b61b046c6825b827e06ec0dc8ea28307126425b84cb060e06343c482b9060e063412d81830282137c26d80bd0976079c40581f11e21060e25384b50b5204fc3e883d30305096e183818d0572096c3e884bb0fe1096e15c818d0282006c010878909be136c05e81330976079c12d881d0f92202c08080e902ce393a26fc13f03761b5a26dc13f09b606d436b44db827e35fc68f81791ae5132e0a08143027e0aa4264c7fb17a912de0a0814306160aa4186813f0ff606343c444ad895a211c414858d108912b625b88210b12209a24cc025095a3e8a0c1c49903063b940bc8d4c898f02cc0f344c5827e1ab225fc13f1d9a3bf40bb8f2e895b04fc25683070d9112ee183813f0dae051c3c544b78b16164442144ad8f120c1c85e44918282050c15d9197231e0aa20c1c18302ee350a12dc01b0042050c16e825b02861242252c65f0b7d11c616682cf0f9d11560a182e701fa175c131444d859e) (ReplayFast.packedGroup 6 0x4c82e41df8352021a0e6c0b303d506ee330864c8363197c3b641a19172035c47a4171842234e200ac0150aa9022600a808882b30054182414b802a0ee20a2c0150535050e00a835c827f00540f6413d802a0c4208ac015022904ee00a886c824f00540ef410b802a0732080c015036103f600a81a081cf00540b840df802a056206cc0150295031600a81448177005409e40a9802a04ea053c0150215022e00a80e6810700543fb4063802a037a029c0150189013600a80ba806f00540534029802a022a011c0150105008600a8022803701340834015802a014c3d9866f060208942ae4015803600a400a813f00c6344401b81010602089401080a90182023409c82e71f4603f413480d90532049a07ec301044a014c01481750b8a1a1a054c301044a014c05480fd00c6180c1238669020209a4014813f1a22005401080bf0a22036409c812708aa084400241418a2a30e207ec301005205d4112827f027e018c68880c101fa12cc25384b5095e1ffc214880481fb050409f8f94815300a409f80631a220c0411280fd017e04e4014813f00c6344400d830102ea00dc112827f0182005403f8355020208fc029814116f2353c05482c1000a091c34085b50c8219242b6820f037636242d88d8a81fb014c3348101060209a40d68029027e018c6888037044a006c060808d01fa0b9c16240fd8602089409c406382020c04112806301fa096c172854107a620cc26587ca82030c04112802902ea09f402981010cd21572080c02902ea005409f80530602089413e860304f200840a1810105160d3a107c029027e12fc74d817b1dc5040612d8029060205d4112827d0606083c0804303805205d40298301044a09f418180370c0209e408c8b931f460b0409a8682860715941e983032195083e10781388607014c180802902ea08941dd827c82030c04112882b0052006c010813f02021f2c0748e411c9a05ec72e425b8602089412d4301805204fc364425b80c620ba07ec06301f9089601480370449091e014813f1d3e3b940bd8f32844b014c1818490831b153c0f1412f9bee04ae0c28e08824f00a409f8df91c0a05ec7094063805207dc03140fd8052203c0f8806280a71314014c789027e014c014830d031d00a602987890052178409f8c7f09220c041a9405381fa17ac2f0878900a612cc2578141096a050c09c811907a608942ae818d0586147c09382e7025604bc2b185e9048d08962f5813901fa005401084ad0d02096c2248127044a0362256c1190bd61e24029814102860634743851e84b717ac09c80fd0bc21e2402984a7096a1a0409382bf0b520a642568e1881fb178412d80fd1e21096e3c480530c2e04fc00a81c90bc2129c0c8807d017e14f4299833501fa3634796854b073a3c7207ec7890282014c30b8f970c2204fc0e282c30a22005401080d90bc2096c07e453d827e1e24308814100a6185c0e282c3032202fc0e485eb02720f4c25984af094e14f41cb854b0c02436c34140fd853203f470c88310b2220b22a5c5e10f12014c0d6813f1e6a36347518dd70982152a30bc789027e17c2308c789027e00a413b83528bd704fc0a0878900a617ac16181c50be303040c845eb826e15722f0c78900a606b40314029828204fc85c80288bab34d42ea8efd02f2358a2eac18702f635022e8cf6d02f63bda1bac3751fc5083e10780fc8b8b0b0413f454b8102152a2e0cf531dde05ec75742c5858a3e8a2dac681200609f22d5c741194e3a3c0c08ed0878f11f41e34565896612bc2b2458f8ee618b449c45878ae614242ba43e58cea0f922c2c15703f116060ca803f031d0816102913e801b003435f456988be0e3c2194107845635c2009c013001e041a2aac11b014e0a222a1d04d07651416172901c89ff1c746c344db8a76124c84681c8834309a40d043a18cea18120e0c0010381074e33781d2872b195c1ca4363890a0d8a176c2ed0741133616e8764829b13340a6415f852e057a184c65f06110a4e14986728933000460443a580022c42141c2830749068617281a088e30ab437a444385a643d210cc0010431052e134814a881700045cb415f854a057a0acc65d02b10c16241835d0c75022624182bd05c602220ecc2070b01022632d80890eb106be17186612291064e161853b21fd06361618542814b025c634406388e212cc2578141028604fc0ec84ff0576465c0e28515004a110c03185310a3e158c18082dd060a029405e81af1bce075c78240a58576465c28a80250886050409f81c5095e12d440d880d018202940c685e90931018e03182bb232e14540128443028204fc0e2840b09b60994060819289b71edc09984da888705040a1861d05c60aa2205c2bb04e6102a031c7bb028204fc15d81c5232e14543c882b50aaa025c3cf845f0c561dc47c080630f6e04dc2824063857619dc22190b502661ebc3ca80630f0913fe23884ff232e0b0c2aec0fd0f3113fe238879909fe1eca28fc61b21d113fe29880fc83b307642388141027e1e6415d84ff07f1076623884b3095e05040a1813f01fa186c1618585232e071428a802505520bb405e81d889ff02f40e2447180521fd402987d103ea200c3f683d308e1137e27f91608997050428f447180521fd42a0847110121f140a084cb100a137c172851f83d2079c2a386a08997))) (q (q (ReplayFast.packedGroup 6 0x246c48e888d03e6185a24bc2cb1f96115c23584c51ff207cc44d42fb85020bec453845708d617bc39e869911661df445a42fb88ae0b2c17d891b123a185c236842903ea122c48c88730e6e1cf43b986992222322c66285150b06205445d42fb8596115c23584c50bde1cdc39e87730d321a2c66289471102231c8888c8b085214542c1881512890a061408497114e115c23585ef0e6a1cf438b86990f220bea24bcfcb092e0b2c22b846b170a17ba140c281092f186435589168503115c23585ef0e6a1c5c3c8873d0d320a0417dc8b3092e227a140c45708d617bc39e8699059633143cc868b05f20ac4462887f127e1a4c636415982b21e5c14088a51206243c2a78d3d23310a060ac87970502115c17d88a708d617bc39e8699110622d4157908e85f7115c17d888d123a0abc0f991a285f70b2c22b846b098a17bc39e8699113607cc17d428188ae05643cb82810d5a245c48e846d09161cf434c8cc5117631ec30c428188ae05643cb82810b2a14c445a8c392331165622b846b0bde1cf434c82cb098a33143128c7b118d0a064578457098a25020acc28105de1a8c0ac891685030a04351876482b3195c22a86ff02b214a431b827b1e950a0622b846b0bde1cd438b87910e7a1a643cb85950502227c44182af19450a063cb845708d617bc39a87170f221cf434c82ef0d461e7c32b84550da205642a385290c6e1de413d828103ae3bba3cfc6a30f251e6e0f988948b2b1a8c2ca8793885224f22cac79905de195c22a87930b2a135c0ac479985de024c04780bd07911e462428c871a9e151c3c847978842238a31bc2c10b4a18da3cac529094d0dbe157836e8f271a4c0e443bb85620eea3c8c09d0ef1185e22c8616828305047e1478d99e6168c011478b8c02103a3c4c60108191d663ac81ce8f0f010419c47478bae1d1a3c2c18902fa3c023bac5530ee91e0e299857484a317742f282508ef311ac8834777813e07123acd1b30eb10a4e14982bb17360c3a3bac2e302b11d9e27987088ecb10a42108aa68ebb36cc6e8817b1b911d6676f817b1e4d07be7ff8a2482d7159c0b581ee8deb10a455a46358c6a1494863425184a21bd21c1c61d07051d4e21a90748e9f0a74067809e8e930f7414247478bc619f2398c73111611d160d280868e6322cc398889c840b177401141d987ba0762037c34700dd03de07b820483b317740ec47438842248a3a0c7390c1d1cee7748f3502f63a8a39cc38107121cbe02090868e3b3d4c6aa81811ddd1c6e2108a8a8e1315cc2c3856a8e0b34840bf8d1c8e07129c3064701886e19cc87c84088dfb072c26981c48df3159429346f59882008a36cc37d06e2356236bc58911d51b1e1c086c380820e22360c5c5107d1afe2148ab68d7b0b3c16489688d5b0b3c1658a3e8877120c21d43418cba0d047c784088d5719742df46a38caa16fa2d7c5af0c091a861588946892b05ec24a469f82363a3234bc28b03891126161859f08911a562378aa881ff03fc07b80208d270bbc290852d028605642b68b928d1707d4140425d84d20972339c4371b69199e0ff82628a4f14e42938022803b17942ee801c8cb31684249464d847617fc11945fd8bfa180411b463d8c0a08b43064633884e10845484629803e0f7c86346258852108456f46198852108455e46178562468a308c167049117ae2ad8bfe8bd3159405381e88bc302ec2ab81ba8b9319a4298859517060c5a1cac55b072a450c21a87570b9a171c2e480532111172605d904a8b8b14dc29280228b6b19948a145b188b2122c7dd873285070b3407481210d6e3e0437286f1050516a622e91108ae311dc7e145658c3e3f9a24ec2cf059a261214dc29b0939158e14d86928abb27dc2aac0bf0329153615d84b2816b11742c890ee81330bac08c8533057e068c5b28e8117e60a4c04c80a7016e02d22a5c461053115061c084f5175d14f63b985830c4914462e6876c89ff1ad435b86890dca43da27ec16703ea3b62265ccb11ffd0bfe16782af052207cc17f44c5879a153c8cc44bf8b4219b48d244b58cee1cac2ba8ec50ae613c405444b38cee42d2257c4f51f8e3fc403583a8895b081c68244a78ba61724011449184ca014222ac5530729112629b863e8877178c17643c9890a018c098429b87920a6a219c1a7034a431a1e9c43b2221042e306810b0ae90f2621087a6824b0f2434b812487771ccc0f991528773155c02a40ab815e02ac01042838506092a14dc29b0f610d760b3824c869f1c5c1e443178ae20c562cc80a68623011c37c42c58cd61f4a14dc29b026a1e1a12ec1ff04b90a6e14d831108c6123c23e8137058a17d43d5879b0a9a1e4a188c29b0cde1ed2162c7ab083a1ee214dc29b0f56105c3d3429b853611f42478453086e0b143d384250f710b1623e87bd0c26045c18b831506220b1421986bd1ffe1e5c2eb840d01ca408c3e0431188fa1ef4309829b2292173c163840d01ca0c4423c87a28623045c18b831508661af4091430188f6191a14dc7bd05360b1409b879b060211743d3430596160c0e37884ba8537197c320829b059a1ee440887a686030ac43098117062e0c543948838858b11e423d884085371e6c33387c0853311fc32f848e83b73e043bd81da84b707fc27e42478a46008a112c4630c7d08466cc84fe841f0b94135914483db) (ReplayFast.packedGroup 6 0x2a417e805710c606bc2378243087a3e047ff88d504da41544a0443d8ee210f2121c1af05be068c4a0846f0daa1cd42f7891681530bf402b81af092e02a4434884d08da16c41e6885a815319dc0d7846f0a7a17bc48e82df015222344668733056e090a29ec7350e6e3e043b98fff0e66221c3cc889a892f19dc22b854d092e21a442d8853079a12d62d686a4892f0b7c0d1854d0cee11bc25a87350bde247424b88cc896b3e0436a8fff11b50bf617e8792887b1ccc44a42fd80ae0bf41bdc4830b690bf6214805705fa25141bd8918883f1b54829437b88da0f342d8889685fb0bf416f837b0bde24621bdc1a30e6a251436a886485b31a7c010429389060b8c31d85df0bb21e9a044c48305c618ec2ef85d9011210f407185950b8a069c149425f84e633cc2d086c10ba6181a0edc2d90c2a45ca0acc1471bf102a62eb81da80af02a402b8a3704be02a402b815906f6114c22c8ab101122aca1bdc25f0152015c0ac837b035e2aca1bdc15900ae02a41bd813310b10dee16b879101421a542148aae84bf02a402b825f146d02a602b88a502b2015c12f80a9035e108455540a982b2015c054825f0d7e120c3328a7d0eea15d429486f484bf015c0ac8133120621c442c40a980ae229405482b702b2015c1bd825f035e107c0998974883f06bc5518677083d097e0ac813306f602a415b815900ae097c35f866510b2107e22c86511b8e15d21e7c7730e7e18aa054c057114a0f3c0ac8057083e02a40d7867715721a2c50840a982b2015c1e7841f0d7e120c3328a7d0aae1dd42ba84a30a5202a4507441f82661e44438879e879f015c0ac83cf13ea12d451d81af083d12d620f86770a9a04cc50f895b092f03a42d68c60879f056402b837b079e06bc48743cf86f6056402b86bf0906199453e87750aea14b4445437b82b204cc16c846d0c8211640ac805706f619dc2b985750e12151c28a85d30c8a181429e877e86f70dec214897286f721c412fc4291541076e136872a80af0f3c0ac825f035a076c1e680570c3206bc33b837a84bf097c0ed83cd114d097e12f83cf8d5a076a12fc1db079a015c0ac8717035e04cc12f8acd079a0f3c3098677035e25ec5428a17022e11bc16b8575096a1534384810104e609dc52f91510c0a294c4e98fff01d2006c0fe82b509fe1cea12fc1590266076c38b81590cee06bc0ed83cd079e015c1bd825f10b50dee2ba81b70e11097e33b81af11e615cc2ba87090a8e04041a2919118c107be214889683b707bc0ed879502b107be0ed88af08ae11bc24587351f02076c0ac82d70ca2048c07281ef1ffe29742eb826d04bd07be22b846f09161cd47c086510c31076e02b815903de076c3d241ef82b2015c0ed845703de06bc33b837b026610844bf41ef82b2015c0ed813312ad076e22b846f09161cd43bd849703b606bc33b85730a8e44ec45a41db892e115c237848b0e6a3e040ed87510cca1bfc0f747518852293a0edc49708ae11bc24587351f02076c0f7c46f085207ba0edc7350ef6190c2d98f81204603943a881da892f115c237848b0e6a3e0416b86510d2a027430c8677092d1e96099884e8f330b7413690b5051a31723cac13310c51cc62968be28c6714b42ba41db8e6e1dcc398416b80f2030a02bc15902d61e9433881db00ae0f3c31991af0f2a19c415e85a1107e31ec2dd8273052a302a3cac1a10016382c70e817f1c7118ce33882770aea161c3ca860c80af115c02b816b02b2076c319846d09161cd47c0879905b22d742a787a50ce20af409990b510b632ac46641db82d6076c1e783cd08522a0a3d2c16b0e351e662138421145d1c6e213871a86f70b6410fc37b0ae505ae02b815902d61e6410f86ac8f331c5c0b546c38ce21a2e298857482d7015c0ac81db0f4a087c0b590b708ae11b424587351f021a2c210895d19562882345c46d09161cd43bd82910f31087e33685750ae614a4258813f028a1b0c19c416b88ae2474235848b0e6a3e040b541db80ae056422b821f02663cb4210842905fa122c39a8f810d16290c3bd829103b625da345ca4f0d1626322d6c5470ae505ae0b58a4c843f05643d286710852115c17e848b0e6a3e0410f4221922e22bc2a78940843f26245638651149505ae4c586511591015e0ac84830cb60b8c31d85d901c613c43d384830cb60b8c31d85d9011210f407184f1035e0af430d816b212e128428791b50b5a0aa410f82210436015a3d3c0530ae91e9609981588ad3184c2b445ef88ae17ba150c30d05411dd633287748bc312a42f044bf84e612fa3d1c6750c1d1af616686bc8b970b0c7e243958caa0e521dcc65d077112b62e584ac822b0b9408a439f859a0e7a31fc2c30a6218fa3d0c2cb059e0b344af479f884225c21e9c5471f8505060a083d28f33108455d479188422a7220fca39083e28ca0acc1590efb1084482415982b21de61e687658842244238bc3cd0c311ab61e689168d1719445654637855a3f0a17dc2cb05f5185e0d281a7063916563248d09028505660ac903a898b23b4477846d111216c446f44979bc63bec0eb8f2c85031084214892482b30a040ac84211465056614081590f2e125c2358902892f252c165848b0e7a1a648bc890c85f707cc28c835a85031e5c0ac828105f6125c453845708d617bc39b877311661ccc4414497892e)) (q (ReplayFast.packedGroup 6 0x14c4057827d020e18c468a81c302ae42348378051082a085c0228d150586087414b81cb011e018c89f8037015603040378a88843b10540288119008a147c0d28063082a121409880bf0705070e02280510232085c161861b038e072411986170126468422884850829041e0228051029e085c49a88ad015e234c13e8531058620dc0ab8107046e0a5414e8201039602ac04783c9185a253c76c81f510f1041e10b8045029e24d445680af04fa14c441b821d042e011429882c311ce0e6c48340af80a2085c02282c30c3607fc1738b79034a02bc0e18157020e049c12c41c3842e01441738045058602bc30d8b79034a14c40e48093024e070c25c82170b4a167402882e7008a14c408c82c30cce0944849856e838707fc1168258815f186c1618b79034a0b9c0ff85310c7e10dc21a808902ae049c09880af0e9e08a412c4089839243c40498088829f011410b814f126a14c42f88c6c8113401405e813080a3085c022861b027202240d1805105be0bf2044c04502720a4c10b82d5011231ec3aa84bf04be09cc83781c3020a25947318d6f155a0e747324089842e0a4c09c82d5011201141a988d310c224dc1e28fff0d6e1b94074893b0b7230b41264089808a022420a43959caa39dc730817f133d0d4e161814f04e20c3c14b83531f2d0b5609c82930cda19c432d88d305aa261a1c1c38b15110b5649b878f12750af62788022852704e410b85070ce224d2125ca77149207d44f2421782960114361893483b71a2c49a414b808a052c2748138810b114431a808482b319a42ba414b91ce056446088ad059e052c6624159926a24ec2d6804482971bc43bd82911229011649a83e30cd20114490883f0a5214742d084171256129c3024113815a455a054c69f0275011644988c1126a052c02281330152044c10b800b0ce224ec0ed82d50c2a430c0fe9163057a218445680e92046426435a90d110f2176c0ac421780160af41ca9091035e260408288c1218630b46f44113815224d4022813302260e0c4608861088624da0edd16303b61ad46558860822719c414984148153052c4694045912623044738935029604e402288d303fa0b24861800b0cd2047c15989210cae22b418b80b305d61a54483861508b6105c4958d6501ca11c408986dd0e26176c10b821308622f3c5c08583036a06cc05483a30fde2f1a089c6690d5e1b8c089824b084601c42d988f90c0a07342ba83890b3e16640a2447183fa0b242ec84710b0616cc30246578566066c0f9836f17661bca022c27b0016430c5dd8bbf11a60b240fe8045115a2e3470685db0de6432449d45db85661b747e8868888ab0414733438395ae1094575414b926a052c1c183e39242109449b43178cd211942979063062e0f8a0acd0c302b1052e4738c8108aa052c09c80b3039a353c2a38abf1f8511560a588e7059e320417c86f10ef6115450989f888ab22b417f8914829724d449d865708aa052c09c899d0bb61e9a34ec0eb18c106ae05989f722de07340d58fae87f70b048b383fa8bb33e4c2ec4699a162098a1cdcb47046a21e483781f51e0e3c341cd8f088d2b24ec5c68860882b24dc490841512551a1e3178c0a8ca7261c5248871158519161748fe48c83151c34e463b8cba38ea262c47b022e18542628b0a8b9317245ba45698d3215a2062c0c515e9144633185570a21011616581fd008a0dba315c0c50ca506360f9818c8c23345481843739eba0dcc6b0460789e607aa2f7c00f01710d3632f914a8363173c0d84287850e16cc1a681e48297127c2ab814a8bbf06a401045d9855a0bd22e9c1fd0a99172e13785750b0e14a40458b4b0c0d172635d87811d8116d620b89288b630bbc0f345ad8cae1a2a2cac8bf01ae247a2a6c2d10c2114f632e863301bd115e0ff82e70232147c0d282bf1882115a25ac41900ae11ae210891e88cf0ac4498445784d2168461e90270116049c75c443b8cd215ca200c41912650f365f980a687070af425942ed8dfe10ec34341ef859a2f4202bc0570ef902a6203860480af0e0c0f780a900ae122417686ac87070e0c0f780a908ae015c0598d4f0802119c35184e91f9612d465186f30dee1dcc377848b08d60f3450a44b593fe233423585b111b1119e1c18792880302a425a838383de02a402b848905db1214176855b171a0bac08c80b30ede0ea48ab81ab08020c742338382898b0f6439441ef83de1d0a25ac13311d107be3bc81ee879b1ccc48d41ef83de015c054918d08ae46642a381cc83df07bc1e680a9026623820f7c057015204cc0f784e9098a23bc33481330166353c22b84b51191125e03e80c283df02a402b82eb0166359407d80f50a7a153424b871703de1894157845708da46a22a6c0370b9514f605480570166353c24b871708ae13a429e862508da16c421489428a7b14f42148a1c8a7b11b424584290e7a286c3ef8a0089d302cc175901c892f02a4099895488df15640f5443d8ab215ca058c0ad01620082121c26f00fa0652054c0a92075087e158886681531d0c12180a900ae087c33b831305be219c42882bd0b921c7c426800b10ba212c86880d7028e380a10fc243035e463412186770eca0b6c22b83cd043d090e121879285fb02dc66f85151746443c01b424392ae015c1bd862508de090c02b84e90e69090e2f786188153) (ReplayFast.packedGroup 6 0xbac03d8077032e03cc0f3815103d6082c0718129051e0a7424485591d62306c0af81610412001411d8601200a0e544cf85d107ea11aa079c20b01c6005c059809905d6045410580e30526005c05980f282a7082c07180b3018602540cb83a28253168c2cd8603014e15ca08ac1e7053a0a3c530815b18162c3c1c140f38b46166c06cc0a703d502ee21b9118802f005c05d899d0416038c05983a905d60a4c60386d101ce32d42df8013200a054c27485a3095e0d6c0f3828f0476093454340bb8416038c14980bb03fe03647fb812901e50366149801703aa082c07181190176036412e82eb10f604540ff82691fde3f1c0598c9d1e221b3c127860f1d8a168c17d816d045e16ac060900b00fd093e12680050b55093658783850463030418c40bb8176082c0718293002e18141188ecf039908c630280b305d6065c0f3829d051e089c1cd871a844f00fc8be421b99de1e148a68f348177082c0718293017613a400b81d505d60464113821b1d4a3fac1d180b305d6359407d80f5032e04ec80580c28177082c07184e90176082c071801701660a4c175860f03aa0bec0d5c195031e030403e9192832f02cc1758d6501f603d41e4813b049902ee10580e309d20a4c00b860f0416038c05982eb0176082c85780e28177082c07182eb01660a4c2d180170416038c0f3829d04e221ea00bc2930416038c2448133002e113c13481ff09d21a0c160846507f606ac3434017802e082c07180b305aa0ea4149850109d20bac17d824f1d86079c14e828f04764014842803d0185005e10580e305aa1114149801704ea02cc1d4819701762e4c073859b0c15065e13a81531a66065a0add0272055005e10580e305d602cc16a83a9052613a40ad80130462005c1ad9005150e0e2406081e700a20c64147918b193d056e22283a905d633cc5ff80fb01ea157c07381510f1a0cbc0ad42d585aa0e8e20c846a85ab082c07182eb091204cc341861b02320b0423283fb0a6a02cc85882a90352148c1498cf3094e0f240af80950c0e42cc16a439b85d6359407d80f5080e0544196838687071d4c09840f985d604640d18b65057e0f343ce40f381e603e2149c29307e22f0a1b9c43d06c701342ba4267807e426a0a8c5df03cd03e6133906681e727dc07c826701e606a40a8802086b70a742d8415182a240944d843539362079a17ec06d1d62073217dc24f1fd50a4e1498ad285ab030c02083b0846301b411842938416038c05982eb00ae359407d80f5027609341e48b8900f6456a126c1a9200107c6285853e81c7106407141bf81da259a071c1bf01c607c4055885f057210a449782730cee12cc08288d101d2399a0f8c0e31259042e4a08871122d038e08381bf049a1d0c071805703e209cc33b810a83e31864438862483c707c40f142718e3a17044008ad4849b06fc055824d10c619dc02b827302150936055895681c7015c332848301c602be057877484830ae412641e58482079202ac65d0b9e0ee402a85530f1a181212fc4830c7509361388d44837f02ac81d41bd837e06f41d9424b831e16048b54231895e3ac45c942298a9e29aa055c0ab02661e5a10bc87d0b1221d2055c0ab03b7108445e40ab8156041e21088a8815710a405581070e85060e05780de820f12d408384211249041e06f865d015f14ac2ba40ab815602bc0c182f30912041c34287d30969041e32c84b4815f060c25a8531015e31ec160809708ca124c8808c6d1892136c68a83b5052e111c0838bc28307060c4a084b503b625120c1c183112a0bfc48b41838306225c17f89188307076c25a40ab83060b2c10b84b5128a10044a38b590a2a25046798097057e440439881a7034a129c0118d6909e6121415f81cb015e0a5c1e4806308260f7c0554217830612d410e87430562085a10ec421124d085e23683d31ad1060e0c18421111d060e8c682ff12360bec0c141db8cd2075623285f483070b2c1b781f30de21bdc0c1835b0ef61bbc261845908da0a448d3848b084215e421385971ffa1d7a090c11701d213fc09081d703aa44ca0e3c0970a66150c05241c3859a1b120b8c65d0ab615ca0abc70502fa06246c0414f830236c2078c1fd02ce2dd40788f9c82970a3483b40ef81de1b641b940ef86d60ddc1bc8d5a80d301a47ef80ee821335841b28d5c81bb108c20d8ace811f01b40814089802217ba028c07b00ee0082022c0450586014404b853b1f42022434d80dd0266194c574408980a2119402284930a76025c09c819303920a7414b814b0cb202bc1188c49076a111c083841480a3011402884e900a204cc0a78045042e01440478457011231ec469824b115a2ed443c4089811e053c022821700a231ec12585a1058621e40ab810920de0ce42248537086a071c14b80888213011410b814f011e014422b85a118f6092c32a88ad10f2234c0b3820b021205c42f98ed91dca3b6c702860107de3b847738ad706e216f4348417184523b62084c0450586085c0a7808f00a2115c2d08c7b049622b443c88d302ce055c2f981c30212180473d8ee51db638147708ee706e205c20e1d00501b6080411a8ee51db6393430080ed06c60fa456741578126055c0e2829d047600f4688408f808a023c0ed41078232147c08381a500c5041e06780ab026102be0498b9e811f053c0228217126a)))) (q (q (q (ReplayFast.packedGroup 6 0x41e13582df020e0c3a0b2c26b008a012408181650cfa090c0c7876108e2076a0b2c26b05be012c2ae829d20a206a418580450206012485281650aaa07aa0b2c4f1031e16040b280ff2159071e0838bb70aaa0ef2083c28f0ab9040e02582df0576068c1fc8fad017a13c47da86fd0206041c8344009893200240be83a4809704dc022804b07dd06262318044814b188c09e89db0b2226aa025c1370096083c1838757076201241ca826b06b60b941368383014a0ebc2c582b50c4604cc1e6818907360f8428c84210efe1ad42724189828e188c0e385451dad02960d18133014a06241e6420f861a012a0ffcb1f070907860248394832b1acc811418987c2107a0b0c909132e14644f4411385ca443a063cf0d1e9a06140c48eab007e354a025c13705ca09840f380bf03c10126266804b026e0114099850704ca07fc15c849105ca33ac0638113009219241078a93209e3acc2e18d9b046a01b40f3850f02c219f404584d9064d058632486770bce06542518160841f19241728ceb008a07fc2eb85dd080e19f4053820f017e00f40f381a901fd083e1c4832709b23de2024c1ff04ca04cc0258137008a141c7d480490e8e413a089c4f10bca3ea4827404b8572141c0ff84cd0bfa099409b80450965012609b804504ca0ae433b804909661332024c13703fe09947d4813305ca044c82780ff009200f40258387041e0a841ad4387880e0c9e1c38326896707fc61244af85ca1a621cec39d0d1a40b41eb448b8a1206dc2b542fb85f622da244c8ff11ba23d42268900890b121471483711c5d12161b283591c59009e157802705f1091e29a824688e311c479f83771e8111c61b8836b1e8d11be18d8571076111b602283ee86cf11f4125418788da27420bcc53906cd053e0a78d271b9605e46de414f829e34940bd8d22829f061c0a7446da18225421b3c32b20ad0426084837906ee0d7c6af410982120df41b38f6688d70284450405780ae29ea232c23b03fe09f2174c2e90c5511761f983f51ce9115e568845715b110ce26a822485470a8c2194459927a24b422bc5f3089f107449e44499186035c49144458b6e0b3c52a4443826a076a1d7c25f109a04d41d7425f912a097c44744359f96307a12fc43511120b341d7844308fa097c44b8811113219bc231848e84bf110c21a8889059a0ebc33a83e5086e114c23188991f96184c222889b0bd6097c02a8883110e221407481fd02421b82222c3af08fa11ec2268b0b03de22143b8888704d2322c2eb86088887105c4484435826e0eba218c49f19ed03ce7e780f2837f03ac0df442d8d560e0c212838486a713442ba4327864e065467e835283c3065467e835a81270afc15481e10b0a024c146c28d19b510a6438831a884f025c29983b2802f005c8614045802e0112210c0170b1d106600b8a18882b005c8b14413802e2b9a200c01714c90fee00b87ee87a3005c1e843ef802e24e21ebc01707ad0fa600b842c87c7005c46943d3802e24aa1e6c01710c10f1600b8a028773005c47343b1802e24ea1d1c0170f590e6e00b8906872b005c4604385802e24821c1c017126d0d6e00b887886a7005c4e0431b802e245218bc01711590c1e00b893485032ebc1a38380820f14542968025020d097633186fe82e3178c0b84087810e0142125c4630cd6123a114c61f0c42008a10ec609191502ae23180aa83c70a2c6dd41db802e23e20ddc81111e9060e230831a828305045898f4e8283160c2fb8b131ea104f609e89dd0b16269a09ec5890b1a26b2055c66b0279015e1148a28802f005c0ed80ab0e861084140821d056a116402b846d0282238c33b81330aea15cc0c1885c82830ad41678140815702ac25a8281062e1d0a083c1a305ca159405382e51f5902ae08381bb0266015c0dd80ab08da108447181e3122106ee0dd842110b9078e2a786368377041c02b88710ec9060e28a864080af015c8c6417181fe103202bc281096a1d0c32e818300ae40ea081c1a305763ed414486f880af10640818057035e24b2081c79300af04cc08181af04ba005c33284b5083205c43c18363049645dc2e381bb0a8e0c1c083805713fa29440f189a8860f22ac448830710ed015e332841900ae2582081c6650832015c56940af809a0ed2032c0650205015e89c80af00ad0cbe05f8004849709dc125857481e30b5c078431d9c8238fc0bf8e4885f7035c47142d58b9a34ea160c0970a760b0c7d042b38cee15d2052c533014a071c04b8e8085270a74308403b8076402a138cbc30829037621380dc838f071c8bb425d893e178212ac2e50bd1094612a8250849f10d4380424d88ba13ea117c11b0c51084610881ce842b0acc0a38214844f07dc4d04209859e25ea0eac6690b9506ae73983f51ed105b63cd88ae82b70c7461441538cba450a094cccf14ad045608a88ce81c71b5c4714017802e1d0c10580e306260a0208ac58911ad005e00b903a815b06a405683930122021a046c13b011903ce7bd856081331cec35485490e75005e25a82930416038c00b80b3013209d423780f30c1e02cc0f5856d035503ce2d1859b02be029c3b74099802e082c07180b301320a4c175815301e6045409481e7053a0a3c113807f20fe08c411d4115822a01fc83f91831a31045601f803d06a503ce0a98293002e082c07180b30132) (ReplayFast.packedGroup 6 0x1ac02280ab091a00440608137001e0624161861b010a038400e827d013e08940e5872f034a069c117805101e9027e0078045026e004404280e1003a09f424681890586186c29285370c5e08bc3c3809f02c608dc10185c522a203d204fc0c1038a03d403b809e81c300440608045026e003c161807b007e01040e4828d093603d200ec011010a03dc022848d017e030409b800f0312186c077829d052e06940d382a3013e03fc02883dd00ce0ccc20782590bca007413f85c501c246aa077c2890586072c0e286fd0c5e058c12d82510816094c206840f00ce0292042c045091a030414481890586186c01e80db2342007c04240ab808a0624247847d00d5004600880d880d70114882800f08b100460c482c30022025c11e4011858600440e2819320dd004602280c3026a068c0d280b900d60372007c189008a0b0c3358b83222e0b147de81350022421c0278787001e3432008c0450cd60b0c008805d026a445c38c800b06ce0364060868f01560714137807900ea04143a740d981de0e2c01440ab808a0d9c882866b0e32002c1618189002204dc13c8135091e3ef40b180bf065e141419480ab01b203ec07ec177025503ee0c38da681b338447028da11c8e385a055c0450e3244142244011808a1c6433582c503120b0c7de9117170602ac88280d9210e013c3c38d0d026a003e008800f223e030a06cc0d909ea183206cc00b01b21d0401440f588e200a2070c2890586186c31781c903c60a4c26b8d710b3a083206cc449090902ce75384330669029622383df0e8a008204dc54500e6012c713403b880600ec6bb81b51b2900ee0d981b91d79009e3a4804c802f268c0e4401385d602cc09a8045060e04cc0098d4f1aca10b407d80f5004e04ec0cb80c3020e05ac05286cd008200ec014852b002e1a0484a81e0802f0c1c00b8cf301b1005e13c80171c4635ac7108e1f0a2e368a013c01301660bac6b280f501f6009c0148107054e0542013c0b3026a0c1c00982eb1aca03ec6a7846d01ea10b4099809b006e0ee420083af004e0e6a04dc0b3018602cc00982eb01c205ac04d83c881c302cc09a830700260bac6b280fb06aa03f407a8d4f08da10b409981e702a21b340d1826701c20d6c36486031f3209e2083c0c300f6054207ec135026602cc0098d4f060e10b423682eb008a1a0480e80e187c2041c1dc840105f20f3c37940dd87120422009c13508da0bac0598013026211a41d48133039a131c2a381a3020e0ee47e183b0813706a40f34013826a004c06e8028802704d418380fd0be628b408c801301820bf41c44013802640140998135008a02cc17581d1092e079c04d81a3002e09e40ae8e0d1bf638940708d6a823304d418382eb039a131c2ac81a917f6049a07ec13504e103e60368eb081370bac05990b101360aac147876f0a8e11bc1dc409b870602cc17581191d4a03e40f382a5013503e613480fd2245026e08c82eb055206a40968ea5060e03e405980131e6e026c85d81ed02130424014409b8302026c0618cc10196056a0c0c18101860c6411d86030b360dca0c0c0c1030210f42ba83ad175d06063018bf507150566165824c82a7000c2d7405d886e46e2029c47d0991000e21d80030089005e00b839480070564294852f0006166402981450e71014e0ac85290a5e0d9c38c8d790662002c02981a108361652029c4850051000e3348003017e0d2c23186390c0a0a2c14784f103ce1c22001c1590a5e19a428e852908c6123c24083670e32188c2f980031af20cc400581090342054c30284f10116014c082805d0aee37d46f683991a51054e38c866900060d9c2318d79021206840058159091e12048828153030207540c8810500ba45ac04481ba830344dc0ed90eb0dd637dc70081811a55076e7098e0f1bf22cec696400382b214a43348463091e10fc882871907120e2c0a287610b323b1425686e9000609e20ddcdf11be637bc1fd8d9c82a7167c18a40298886215c0dd88ff03b608d447e81f7120211fc01488dd041e23ec882825f02a607cc45141f7841e087446e8243119623ec2218857037623fc0ed823511fa1c64882825f03ee07544374243837623fc0ed823511fa1c6445c821d11ba0ab4221900910ad083e0ed820f0886215c0dd88ff03b608d447e871911720ab40e1836711ed08d621288f4843b04dc0ed41bb83b606ec107c13711b906ee0dd820e83ff11cc22241bb91f6076c0dd88fd03fe232c2eb813510ae11f411a890105e6188c33a83e5091210dc22988b9161609a43b8821c837708d448082cf037508d60ed81ff11960c2447e813510ae0b340dd420f83b623dc281820e83ff07fc47d82c9046a06ec47e423583b611fc47a841711ee0f942e78437068219ca0ffc1db120207fc107c13510ad07fe3118f8b201107867a28f4306ae3d2a0e3c39507c60f342778382831f19bc1f3409380d63ac200ac0150125059e23d839e82cb11e418d413d87c6059c18b410785620adc1e2410385a6045c373819920f102963039064809704f405289ec809304dc0f08133079a01241d8846d009616cc321877f018f1dcc0ff4049808a031c081810700920d6c10d8db70131031e02586490cca178c083804905be3eb4186804506b6059489b815d018e45dc209416586b60a8420c832e820f09ac08381c702c9)) (q (ReplayFast.packedGroup 6 0x354009831705fe0c6a05ac04507de02d41f180490772034c18b810b00260f4c28183cc81a7034c1e68049077207cc02283ef06ea0c6a069c04507de02d41f180490772121c183863b0706034c1b740d5809204e205ac46d00920ee415780b5079a05940f740b580920ee4009831703e60b2415780b507060bdc069c6f30ee6035205ac0490772004c18b81f305920abc1dd82f707361bc406f877b0361012602483e3008a0fbc07883af016a0c5c00983cd01a60e0c07480f70ee2035207bc2d31f02059409140d59b720e12069c0b5062e034c1ca8313060d034e06a80d30635035602483e3041602d418b8013079a0b7c02283ef01e206d41c181c707a61bb41d8837b060d034e05a831700260f3423c804907c607f405a831700260f34169841505be01141f780f1036a0ebc30983a301d2132c7ff81030d6a1adc35d86db0d121b943c08199033e067412484ed03d2034c2a3835b227609dc1d8866100aa1152069c1fd028e08540b48213053603540698562816b01241f180f7072a07f407883af05a201141f78613026610541e690f30d6a02d207bc0f70706041c2dd8677060d041e09983cd082a03c41d7819b00920f8c168804507de06d430982e3076232ac35a86b90d121b4c18d80a10a9e07946ba40f78be604cc07b40f1826601241f180f107060f343c783b1020e04f418b410781e203de02483cd023e0c1a078c0f1039a0c1a078c0490266041c1e68415008a0fbc30983e3072a07f415a8119062e0b4407883b103c603dc655835b0d6a1adc13b86890dca09240ee85551b9d078e1f183cd020e32ac88a85d281e3046418b839500920f8c191805502660d6c1e980f10799046608c83b1027b3144183411980260f3416f8cbc8093012418340b58ca20c6a024c04902320e0a024c2dd0cee16ec0998049079a0c5c18d86510d6a1dcc2ba839500060fbc28a80b50709047e16b811f07060f8c083878f07620b8c332831b014211e432886b90d6e1b4c372813d06b609041ca81c70996339c1e9413d87c6074409e835d050e153208cc04507de04cc1e68049062e10a41d8866506c20c6c1ca86510b161ad43b9873f2019041e1f180e90799002600489b92339037e177830701be041c251811883c30a2c85741db88fa46c200bc0170765026e005809a835706ac1fb83f31cd906a60d483f707e636b20d4cddf07ea36ba0c3c2450cea1e8c30686330b0e06a20b6cde10052376a0b0cd910052365a062c0c50aa61da20aec1db03c205741bf8e991d2a138c7488161047e05b40c381e31c82095c73d8ea100c205ac386872d09d615e43978e9e83c7061c0b681db02ba0dfc74a8e9909c6073c59f810d0e1e37e43a587151d3e12f40c4418782da0584748815d1d3217ec2fc8e9f1d421c5412b8df9021a39020b6c39703b605741bf8e951d32138c0f081cf1cf601840b5870b0e4206020b0c1db02ba0dfc74a8e9909c601040f081cf030e37e40b0870b0e1a1c8439381e302da0fb474f9087072e06020f1c1db1d2217cc751830d00fa09f20c3c00b1d22076c0ae837f1d2a3a6427181cf045a3a7c0c38e41167e1c3c3a5875b02ea3a8c186827d0f160cba0c3d0d902b905860f081cf03b605841df80bf1b6505760ae8e9282e305c40b6415d8182078c6b9405b80b60efc0c3815c83c7073c0848e9883c30fc419741718e4a05c20edc1cf02423a620c3d029030d07565878a070ec63efa0e6c2730cee16ec1598521052a30f40e5c60f0c1a06a42b941bb8cee09143d185750a1206a439541b5856e0eba0d8c3b105220c6a0d7c76b053106a62bd82bc834f0a5c83081e2834b244448c8811123500ee108812d007502c605881de83433c7c77a81771d75065e0c58eb7030a3c6a0c9c7590242031c0c5cef31e2a05dc75a418986aa13e20c3c35507a106061aa83d682e30d54192416d86aa0fa20b5c355068505861aa833c82bb0d5419f402986e200a20adc3cb00510546215802882770de4014413186ca00a2096c35f005104ae1ac8028824f0df4014412186ee00a208cc65d06c5021622e80848223120c0b8410b80aa0bb2084c36d0739041e32e82d481f71c6402240f785a2048207ac6630ed902661e9813510bd015604c865f0906123c04c81b10906173c21b84610ce6102403687070132197c2e786050c1a12941848055035e014c2f68279210e03be03e838a818f0dac0144099835e0ee404c83cd059a01542368395198a031c37940998d560c1a02ac0550132197418340998b7e01540d7813880ab120c2e7865f0612129402a824f091d015632f848315de173c0d7865f069a015425b829703621c6404c86050c1a168c07790691efa05b44744099896e0a5c145829500aa06c438c865f0b9e17cc07a823b0466168c13a90691efa03dc39780fb0132058207dce1507aa3b8c7978e9b1e2e13b424a40f79a22058470a81111a9503d632f85cf0c1a03be32f822b0c0903862118028816719ac02240ab87ea0fcc72f409f9cb20fdc79240859cde0fdc7b5407983b217742be914f072603fa03ac0bb18920ed42068391040901ae1ff8405050900de0fa8a40803b00dc3bb400f801e01141a58135220a0b04008c8af0216218a007c0450156123400880bf01820624161861b00d6003c03c807500fa029401480b3054607140c58470801f) (ReplayFast.packedGroup 6 0x14840dc820f0422013c02c81430a81016602481e503c606e41088035041e013c029852d018a114c02e82050a2a000c07a8215027e0b1c06c8c1300fa03042c1827d00b201b45388add1486276c0fa807080db3d246c78f53021217e47b24059884a22c447588d709fa21f2029c1e503c606e4102820f006a000c83681b700a603d40fe8215133a411c14a828b005e134c127823a80a7083c10280490422000c2d9813500a610941d7886511622464475841703e602844978283008a235a029c8e3120a249c45483bb075d013e09d864f009e0224061404b809601cc71b8da51c6a0fec718403583ca15d2001c1dd0006087411680550aea00be5fd864f175d000e036802f04de000a017c1dd0aea048c115400383ba15d428a80250426151c09a806d00fe017400182690102160c26785ff014608d40ed802f02a6014c823833b08a6002c02c820701ca094c0d181c104aa079c155809d017e00d447688ef032a215201ac035028e18b44878869123a1dc41c78479069d00d64a3886710fe00d416786b11a2205f409740a383ba15d403682130a8e145403f8003014602d40a38927018f105c49840a391c6022e20b88e4810301b40ee8587041a175c04583530a8101fe0ee826d0aea08ac26781ba80e30ac417a8f870c5901b60ee8081005e10e411a8003009215d409a82130b0e14542a3816500fe127c26884cf09a618cc06c8281041a122c03880bf00fa01ec06085b303c209e40ef81f90c9a034405188ed11de01b489a885481471af40518869018e36a407488da818f11e448e40a3828e028c323830108ee25e203fc213026a07742ba8235000601fc82340a38f021aec4338cab11b102060ee80030aea04d410985150a8e020405180b58b6a24ca040c1dd0426151c2ba8515026a012400188ed11de020403640a3828e236449885c910cd0206040896b082e2172040c5c911c901fe0c381dd0f06161c109857500920174080820d0336014c27985ed0f1a0ce4077827880db051c464405983ba1d9c1094047839615ca01dc03b01da03ac429403d837e298c0748982806b231406b892680672a5c7db814c805f07b40dc400d801a3fec017800d0082030488e802f006a40640e4803280770544468403380760eba018c27f0cce09f2017c03d001a030c02380dd066e127c7e9806d20fa00bc7fd83110942053c11c83a7024e00cc00383fd0062012411a820f026609f40a08cfd10f900f606e829f006b0034017812d006100ce0cf908a80630384491400d801a036401880c7024202fc6ee403181b2003405f816c8053030406c400d81b20034018812b0232089c033810d0482440c0e78035005200cc1a88e70806b090c7ae8b1701821b2c01a8160806700c409580670482440c0e78243016a04640eb805900523dc427680c102de05843658fd51b3d003601e9005006204ac0338119048600347ae8b1704821b2c06091031faa058419081ce801b00f4018812b00ce01fc0ba82430232075c0148e71048203048818161039e0204019800d1b3d00c6018803d0242031c121812b00ce01fc0ba80c11b26020405187071ebd00c609080c7048604ac08c819300ce0d447a08f61018202d488184ed1b2604dc0d980311bfa056c35342438486031c0908ef284873bc40148ef8844f38ac0148e32825b08d409640e381c623b20c8c0d305f1053e832819082074604081814e834f28a411389fa82a303b4074885e81371b2404d41318516069a096c15101c22492017c331005e0ccc24f83c101b904ae0958121026104ae095812d018e3d6a095c12b1eb9090679f80291e8d04ae0958f66826304c40148f58847f06048168a96823b067c08e8f9e8247133c091423d89ea12ac0a0404584ba01120c3c187008907560ea8044818b031402241bb837601120d7c1af008908de208804483b7076c0224235878e011207ac0f50089017602e8044831f063c022405380a60112119c367008905e60bc8044845f092c022418383060112116c511008908ae3d18044844b152c022421d8532011210acf6f0089084e12280448423144c022420f85c20112106c3a10089074e0e98044840b0d2c022420395de01120fecaf5008907ee882804483ef3efc02241ed88fa01120f4c66f00890796331804483c711fc02241dd8cea01120e6c4810089072e33d8044838f197c02241c38cf201120dcc48f008906c62468044833f11840224139808a03fc09c419d808a11840a280230a1a02a41da419b88960112094c12914e504d609a80448333386c1f98e0e832738b40868e6882d302fc67e41678d92058c67e416583f61c0a0acc2b102cd051e15882cf05f23f0c379842f186104f6408885c8073457c302402b805600e209dc4d10f0d04e61ef8410826f073c09080c71d6904ce2b784af0ad5049e0998cd7024e2c9a099c13b02422caa091c5870395047e13490548233046406380291e4d046678981211e29042e375831c820f06e41d740ab8116098a04fc0ab013d02a61d580a8820729ac050896c809304dc02440f791c211ac42a40f188ca09fa06fc86502b2213a06ac1c301a70abc1d740b581b2440c0c9404581aa0c6c0098317016a0ec42a78049077201141f782b10ae102d618380b5075e14f41c180490772004c18b82cb008a0fbc4088384816b01241dc80b50762))) (q (q (ReplayFast.packedGroup 6 0x2e0ba8237033642ac364400583da067c0dc800f0036029425481550336050c33f84f11ad100060058001001a0cac05380bf03d5000605f800d03d601dc03080ad00a2002c19580410012067c073802d0042001400f8175001602b402882e50002067c0048041065601dc03080e7005a0e5c3ac80bf065e06140bb81a11b963bfc1f9805a800b067c004800b008202b4195805100ee0184073802d08b2067c004800b008202b4195805100ee0184073802d0026041476780210092001421f822f017e019c0d58085035200f40bf83fb1ca100160cf800900160104056832b00a205d403b806101ce00b400981051d9e00840248005006200ac8264031820a05d436482790057080406781b10c790016015807700c20cac020839702ea016484f80bf13461d64002818502ee02140d0805b1b9500b60f683df027245740cd84a71f4d00860ba800b015a01440098031020a0b940008eb3004201240048397005a066420b885d017e4074019804301aa0bea019c41708ad0006000904d016e2c3a016c0bf005900c605f801300160024010809f065605d40e8839700620b940168b0f012e006c26e803b0066017c0b5805b0e2243f401c403b8076396a01cc3b702e63722019c03b1cb100c60058009013e05d41cb81e703462c3c016c15d0eb21d7402d81a102f63b72010c00b0656039c0cf801f89e2008c7e783911cfd00760ba827f02cd0066497849d102224c200bc08b10ba29b45388d6714e500560da8fcb11d9002e006838100130034005832b002e0054004802307220cac114832d02ea067c1da8515029201c468880c30dd6437c0f6806b0d3e042c06d810d021e34aa004c04902ea002c038800d002a3e6c27a84f309520cac00481e30062192a004c00d001605d400b801900e200547cd800906920cb42c9834509ea007400f8021036216aa010c203050a08bc317807f063d007e624822f08b10076005817500e2005c00a801d0baa46dc688810702ad007600c843102ea003400b800b00e200241a4832d0b260d1427a84f309520054010801f063e0a1400e803f03620afc01c40219f3600241968175004200b406180b903461a5c7d6402d8656073410182850cfe032c06480cd0c0642fc13c82e70155002e00680170032005401684f3068a1b240fb84410406036424f83b307220e5c0ba830d0062248c02380b30c0610c401981311f5a02fc0058005082e165427080fd1c2d00ce14681ad041609a415f90bf038a139c0d18135065e00ec20b803309c239aa023c417084a2b8a01bc03711c500c60e382e904f900b600680170766006400a82470a4e00b40fb83930882111c0ba80d904062ebc364830d0cfe09f403d8110805b067c1128baf050203cc0fb84410406070c06c82250be6111c364878900f603941f881f701b20e4c07f8063017e3f3448b817503d61d641cb802d129a021c02b8c6111dd00b60ae875d0e9a0f0c78c8e1707d605c200cc017001a01cc195802d068a0062016c19f00460e440574019801a05d40398071002a1fec195801700623124016801880630034001804702ea01cc03880151f3609fc00487fb0656005c0e985a7065a051402684f50692020400f831f050a07340478031206e45fa040c1751f3600243fd802100fe0a140d8857280ff09f406580c9029603c2039c00d002e00541d9804d01b20d141d9852f072e1d6426e8003065e060411f87230956062c3a58197098217ec0c44017818201cc00a800d033e024404a80d906560e9c1d680170aea15bc0d884f30ff60062039c00d002a025c02480c102ea067c06c82a706560e9c09a8091002e344405e8103034e07ac27980f91d62057c08581130079011e0178047039613cc1b98708802f07b47fa834704520b6200ac175002e2c3c04b8175002e2c3c006832b00360d141a480148037067c0118527237900560ba8017001a005419680711f8e3ac42c9801a807f19fc10d401b82ea2c3c82682230036067c2a8813501863e8405c401b82ea2c3c00d904d000214cc01f801f063e04740d8821a807f124c09a8049018602e428d8f8d007600fc033c8e508ce250426f8982807f105c42e847502520e7c158893e802f05d40068015002e127c1a28369005214543b1814903ee111c1c980d91f0a01440b181350402033c10c82530209005e0ba80170046134c014c0290765005e0cf83911ef61d8c0fb4015800200340ba8049026a01fc0078097002e05e467e806706fe00fc0398427037a39148858441072600542938145017e080c0408f0b1e12360c0848f06810313d40408645010e015c07b8dd8810f07d4457408185e2071c11e88b103ea29e203fcb0f0462036200bc00d02ea025c00b8179028a05a40f5407383aa0dfc0c1407180ce4282030c11b0119001e114832b000d00660cf82291f8e008c00c839119a5017e030805f1c99014e0248135001a00bc03885f300e6063c4708053034901ce489800d005e247409a80711ace216a038c91900db000c0064053859a0822027c93110ce1a744a34045818202fc0434035818201ec0588050805f07942b9855703c604d40298049006a0844001820f040a06e4027802f01b2011403e816304f6026a02ec50302790166142833880a707940f181b9006a014c02c86d10d26155c017405983ca078c01a80530a5a) (ReplayFast.packedGroup 5 0x600680110006002c29780190b0614cc0698135000e001403e805308f207bc00e82170002045200ec87f11b200060ec80008033004409a8005001614540068011000614bc29980d30032250c2128926803315fc8094011826a218c1668923002224f4408893f001e081406983af1282245c0c684df115d004609a8863001614540cf821d128211ec20b892d046624fc158844d0b5200440f788c30ee2047c46a400783da002c28a8025001a03647fa8007004d005e09a88648027012409a885d11c6005c48f400b8016004c49140178a06249a009c00b026a218c00c801700160b340098205003a204449f401d801a00a4196832b002606bc005893c8027002c09a89410022004c46a80e920120564069800f127d006e350800f01a5006600584171259005e024800b11d1004e056800d00520cac196801701fe030405e8ff50452004a00bc19f0aa20ed407f80750bca453a009c1ed001a03041d3806f0151002e014819f026a0034195856f0aea151c0d881e9000a004c005833b09e60dfc1148017068e014c030819d08f20f74228909f071a030c04e8124802f04d4002800d000600bc02480930186025c00b84350032247a005c57503d204d4002856f0a8e002c009800d000600bc0248135003a006a005c57501ba00340cf80c10aa2014405d83b500ee020c0d880bf00fa07a42b7832b065a000c0178049005a01e411b90b3096209f48028fc113461b24005804a803b01240758b7118c23e0447786a11b7d004e006802f00920b6c16688ee801707ac0f086df17de410a004c035001900160068049005e0024005818f10aa001443481ff0131002e024885510ce002c42e8009059e2042005c00d005e21a2004c06d10c9001606981fb043d0006000800901b9000609a8001000a00340058003005e03040e9801d0092004c20e89248027014c04587a1002635a42a3804f00ba0ac42b88944803b0014005800d000603040e98049005e006e48f80190115004e00a81750032307c4a480df10cd002e002800d00120e04195800100ee0184009801b020a019403480cb0016159c11284588017067c00582210c3a078c228839105d1006e0048001000a004c496809f0b66105c227885d157629041128d7515b5004e0008005125a012420b803680173cac7988f2307f6374a002c00d00920304004817507020cac36381ed033e06e405f8077000a2c3c00580030466004c0cd86010d91004e22383df017607c4022400b801205d41c086c7065603040f6819f017e01dc0028b0f0372002c22383df234202ec022828f0a16008c00981750d9213dc078856d12c5004e37d8f990039)) (q (ReplayFast.packedGroup 4 0x307c6b3801a800300240008003001a001c0178005084a247c494890503da063c493805308be003a001c009001a001c001802f000a00044858945124a116c005892f03da063c4a18053001f0e3c26283028017001430a8009000e0f6c0294009801a001c001802f000a000402488df11de23ac3c78d67119223940f6818f11da238422f8871071e228426287710e66434c1d74007800a012447482cd000e24f40048205127e204449140098092001c22c81ed11d2000449e8005059a24244a08917071e248c22d8811098a24fc00786f10321001e02488e9000e230c0058941001208cc49f844d1245002602488e9000e230c15680090009002e02a892d082e248a003c04911d2001407d893f0562001c004cc1f1259001e000804911d203ec49f80051212045c02a800712820f6423d84bb0ad2245a003c04911d203ec49f800503da01541828940800b04d4431813500090006000800b0092001c29788e8800f0124000813510aa002c28a800d11da004400988eb002e00bc29988ef002a359c31388e50ee207b40038f811616266c22383df001203da00bc001009223a2009c0010092004c00640118002012400680110027000c47440118002012407140018032002c008852f001a000c28a80010026031c2c480170b5216243b887e1125d) (ReplayFast.packedGroup 0 0x4800d000e00bc00280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27034 : (runProg 6 (evenMask 217) (s27034,get4 s27034 0) p27034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [12] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h78 h80 h83 h88 h103 h104 h106 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4352,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1286 93),Z5451,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2231,Z6288,Z2231,Z2231⟩,⟨Z3085,(R Z7209 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5087 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1468 29),(R Z5757 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),(R Z6494 u28 28),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3313,(R Z7492 u83 83),Z3313,Z3313⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5156 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u80 Z1638 80),Z5956,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2653 u56 56),Z6680,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3635,(R (R (R Z7622 u64 64) u83 83) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z999,Z5298,Z999,Z999⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6101,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2942,(R (R Z6965 u83 83) u116 116),Z2942,Z2942⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4442 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1343,(R Z5525 u106 106),Z1343,Z1343⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6384,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7239 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z320,(R (R Z5104 u14 14) u78 78),Z320,Z320⟩,⟨(R u93 Z1495 93),(R Z5793 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,(R Z7510 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5173 u14 14) u78 78) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨Z2764,(R Z6725 u116 116),Z2764,Z2764⟩,⟨Z3691,(R Z7655 u88 88),Z3691,Z3691⟩⟩,⟨⟨(R u29 Z1057 29),(R Z5336 u56 56),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1943,(R Z6148 u116 116),Z1943,Z1943⟩,⟨Z2985,(R Z7041 u88 88),Z2985,Z2985⟩,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4647 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1375,(R (R Z5568 u56 56) u106 106),Z1375,Z1375⟩,⟨(R u109 Z2319 109),(R (R Z6418 u83 83) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R Z7308 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5122 u14 14) u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5824 u56 56) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),(R Z6578 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,Z7537,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5189 u14 14) u56 56) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,(R Z6028 u64 64),Z1788,Z1788⟩,⟨Z2784,(R Z6813 u83 83),Z2784,Z2784⟩,⟨Z3767,(R (R Z7691 u28 28) u116 116),Z3767,Z3767⟩⟩,⟨⟨Z1139,Z5377,Z1139,Z1139⟩,⟨Z1986,(R Z6192 u28 28),Z1986,Z1986⟩,⟨Z3018,Z7091,Z3018,Z3018⟩,(R (R Z4187 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5068 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1411 u83 83),Z5693,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2357 109),(R Z6454 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3297,(R (R Z7342 u64 64) u88 88),Z3297,Z3297⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R (R Z5140 u14 14) u78 78) u103 103),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1582 93),(R Z5852 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),(R Z6616 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3572,(R (R (R Z7572 u83 83) u88 88) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z932,Z5241,Z932,Z932⟩,⟨Z1824,Z6066,Z1824,Z1824⟩,⟨(R Z2834 u103 103),(R (R Z6857 u104 104) u116 116),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3848,(R Z7757 u116 116),Z3848,Z3848⟩⟩,⟨⟨Z1167,(R Z5404 u56 56),Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z6240,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3043,(R (R Z7146 u104 104) u116 116),Z3043,Z3043⟩,(R Z4282 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4366,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1299 93),(R Z5469 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2236 u108 108),(R Z6352 u83 83),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3101 u108 108),(R (R Z7221 u83 83) u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z247,(R (R Z5091 u14 14) u78 78),Z247,Z247⟩,⟨(R u29 Z1483 29),(R Z5769 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2435,(R (R Z6504 u28 28) u104 104),Z2435,Z2435⟩,⟨Z3317,(R Z7497 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z5161 u14 14) u56 56) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1645,Z5964,Z1645,Z1645⟩,⟨(R u113 Z2708 113),Z6694,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3644,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z1008,(R Z5307 u56 56),Z1008,Z1008⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6118 u83 83),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2958,(R (R Z6976 u88 88) u116 116),Z2958,Z2958⟩,(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1347,(R Z5538 u56 56),Z1347,Z1347⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6394,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R Z3181 u64 64),Z7248,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z325 u8 8),(R (R (R Z5108 u14 14) u78 78) u106 106),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1499 93),(R Z5800 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R Z6548 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,(R (R Z7516 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1736,(R Z6000 u104 104),Z1736,Z1736⟩,⟨Z2771,Z6748,Z2771,Z2771⟩,⟨Z3733,(R (R Z7662 u88 88) u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u93 Z1082 93),Z5346,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,Z6164,Z1967,Z1967⟩,⟨Z2994,Z7054,Z2994,Z2994⟩,(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4726,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1381 u28 28),(R Z5577 u56 56),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2323 109),(R Z6430 u83 83),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,(R Z7314 u116 116),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5127 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1554 29),(R (R Z5834 u56 56) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R Z7544 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z906,Z5193,Z906,Z906⟩,⟨Z1801,Z6036,Z1801,Z1801⟩,⟨Z2801,(R (R Z6823 u88 88) u116 116),Z2801,Z2801⟩,⟨Z3795,(R (R Z7710 u28 28) u104 104),Z3795,Z3795⟩⟩,⟨⟨(R Z1144 u88 88),Z5381,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2003,Z6198,Z2003,Z2003⟩,⟨Z3028,(R (R Z7095 u83 83) u88 88),Z3028,Z3028⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5072 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1443,(R Z5718 u106 106),Z1443,Z1443⟩,⟨Z2382,(R (R Z6462 u88 88) u104 104),Z2382,Z2382⟩,⟨Z3301,(R Z7356 u116 116),Z3301,Z3301⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z5144 u14 14) u56 56) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1592 93),(R Z5865 u56 56),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,(R (R (R Z7577 u64 64) u83 83) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z944,Z5257,Z944,Z944⟩,⟨Z1828,(R Z6078 u116 116),Z1828,Z1828⟩,⟨(R Z2838 u103 103),Z6887,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3857,(R Z7774 u104 104),Z3857,Z3857⟩⟩,⟨⟨(R (R Z1196 u83 83) u88 88),(R Z5413 u56 56),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u44 Z2150 44),(R Z6248 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3047,(R Z7175 u83 83),Z3047,Z3047⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4388,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1327,Z5480,Z1327,Z1327⟩,⟨(R Z2240 u108 108),(R Z6360 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3105,(R (R Z7230 u88 88) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z5096 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1487 93),(R Z5773 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R Z6520 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,(R (R Z7501 u28 28) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5976,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2726 113),Z6702,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3651,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z1038 u83 83) u88 88) u116 116),Z5317,(R (R (R Z1038 u83 83) u88 88) u116 116),(R (R (R Z1038 u83 83) u88 88) u116 116)⟩,⟨(R u109 Z1905 109),(R Z6128 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2965,(R Z6993 u104 104),Z2965,Z2965⟩,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1353,Z5548,Z1353,Z1353⟩,⟨(R u45 Z2310 45),(R (R Z6402 u83 83) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3196,Z7262,Z3196,Z3196⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5112 u14 14) u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1504 29),(R Z5812 u56 56),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),Z6558,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,Z7522,Z3434,Z3434⟩⟩,⟨⟨Z776,(R (R Z5181 u14 14) u78 78),Z776,Z776⟩,⟨(R Z1759 u106 106),Z6012,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2775,(R Z6795 u28 28),Z2775,Z2775⟩,⟨Z3741,(R (R Z7674 u88 88) u116 116),Z3741,Z3741⟩⟩,⟨⟨Z1106,(R Z5359 u56 56),Z1106,Z1106⟩,⟨(R Z1972 u104 104),(R Z6184 u83 83),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2998 u106 106),(R Z7082 u83 83),(R Z2998 u106 106),(R Z2998 u106 106)⟩,(R (R Z4171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5060 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1390,(R Z5626 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2328 109),(R Z6438 u83 83),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,(R Z7323 u83 83),Z3261,Z3261⟩⟩,⟨⟨Z459,(R (R Z5132 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1564 29),(R (R Z5839 u56 56) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,(R (R Z7556 u64 64) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z923,(R Z5204 u56 56),Z923,Z923⟩,⟨Z1815,(R Z6050 u83 83),Z1815,Z1815⟩,⟨(R Z2809 u56 56),(R (R Z6833 u28 28) u116 116),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3811,(R (R Z7721 u28 28) u116 116),Z3811,Z3811⟩⟩,⟨⟨Z1148,(R (R Z5393 u56 56) u103 103),Z1148,Z1148⟩,⟨(R Z2052 u8 8),(R Z6210 u116 116),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3032,(R (R Z7112 u88 88) u116 116),Z3032,Z3032⟩,Z4254⟩⟩,⟨⟨⟨Z141,(R (R Z5079 u14 14) u78 78),Z141,Z141⟩,⟨Z1450,(R Z5735 u106 106),Z1450,Z1450⟩,⟨(R u45 Z2393 45),(R Z6474 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3305,(R (R Z7371 u104 104) u116 116),Z3305,Z3305⟩⟩,⟨⟨Z531,(R (R Z5148 u14 14) u78 78),Z531,Z531⟩,⟨Z1604,(R Z5906 u88 88),Z1604,Z1604⟩,⟨(R u113 Z2612 113),(R Z6660 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3614,(R (R Z7589 u83 83) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z960,(R Z5278 u106 106),Z960,Z960⟩,⟨(R u44 Z1832 44),Z6086,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6946 u83 83),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨Z3873,(R (R Z7806 u104 104) u116 116),Z3873,Z3873⟩⟩,⟨⟨Z1202,Z5417,Z1202,Z1202⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,⟨Z3051,(R Z7180 u104 104),Z3051,Z3051⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4410,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1335,(R Z5499 u56 56),Z1335,Z1335⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6368,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7235 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z292,(R (R Z5100 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1491 93),Z5787,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2496 49),(R Z6528 u28 28),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3339,(R (R Z7506 u88 88) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5169 u14 14) u78 78) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5984 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2754,(R Z6710 u64 64),Z2754,Z2754⟩,⟨Z3682,(R Z7648 u88 88),Z3682,Z3682⟩⟩,⟨⟨Z1042,Z5330,Z1042,Z1042⟩,⟨Z1931,Z6136,Z1931,Z1931⟩,⟨Z2973,(R Z7011 u104 104),Z2973,Z2973⟩,(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4558 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1357,Z5556,Z1357,Z1357⟩,⟨(R u109 Z2315 109),(R Z6410 u83 83),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,(R (R Z7282 u64 64) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5117 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1527 93),Z5816,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,(R Z6566 u64 64),Z2522,Z2522⟩,⟨Z3464,(R Z7531 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5185 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1763 u106 106),Z6020,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2779,(R Z6805 u64 64),Z2779,Z2779⟩,⟨Z3762,(R (R Z7684 u64 64) u88 88),Z3762,Z3762⟩⟩,⟨⟨Z1111,Z5373,Z1111,Z1111⟩,⟨(R Z1976 u104 104),(R Z6188 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3006,Z7086,Z3006,Z3006⟩,(R (R Z4179 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5064 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1407 u83 83),(R Z5665 u106 106),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u45 Z2332 45),(R (R Z6446 u64 64) u83 83),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3293,(R Z7334 u88 88),Z3293,Z3293⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5136 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1568 29),(R (R Z5847 u56 56) u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2558 113),(R (R Z6608 u104 104) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3547,(R (R (R Z7567 u28 28) u83 83) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z927,Z5224,Z927,Z927⟩,⟨(R u44 Z1820 44),(R Z6058 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2820,(R Z6840 u104 104),Z2820,Z2820⟩,⟨Z3825,(R Z7733 u104 104),Z3825,Z3825⟩⟩,⟨⟨Z1155,(R (R Z5399 u56 56) u106 106),Z1155,Z1155⟩,⟨Z2083,Z6220,Z2083,Z2083⟩,⟨Z3037,(R Z7124 u28 28),Z3037,Z3037⟩,Z4266⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5083 u14 14) u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1460 u76 76),(R Z5747 u56 56),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2397 45),(R Z6484 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3309,Z7390,Z3309,Z3309⟩⟩,⟨⟨Z555,(R (R Z5152 u14 14) u78 78),Z555,Z555⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5942,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2649 u56 56),(R Z6668 u116 116),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3619,(R (R (R Z7606 u83 83) u104 104) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z992,(R Z5290 u103 103),Z992,Z992⟩,⟨(R u44 Z1836 44),Z6094,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2895 49),(R Z6951 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3879,Z7846,Z3879,Z3879⟩⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z5426,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2206,Z6274,Z2206,Z2206⟩,⟨(R u44 Z3060 44),(R Z7203 u88 88),(R u44 Z3060 44),(R u44 Z3060 44)⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4354 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1287 93),Z5459,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R Z6290 u64 64),Z2232,Z2232⟩,⟨Z3091,(R Z7214 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5088 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1469 29),(R Z5765 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2420 109),(R Z6496 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3314,(R (R Z7493 u83 83) u104 104),Z3314,Z3314⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1639,Z5958,Z1639,Z1639⟩,⟨(R Z2654 u56 56),(R Z6688 u64 64),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3639,(R Z7625 u83 83),Z3639,Z3639⟩⟩,⟨⟨Z1001,(R Z5299 u56 56),Z1001,Z1001⟩,⟨(R (R Z1866 u104 104) u108 108),Z6106,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2946,(R (R Z6971 u28 28) u88 88),Z2946,Z2946⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4450,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1344,Z5526,Z1344,Z1344⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6388,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3158,(R (R Z7240 u28 28) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z5105 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1496 93),(R Z5795 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R Z6538 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,(R (R Z7511 u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z5174 u14 14) u56 56) u78 78) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1733,Z5994,Z1733,Z1733⟩,⟨Z2768,Z6734,Z2768,Z2768⟩,⟨Z3694,(R Z7656 u88 88),Z3694,Z3694⟩⟩,⟨⟨(R u93 Z1070 93),Z5339,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,Z6150,Z1948,Z1948⟩,⟨Z2987,(R Z7042 u28 28),Z2987,Z2987⟩,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4662 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1376,(R Z5569 u106 106),Z1376,Z1376⟩,⟨(R u109 Z2320 109),(R (R Z6420 u83 83) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u64 64),(R Z7309 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R Z5123 u14 14) u56 56) u78 78),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1535 93),(R (R Z5828 u56 56) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2527 49),(R Z6580 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,(R (R Z7540 u104 104) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5190 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨Z2785,(R Z6815 u83 83),Z2785,Z2785⟩,⟨Z3774,(R (R Z7696 u28 28) u64 64),Z3774,Z3774⟩⟩,⟨⟨Z1140,(R Z5378 u56 56),Z1140,Z1140⟩,⟨Z1987,Z6194,Z1987,Z1987⟩,⟨Z3021,Z7092,Z3021,Z3021⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5069 u14 14) u56 56) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1412 u83 83),(R Z5694 u56 56),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2358 109),(R Z6456 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3298,(R Z7343 u28 28),Z3298,Z3298⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z5141 u14 14) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1583 93),(R Z5857 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2578 49),(R Z6620 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3574,(R (R Z7573 u83 83) u88 88),Z3574,Z3574⟩⟩,⟨⟨Z933,Z5248,Z933,Z933⟩,⟨Z1825,Z6068,Z1825,Z1825⟩,⟨Z2835,(R Z6869 u116 116),Z2835,Z2835⟩,⟨Z3850,Z7761,Z3850,Z3850⟩⟩,⟨⟨Z1172,Z5405,Z1172,Z1172⟩,⟨(R Z2133 u106 106),(R Z6242 u83 83),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3044,(R (R Z7151 u64 64) u104 104),Z3044,Z3044⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4370,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1307,(R Z5477 u56 56),Z1307,Z1307⟩,⟨(R Z2237 u108 108),(R Z6354 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7226 u64 64) u83 83),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5093 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1484 93),(R (R Z5770 u56 56) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6510 u28 28) u116 116),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3318,(R Z7498 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z564,(R (R Z5162 u14 14) u78 78),Z564,Z564⟩,⟨(R u80 Z1648 80),Z5966,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2714 113),Z6696,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3645,(R (R (R Z7637 u28 28) u88 88) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z1029,(R Z5309 u56 56),Z1029,Z1029⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z6120 u83 83),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2959,(R Z6980 u88 88),Z2959,Z2959⟩,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4470,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1348,Z5542,Z1348,Z1348⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6396,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R Z3182 u64 64),(R Z7249 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z5109 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1500,(R Z5801 u106 106),Z1500,Z1500⟩,⟨(R u113 Z2512 113),Z6550,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3384,(R Z7517 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5178 u14 14) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1750,(R Z6006 u116 116),Z1750,Z1750⟩,⟨Z2772,Z6750,Z2772,Z2772⟩,⟨Z3735,(R (R Z7663 u88 88) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u93 Z1083 93),Z5349,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1968,(R Z6168 u64 64),Z1968,Z1968⟩,⟨(R Z2995 u106 106),(R Z7056 u88 88),(R Z2995 u106 106),(R Z2995 u106 106)⟩,(R (R Z4167 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5057 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1383 u28 28),(R Z5581 u56 56),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2324 109),(R Z6432 u83 83),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,Z7318,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5128 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1555 29),(R Z5836 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z6590,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,(R (R Z7545 u64 64) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z907,Z5194,Z907,Z907⟩,⟨(R Z1812 u103 103),Z6038,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2802,(R Z6824 u88 88),Z2802,Z2802⟩,⟨Z3799,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3799,Z3799⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5383 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2031,Z6200,Z2031,Z2031⟩,⟨Z3029,(R (R Z7101 u83 83) u116 116),Z3029,Z3029⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5073 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1444,(R (R Z5728 u56 56) u103 103),Z1444,Z1444⟩,⟨(R u45 Z2384 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3302,Z7358,Z3302,Z3302⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5145 u14 14) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1593 93),Z5867,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),(R Z6654 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3594,(R (R (R Z7582 u28 28) u83 83) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z957,Z5262,Z957,Z957⟩,⟨(R u44 Z1829 44),(R Z6080 u116 116),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2839 u103 103),(R Z6906 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3861,(R Z7785 u116 116),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1197 u83 83) u88 88),(R Z5414 u56 56),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u44 Z2151 44),(R Z6250 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3048,(R Z7177 u28 28),Z3048,Z3048⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4390 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1328 u28 28),(R Z5483 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2241,Z6362,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7232 u88 88) u116 116),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z5097 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1488 93),(R Z5775 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),(R Z6522 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3327,(R Z7502 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z5166 u14 14) u78 78) u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5978 u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2731,Z6704,Z2731,Z2731⟩,⟨Z3672,(R (R Z7644 u88 88) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z5318,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R u109 Z1906 109),Z6130,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2967,(R Z6995 u116 116),Z2967,Z2967⟩,(R (R Z4139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1354,(R Z5552 u106 106),Z1354,Z1354⟩,⟨(R u45 Z2312 45),(R (R Z6404 u83 83) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3197,(R (R Z7266 u104 104) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z5113 u14 14) u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1505 29),(R Z5813 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z6560,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R Z7523 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5182 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1760 u106 106),Z6014,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2776,(R Z6798 u104 104),Z2776,Z2776⟩,⟨Z3756,(R (R Z7675 u88 88) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z1107,Z5360,Z1107,Z1107⟩,⟨(R Z1973 u104 104),(R Z6185 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2999,(R Z7083 u88 88),Z2999,Z2999⟩,(R (R (R Z4174 u14 14) u56 56) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5061 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1392,(R Z5631 u103 103),Z1392,Z1392⟩,⟨Z2329,(R Z6440 u83 83),Z2329,Z2329⟩,⟨Z3263,(R Z7330 u83 83),Z3263,Z3263⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z5133 u14 14) u78 78),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1565 29),(R Z5840 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),(R Z6598 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,Z7559,Z3540,Z3540⟩⟩,⟨⟨Z924,Z5205,Z924,Z924⟩,⟨(R Z1817 u103 103),(R Z6052 u83 83),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2815,(R Z6834 u28 28),Z2815,Z2815⟩,⟨Z3813,(R (R (R Z7722 u28 28) u64 64) u116 116),Z3813,Z3813⟩⟩,⟨⟨Z1149,(R Z5396 u103 103),Z1149,Z1149⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6212 u116 116),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3033,(R Z7114 u88 88),Z3033,Z3033⟩,Z4256⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5080 u14 14) u78 78) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1452,(R Z5737 u106 106),Z1452,Z1452⟩,⟨(R u45 Z2394 45),(R Z6476 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3306,(R Z7375 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z550,(R (R (R Z5149 u14 14) u78 78) u103 103),Z550,Z550⟩,⟨Z1606,(R Z5930 u116 116),Z1606,Z1606⟩,⟨(R u113 Z2613 113),(R Z6662 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,(R (R Z7591 u83 83) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z962,Z5282,Z962,Z962⟩,⟨(R u44 Z1833 44),Z6088,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),(R Z6947 u88 88),(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩,⟨Z3874,(R Z7810 u104 104),Z3874,Z3874⟩⟩,⟨⟨Z1203,Z5421,Z1203,Z1203⟩,⟨(R u44 Z2197 44),(R Z6262 u104 104),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3052,(R Z7182 u116 116),Z3052,Z3052⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4418,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1337,Z5506,Z1337,Z1337⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6378 u116 116),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7236 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5101 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1492 93),Z5788,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),(R (R Z6530 u28 28) u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3351,(R Z7507 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5986 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2757 u56 56),(R Z6712 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3684,(R Z7649 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u29 Z1044 29),Z5331,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R Z6138 u104 104),Z1936,Z1936⟩,⟨Z2976,Z7029,Z2976,Z2976⟩,(R (R Z4147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4562 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,Z5558,Z1358,Z1358⟩,⟨(R u109 Z2316 109),(R Z6412 u83 83),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z7285,Z3207,Z3207⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1528 93),(R (R (R Z5819 u56 56) u103 103) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),(R Z6568 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,(R Z7533 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5186 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨Z2780,(R (R Z6806 u83 83) u88 88),Z2780,Z2780⟩,⟨Z3763,(R (R Z7686 u64 64) u88 88),Z3763,Z3763⟩⟩,⟨⟨Z1114,(R Z5374 u103 103),Z1114,Z1114⟩,⟨Z1978,(R Z6189 u28 28),Z1978,Z1978⟩,⟨Z3009,(R Z7087 u104 104),Z3009,Z3009⟩,(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1408 u83 83),Z5666,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u45 Z2334 45),(R (R Z6448 u64 64) u83 83),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3294,(R (R Z7335 u88 88) u104 104),Z3294,Z3294⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5137 u14 14) u78 78),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1569 29),(R (R Z5849 u56 56) u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2574 u116 116),(R Z6610 u104 104),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3563,(R (R Z7568 u83 83) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z929,Z5226,Z929,Z929⟩,⟨Z1821,(R Z6060 u28 28),Z1821,Z1821⟩,⟨Z2822,(R Z6842 u116 116),Z2822,Z2822⟩,⟨Z3830,(R Z7735 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z1158,(R Z5400 u106 106),Z1158,Z1158⟩,⟨(R u45 Z2084 45),Z6224,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3038,(R Z7129 u104 104),Z3038,Z3038⟩,Z4274⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z5084 u14 14) u56 56) u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1462 u76 76),(R Z5749 u56 56),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2398 45),(R Z6486 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3310,(R (R Z7489 u83 83) u88 88),Z3310,Z3310⟩⟩,⟨⟨Z556,(R (R (R Z5153 u14 14) u56 56) u78 78),Z556,Z556⟩,⟨(R (R Z1630 u16 16) u64 64),Z5946,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2650 u56 56),(R (R Z6672 u64 64) u116 116),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3620,(R (R (R Z7611 u64 64) u83 83) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z993,(R Z5291 u103 103),Z993,Z993⟩,⟨Z1837,Z6096,Z1837,Z1837⟩,⟨(R u113 Z2921 113),(R Z6953 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3880⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z5427 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2209,Z6278,Z2209,Z2209⟩,⟨(R u44 Z3066 44),(R Z7204 u28 28),(R u44 Z3066 44),(R u44 Z3066 44)⟩,Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4358,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1292 93),Z5464,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2233,(R Z6292 u64 64),Z2233,Z2233⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7215 u83 83) u88 88),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5089 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1473 29),(R Z5767 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R Z6500 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3315,(R (R Z7495 u83 83) u116 116),Z3315,Z3315⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z5158 u14 14) u78 78) u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u80 Z1642 80),Z5960,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2682 49),Z6690,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3641,(R (R Z7629 u64 64) u83 83),Z3641,Z3641⟩⟩,⟨⟨Z1002,Z5302,Z1002,Z1002⟩,⟨(R (R Z1867 u104 104) u116 116),Z6114,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2947,(R Z6973 u88 88),Z2947,Z2947⟩,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4454 u56 56),Z35,Z35⟩,⟨Z1345,Z5529,Z1345,Z1345⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6390,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z3179 u64 64),(R (R Z7242 u28 28) u116 116),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z5106 u14 14) u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1497 93),(R (R Z5798 u56 56) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R Z6540 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,(R Z7513 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5175 u14 14) u78 78) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1734,Z5996,Z1734,Z1734⟩,⟨Z2769,(R Z6735 u83 83),Z2769,Z2769⟩,⟨Z3726,(R Z7658 u88 88),Z3726,Z3726⟩⟩,⟨⟨(R u93 Z1076 93),Z5342,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,Z6154,Z1956,Z1956⟩,⟨Z2990,Z7050,Z2990,Z2990⟩,(R (R (R Z4162 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4666 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1378,(R Z5573 u56 56),Z1378,Z1378⟩,⟨(R u109 Z2321 109),(R (R Z6426 u83 83) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3235 u64 64),Z7311,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z406,(R (R Z5125 u14 14) u78 78),Z406,Z406⟩,⟨(R Z1552 u78 78),(R Z5831 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2528 49),Z6582,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,(R Z7542 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z883,(R (R Z5191 u14 14) u78 78),Z883,Z883⟩,⟨Z1799,Z6032,Z1799,Z1799⟩,⟨Z2786,(R (R Z6817 u64 64) u83 83),Z2786,Z2786⟩,⟨Z3793,(R (R Z7704 u28 28) u64 64),Z3793,Z3793⟩⟩,⟨⟨(R Z1142 u88 88),Z5379,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,Z6196,Z1996,Z1996⟩,⟨Z3023,Z7093,Z3023,Z3023⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5070 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1440,Z5701,Z1440,Z1440⟩,⟨(R u109 Z2363 109),(R Z6458 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3299,(R (R Z7345 u28 28) u104 104),Z3299,Z3299⟩⟩,⟨⟨Z512,(R (R Z5142 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1590 93),(R Z5859 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),(R Z6624 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3575,(R (R Z7575 u83 83) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z934,Z5253,Z934,Z934⟩,⟨(R u44 Z1826 44),(R Z6070 u104 104),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2836 u103 103),(R (R Z6873 u64 64) u116 116),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3854,(R Z7768 u64 64),Z3854,Z3854⟩⟩,⟨⟨Z1174,(R Z5408 u56 56),Z1174,Z1174⟩,⟨Z2146,(R Z6244 u83 83),Z2146,Z2146⟩,⟨Z3045,Z7165,Z3045,Z3045⟩,(R Z4298 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1316,Z5478,Z1316,Z1316⟩,⟨(R Z2238 u108 108),(R Z6356 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7227 u28 28) u88 88),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1485 93),(R Z5771 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2471 80),(R (R Z6512 u28 28) u116 116),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3319,(R Z7499 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z5163 u14 14) u78 78),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u80 Z1651 80),Z5968,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2719 113),(R Z6698 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3647,(R (R Z7638 u28 28) u88 88),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z5311,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1871,(R Z6122 u88 88),Z1871,Z1871⟩,⟨Z2962,(R (R Z6981 u64 64) u88 88),Z2962,Z2962⟩,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4526 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1349,(R Z5543 u103 103),Z1349,Z1349⟩,⟨(R u44 Z2263 44),(R Z6398 u64 64),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3183,(R Z7251 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5110 u14 14) u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1501 29),(R Z5807 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),Z6552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3385,(R Z7520 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z5179 u14 14) u56 56) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1751,(R Z6008 u116 116),Z1751,Z1751⟩,⟨Z2773,(R Z6752 u88 88),Z2773,Z2773⟩,⟨Z3738,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3738,Z3738⟩⟩,⟨⟨Z1095,Z5350,Z1095,Z1095⟩,⟨Z1969,Z6180,Z1969,Z1969⟩,⟨(R Z2996 u106 106),Z7059,(R Z2996 u106 106),(R Z2996 u106 106)⟩,(R (R Z4169 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5058 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1384 u28 28),(R Z5583 u56 56),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2325 109),(R Z6434 u83 83),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3259,(R (R Z7320 u83 83) u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1556 29),(R Z5837 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6592,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R Z7552 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z908,Z5197,Z908,Z908⟩,⟨(R Z1813 u103 103),Z6046,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2803,(R Z6826 u88 88),Z2803,Z2803⟩,⟨Z3800,(R (R Z7718 u28 28) u116 116),Z3800,Z3800⟩⟩,⟨⟨Z1146,(R Z5386 u56 56),Z1146,Z1146⟩,⟨Z2032,(R Z6204 u104 104),Z2032,Z2032⟩,⟨Z3030,(R (R Z7106 u64 64) u83 83),Z3030,Z3030⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5075 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1446,(R Z5732 u106 106),Z1446,Z1446⟩,⟨(R u45 Z2385 45),(R (R Z6470 u88 88) u116 116),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3303,(R Z7362 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5146 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1594 93),Z5874,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),(R Z6656 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3596,(R (R Z7586 u28 28) u83 83),Z3596,Z3596⟩⟩,⟨⟨Z958,(R Z5264 u56 56),Z958,Z958⟩,⟨Z1830,Z6082,Z1830,Z1830⟩,⟨Z2868,Z6907,Z2868,Z2868⟩,⟨Z3866,(R (R Z7786 u64 64) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R Z1198 u88 88),Z5415,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2152 44),Z6256,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3049,Z7178,Z3049,Z3049⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4392 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1329 u28 28),(R (R Z5484 u56 56) u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 Z2245 44),Z6364,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7233 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5098 u14 14) u56 56) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1489 93),Z5776,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),(R Z6524 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,(R Z7503 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z618,(R (R (R Z5167 u14 14) u78 78) u103 103),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5980 u83 83),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,(R Z6706 u64 64),Z2734,Z2734⟩,⟨Z3675,(R (R Z7646 u88 88) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z1040 u83 83) u88 88) u116 116),Z5321,(R (R (R Z1040 u83 83) u88 88) u116 116),(R (R (R Z1040 u83 83) u88 88) u116 116)⟩,⟨(R Z1920 u103 103),Z6132,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2968,Z7004,Z2968,Z2968⟩,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4554,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1355,Z5553,Z1355,Z1355⟩,⟨(R u109 Z2313 109),(R (R Z6406 u28 28) u83 83),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3198,(R Z7269 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z340,(R (R Z5114 u14 14) u78 78),Z340,Z340⟩,⟨(R u29 Z1507 29),Z5814,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6562,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z7525 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z5183 u14 14) u56 56) u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1761,Z6016,Z1761,Z1761⟩,⟨Z2777,Z6801,Z2777,Z2777⟩,⟨Z3758,(R (R (R Z7677 u64 64) u88 88) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z1108,Z5363,Z1108,Z1108⟩,⟨(R Z1974 u104 104),(R Z6186 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3003,(R Z7084 u28 28),Z3003,Z3003⟩,(R (R (R Z4175 u14 14) u56 56) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5062 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1393,(R Z5643 u56 56),Z1393,Z1393⟩,⟨(R u45 Z2330 45),(R Z6442 u83 83),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3291,(R (R Z7331 u64 64) u83 83),Z3291,Z3291⟩⟩,⟨⟨(R u12 Z473 12),(R (R (R Z5134 u14 14) u56 56) u78 78),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1566 29),(R Z5844 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2556 113),(R Z6600 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3542,Z7562,Z3542,Z3542⟩⟩,⟨⟨Z925,Z5208,Z925,Z925⟩,⟨Z1818,(R Z6054 u88 88),Z1818,Z1818⟩,⟨Z2817,(R (R Z6838 u28 28) u64 64),Z2817,Z2817⟩,⟨Z3816,(R Z7725 u28 28),Z3816,Z3816⟩⟩,⟨⟨Z1151,(R Z5397 u106 106),Z1151,Z1151⟩,⟨(R (R Z2055 u8 8) u56 56),Z6214,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3034,(R Z7116 u88 88),Z3034,Z3034⟩,Z4258⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R (R Z5081 u14 14) u78 78) u106 106),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1454,Z5738,Z1454,Z1454⟩,⟨(R u45 Z2395 45),(R Z6478 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3307,(R Z7386 u116 116),Z3307,Z3307⟩⟩,⟨⟨Z551,(R (R (R Z5150 u14 14) u78 78) u106 106),Z551,Z551⟩,⟨(R (R Z1627 u16 16) u28 28),Z5935,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2615 113),(R Z6664 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3616,(R (R Z7599 u83 83) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z989,Z5284,Z989,Z989⟩,⟨Z1834,Z6090,Z1834,Z1834⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),Z6949,(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩,⟨Z3875,(R Z7835 u116 116),Z3875,Z3875⟩⟩,⟨⟨Z1206,Z5422,Z1206,Z1206⟩,⟨(R u44 Z2198 44),(R Z6270 u116 116),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3054,Z7185,Z3054,Z3054⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1341,Z5507,Z1341,Z1341⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6380 u116 116),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7237 u64 64) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z300,(R (R Z5102 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1493 93),(R (R Z5789 u103 103) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R (R Z6532 u28 28) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,(R Z7508 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5171 u14 14) u78 78) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5988 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2762,(R Z6718 u83 83),Z2762,Z2762⟩,⟨Z3689,(R (R Z7651 u64 64) u88 88),Z3689,Z3689⟩⟩,⟨⟨(R u29 Z1050 29),(R Z5332 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1937,(R Z6140 u104 104),Z1937,Z1937⟩,⟨Z2979,Z7037,Z2979,Z2979⟩,(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4586,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1359,(R (R Z5562 u56 56) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2317 109),(R Z6414 u83 83),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,(R Z7291 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5820 u103 103) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),(R Z6570 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,Z7534,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5187 u14 14) u56 56) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1786,Z6024,Z1786,Z1786⟩,⟨Z2781,(R (R Z6807 u28 28) u83 83),Z2781,Z2781⟩,⟨Z3764,(R (R Z7687 u64 64) u88 88),Z3764,Z3764⟩⟩,⟨⟨Z1127,(R Z5375 u106 106),Z1127,Z1127⟩,⟨Z1983,(R Z6190 u28 28),Z1983,Z1983⟩,⟨Z3012,(R Z7089 u116 116),Z3012,Z3012⟩,(R (R Z4183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5066 u14 14) u78 78) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1409,(R (R Z5683 u56 56) u103 103),Z1409,Z1409⟩,⟨(R u45 Z2335 45),(R (R Z6450 u28 28) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3295,(R (R Z7337 u88 88) u116 116),Z3295,Z3295⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5138 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1580 93),(R Z5850 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R Z6612 u104 104),Z2575,Z2575⟩,⟨Z3564,(R (R Z7569 u83 83) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z930,(R Z5228 u106 106),Z930,Z930⟩,⟨Z1822,Z6062,Z1822,Z1822⟩,⟨Z2828,(R Z6848 u104 104),Z2828,Z2828⟩,⟨Z3843,(R (R Z7742 u104 104) u116 116),Z3843,Z3843⟩⟩,⟨⟨Z1160,(R Z5401 u106 106),Z1160,Z1160⟩,⟨(R u109 Z2121 109),Z6228,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3041,(R Z7131 u116 116),Z3041,Z3041⟩,Z4275⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5085 u14 14) u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1464 u76 76),(R Z5753 u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2409 109),(R Z6488 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3311,(R (R Z7490 u28 28) u83 83),Z3311,Z3311⟩⟩,⟨⟨Z557,(R (R Z5154 u14 14) u78 78),Z557,Z557⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5950 u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2651 u56 56),Z6674,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3632,(R (R Z7618 u83 83) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z995,(R Z5295 u106 106),Z995,Z995⟩,⟨(R u44 Z1838 44),(R Z6098 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2927 113),(R Z6958 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3881⟩,⟨⟨(R u29 Z1255 29),Z5437,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨Z3079,Z7206,Z3079,Z3079⟩,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4362,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1293 93),Z5467,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,(R Z6350 u83 83),Z2235,Z2235⟩,⟨(R Z3100 u116 116),(R (R Z7216 u28 28) u83 83),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z244,(R (R Z5090 u14 14) u78 78),Z244,Z244⟩,⟨(R u29 Z1477 29),(R Z5768 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),(R (R Z6502 u28 28) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3316,(R Z7496 u83 83),Z3316,Z3316⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5160 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u80 Z1644 80),Z5962,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2705,Z6692,Z2705,Z2705⟩,⟨Z3642,(R (R Z7633 u28 28) u88 88),Z3642,Z3642⟩⟩,⟨⟨Z1005,(R Z5303 u56 56),Z1005,Z1005⟩,⟨(R (R Z1868 u108 108) u116 116),Z6116,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2953,(R (R Z6974 u88 88) u104 104),Z2953,Z2953⟩,(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4458,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1346,Z5531,Z1346,Z1346⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6392,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3180 u64 64),(R Z7245 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z5107 u14 14) u78 78) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1498 93),(R Z5799 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),(R Z6546 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,(R (R Z7514 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z750,(R (R (R Z5176 u14 14) u78 78) u106 106),Z750,Z750⟩,⟨Z1735,(R Z5998 u104 104),Z1735,Z1735⟩,⟨Z2770,(R Z6742 u116 116),Z2770,Z2770⟩,⟨Z3729,(R (R (R Z7661 u88 88) u104 104) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5345 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z6156,Z1957,Z1957⟩,⟨(R Z2993 u106 106),(R Z7052 u64 64),(R Z2993 u106 106),(R Z2993 u106 106)⟩,(R (R (R Z4163 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1380,Z5574,Z1380,Z1380⟩,⟨(R u109 Z2322 109),(R (R Z6428 u83 83) u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,(R Z7312 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5126 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R (R Z5832 u56 56) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R Z7543 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z894,(R (R Z5192 u14 14) u78 78),Z894,Z894⟩,⟨Z1800,Z6034,Z1800,Z1800⟩,⟨Z2787,(R (R Z6818 u28 28) u88 88),Z2787,Z2787⟩,⟨Z3794,(R (R (R Z7706 u28 28) u104 104) u116 116),Z3794,Z3794⟩⟩,⟨⟨(R Z1143 u88 88),Z5380,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2001,Z6197,Z2001,Z2001⟩,⟨Z3026,(R Z7094 u64 64),Z3026,Z3026⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5071 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1441,Z5716,Z1441,Z1441⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6460 u88 88),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3300,(R (R Z7352 u28 28) u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5143 u14 14) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1591 93),(R Z5864 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,(R (R Z7576 u83 83) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z941,(R Z5254 u56 56),Z941,Z941⟩,⟨(R u44 Z1827 44),(R Z6072 u104 104),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2837 u103 103),Z6876,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3855,(R (R Z7770 u104 104) u116 116),Z3855,Z3855⟩⟩,⟨⟨(R (R Z1195 u83 83) u88 88),(R Z5412 u56 56),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u44 Z2149 44),(R Z6246 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3046,(R Z7169 u64 64),Z3046,Z3046⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1324,Z5479,Z1324,Z1324⟩,⟨(R Z2239 u108 108),(R Z6358 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3104 u108 108) u116 116),(R Z7229 u88 88),(R (R Z3104 u108 108) u116 116),(R (R Z3104 u108 108) u116 116)⟩⟩,⟨⟨(R u72 Z276 72),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1486 93),(R Z5772 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6516 u28 28),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3320,(R (R Z7500 u64 64) u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5164 u14 14) u78 78),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R Z1654 u88 88),Z5974,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2720 113),(R Z6700 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3649,(R (R Z7641 u28 28) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z1037 u83 83) u88 88) u116 116),Z5313,(R (R (R Z1037 u83 83) u88 88) u116 116),(R (R (R Z1037 u83 83) u88 88) u116 116)⟩,⟨(R u45 Z1873 45),(R Z6124 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2964,(R (R Z6991 u28 28) u64 64),Z2964,Z2964⟩,(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4538 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1351,(R Z5544 u106 106),Z1351,Z1351⟩,⟨(R u45 Z2297 45),(R Z6400 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3195,(R Z7259 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z5111 u14 14) u56 56) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1502 29),(R Z5811 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z6556,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3433,(R (R Z7521 u28 28) u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5180 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1757,Z6010,Z1757,Z1757⟩,⟨Z2774,(R Z6794 u88 88),Z2774,Z2774⟩,⟨Z3739,(R (R Z7673 u88 88) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z1096,Z5353,Z1096,Z1096⟩,⟨(R Z1971 u104 104),(R Z6182 u83 83),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2997 u106 106),Z7066,(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5059 u14 14) u78 78),Z88,Z88⟩,⟨(R Z1385 u28 28),Z5585,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2326 109),(R Z6436 u83 83),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,(R (R Z7321 u28 28) u83 83),Z3260,Z3260⟩⟩,⟨⟨Z455,(R (R (R Z5131 u14 14) u78 78) u106 106),Z455,Z455⟩,⟨(R u29 Z1557 29),(R Z5838 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2553 113),Z6594,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3505,(R Z7553 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z920,Z5198,Z920,Z920⟩,⟨(R Z1814 u103 103),Z6048,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2807,(R (R Z6828 u64 64) u88 88),Z2807,Z2807⟩,⟨Z3806,(R (R Z7720 u28 28) u116 116),Z3806,Z3806⟩⟩,⟨⟨(R Z1147 u88 88),Z5389,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,(R Z6209 u116 116),Z2041,Z2041⟩,⟨Z3031,(R (R Z7107 u28 28) u88 88),Z3031,Z3031⟩,Z4250⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R Z5078 u14 14) u78 78),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1448,(R Z5733 u106 106),Z1448,Z1448⟩,⟨(R u45 Z2386 45),(R (R Z6472 u88 88) u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3304,(R Z7364 u116 116),Z3304,Z3304⟩⟩,⟨⟨Z524,(R (R Z5147 u14 14) u78 78),Z524,Z524⟩,⟨(R u93 Z1595 93),Z5899,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2591 49),(R Z6658 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3613,(R (R (R Z7587 u28 28) u64 64) u83 83),Z3613,Z3613⟩⟩,⟨⟨Z959,Z5271,Z959,Z959⟩,⟨Z1831,Z6084,Z1831,Z1831⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z6921 u28 28),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,⟨Z3868,Z7789,Z3868,Z3868⟩⟩,⟨⟨(R (R Z1199 u83 83) u88 88),Z5416,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2156,Z6258,Z2156,Z2156⟩,⟨Z3050,Z7179,Z3050,Z3050⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4406 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1330 u28 28),(R Z5487 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6366,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7234 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5099 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1490 93),Z5780,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2495 49),(R Z6526 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3335,(R (R Z7504 u88 88) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z5168 u14 14) u56 56) u78 78) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5982 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2742,(R Z6708 u64 64),Z2742,Z2742⟩,⟨Z3680,(R Z7647 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R Z5323 u56 56),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨Z2970,(R (R Z7010 u104 104) u116 116),Z2970,Z2970⟩,(R (R Z4143 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4556,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,(R Z5555 u56 56),Z1356,Z1356⟩,⟨(R u109 Z2314 109),(R (R Z6408 u28 28) u83 83),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R Z7280 u116 116),Z3205,Z3205⟩⟩,⟨⟨Z343,(R (R Z5116 u14 14) u78 78),Z343,Z343⟩,⟨(R u29 Z1509 29),Z5815,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),Z6564,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,Z7528,Z3463,Z3463⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5184 u14 14) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1762 u106 106),Z6018,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2778,Z6803,Z2778,Z2778⟩,⟨Z3759,(R Z7680 u88 88),Z3759,Z3759⟩⟩,⟨⟨Z1109,Z5367,Z1109,Z1109⟩,⟨Z1975,(R Z6187 u88 88),Z1975,Z1975⟩,⟨Z3005,Z7085,Z3005,Z3005⟩,(R (R Z4178 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5063 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1396,(R Z5656 u106 106),Z1396,Z1396⟩,⟨(R u45 Z2331 45),(R Z6444 u83 83),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3292,(R (R Z7332 u28 28) u88 88),Z3292,Z3292⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5135 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1567 29),(R Z5846 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),(R (R Z6606 u104 104) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3545,(R Z7565 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z926,Z5211,Z926,Z926⟩,⟨Z1819,(R Z6056 u88 88),Z1819,Z1819⟩,⟨Z2818,Z6839,Z2818,Z2818⟩,⟨Z3823,(R Z7730 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z1154,(R Z5398 u106 106),Z1154,Z1154⟩,⟨(R (R Z2056 u8 8) u56 56),Z6216,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3035,(R (R Z7117 u64 64) u88 88),Z3035,Z3035⟩,Z4262⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5082 u14 14) u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1457,(R Z5743 u56 56),Z1457,Z1457⟩,⟨(R u45 Z2396 45),(R Z6480 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3308,(R (R Z7387 u64 64) u116 116),Z3308,Z3308⟩⟩,⟨⟨Z554,(R (R Z5151 u14 14) u78 78),Z554,Z554⟩,⟨(R (R Z1628 u28 28) u64 64),Z5938,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2626 u83 83) u116 116),(R Z6666 u116 116),(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩,⟨Z3618,(R (R Z7604 u64 64) u83 83),Z3618,Z3618⟩⟩,⟨⟨Z990,(R Z5289 u103 103),Z990,Z990⟩,⟨(R u44 Z1835 44),Z6092,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2893,Z6950,Z2893,Z2893⟩,⟨Z3876,Z7844,Z3876,Z3876⟩⟩,⟨⟨Z1212,(R Z5423 u103 103),Z1212,Z1212⟩,⟨(R u44 Z2199 44),(R Z6272 u116 116),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3055 44),(R Z7202 u83 83),(R u44 Z3055 44),(R u44 Z3055 44)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4426,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1342,Z5523,Z1342,Z1342⟩,⟨(R u44 Z2254 44),Z6382,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7238 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z314,(R (R Z5103 u14 14) u78 78),Z314,Z314⟩,⟨(R u93 Z1494 93),(R (R Z5792 u56 56) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3353,(R Z7509 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z724,(R (R (R Z5172 u14 14) u78 78) u106 106),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2763,(R Z6719 u88 88),Z2763,Z2763⟩,⟨Z3690,(R (R Z7654 u88 88) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u29 Z1051 29),Z5334,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1940,(R Z6146 u116 116),Z1940,Z1940⟩,⟨Z2983,Z7039,Z2983,Z2983⟩,(R (R Z4154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4590 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1360,(R Z5565 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R Z6416 u83 83),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,(R Z7307 u83 83),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5121 u14 14) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1531 93),(R Z5823 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R Z6572 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,Z7536,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5188 u14 14) u56 56) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1787,(R Z6026 u64 64),Z1787,Z1787⟩,⟨Z2782,(R (R Z6812 u83 83) u116 116),Z2782,Z2782⟩,⟨Z3765,(R (R Z7689 u28 28) u104 104),Z3765,Z3765⟩⟩,⟨⟨Z1128,Z5376,Z1128,Z1128⟩,⟨Z1984,(R Z6191 u28 28),Z1984,Z1984⟩,⟨Z3015,Z7090,Z3015,Z3015⟩,(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5067 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1410 u83 83),(R Z5686 u103 103),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2337 45),(R (R Z6452 u28 28) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3296,(R Z7341 u88 88),Z3296,Z3296⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5139 u14 14) u78 78),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1581 93),(R Z5851 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R Z6614 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3566,(R (R (R Z7570 u83 83) u88 88) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z931,Z5234,Z931,Z931⟩,⟨(R u44 Z1823 44),Z6064,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2831,(R Z6850 u116 116),Z2831,Z2831⟩,⟨Z3845,(R Z7755 u116 116),Z3845,Z3845⟩⟩,⟨⟨Z1161,Z5403,Z1161,Z1161⟩,⟨(R u109 Z2122 109),(R Z6232 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3042,Z7143,Z3042,Z3042⟩,Z4276⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5086 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1465 u76 76),(R Z5754 u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2411 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3312,(R Z7491 u83 83),Z3312,Z3312⟩⟩,⟨⟨Z558,(R (R Z5155 u14 14) u78 78),Z558,Z558⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5954,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2652,Z6676,Z2652,Z2652⟩,⟨Z3633,(R (R Z7621 u83 83) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z996,(R Z5297 u106 106),Z996,Z996⟩,⟨Z1848,(R Z6100 u64 64),Z1848,Z1848⟩,⟨(R u113 Z2933 113),(R (R Z6959 u83 83) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3882⟩,⟨⟨(R u93 Z1281 93),(R Z5450 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,Z6286,Z2230,Z2230⟩,⟨Z3082,(R Z7207 u104 104),Z3082,Z3082⟩,Z4350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27034 ok27034)
