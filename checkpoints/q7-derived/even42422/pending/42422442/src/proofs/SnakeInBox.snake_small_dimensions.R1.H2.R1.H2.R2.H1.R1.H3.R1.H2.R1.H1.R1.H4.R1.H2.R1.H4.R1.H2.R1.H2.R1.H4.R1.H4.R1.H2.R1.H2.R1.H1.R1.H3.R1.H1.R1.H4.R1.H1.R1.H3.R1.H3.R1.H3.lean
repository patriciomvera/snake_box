import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s32208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 1107994371796418630) (lf 57349)) (node (lf 56628003266567) (lf 98959536488464) (lf 56628003266567) (lf 56628003266567)) (node (lf 1614019) (lf 1008922871206674472) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 1130504672680280102) (lf 16577847527) (lf 16577847527))) (node (node (lf 22541129293831) (lf 954846689523949592) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142112669538808283150) (lf 86871619387416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249747652) (lf 117659421818926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443662517) (lf 76974940848136) (lf 16443662517) (lf 16443662517))) (node (node (lf 1225023080250834952) (lf 123156241842216) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 6936804533563976614036) (lf 783712100156768284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 139652339056726) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 114358739402766) (lf 3219847) (lf 3219847))) (node (node (lf 1677893641) (lf 1144019866924638272) (lf 1677893641) (lf 1677893641)) (node (lf 1564843) (lf 7822203200455068467230) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3211577) (lf 107764488110136) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 900815587817930768) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 7822230229749414133804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 127555161251944) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803497552822404) (lf 900827138327379996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7010555477762724118670) (lf 7084324427007554584600) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906611409) (lf 7822320306140008218676) (lf 15906611409) (lf 15906611409)) (node (lf 13798700558169410289718) (lf 129751499767816) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 83418980732527781374738436) (lf 963877534184423468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 95667980976156) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549285556453179416) (lf 1130494775062216712) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3195149) (lf 135249863294996) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 8265006123018195828766) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 11007123492) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 129755660517446) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 107212987154448) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 12885426192) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 9371846803936382615596) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 1098979474550980664) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 810734798842003486) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148170899) (lf 7084369463003828371480) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 109963377180726) (lf 15101206729) (lf 15101206729)) (node (lf 2023609) (lf 882802293115224072) (lf 2023609) (lf 2023609))) (node (node (lf 117110136348821) (lf 12080930868) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772715033) (lf 105563585773596) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 1130537656016338952) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 8560181044298291658772) (lf 3522845) (lf 3522845))) (node (node (lf 10551960982613777399822) (lf 1144037463741677664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 810742494416699432) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 16846028880) (lf 7852630117) (lf 7852630117)) (node (lf 3211609) (lf 8560036937906308562980) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764803079) (lf 711652308504789016) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 702645107438092312) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 9371756733043346669614) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317388120144) (lf 1071965573368102982) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 9961448974183116652550) (lf 107213926793256) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 123155503644696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 117660629778496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089087) (lf 8560181037701221892104) (lf 2089087) (lf 2089087))) (node (node (lf 14429905049) (lf 954870335600754742) (lf 14429905049) (lf 14429905049)) (node (lf 12953526425) (lf 9371954881531346681884) (lf 12953526425) (lf 12953526425)) (node (lf 1810645) (lf 698139315632504846) (lf 1810645) (lf 1810645)) (node (lf 3457321) (lf 108862791794726) (lf 3457321) (lf 3457321))) (node (node (lf 88255274378863047984037892) (lf 783712100156669968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 900819985864507432) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 1130504672546062372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195235) (lf 1044931881714122790) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 286727) (lf 3342709) (lf 1062977067220303976) (lf 286727)) (node (lf 100617059360903) (lf 116553870016528) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 1144037459110920232) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1130531060959739942) (lf 16577781927) (lf 16577781927))) (node (node (lf 40134926016521) (lf 1008889885857701912) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594819598) (lf 774702701744554008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044949476249731208) (lf 9371900848231422787630) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 134705544077493) (lf 6789068426640514777096) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013707411) (lf 139651063988264) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1144000075715117084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 9371954912317672259668) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 828759097989333006) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 954873077803057187) (lf 10268876937) (lf 10268876937)) (node (lf 1466523) (lf 7379508364282998194206) (lf 1466523) (lf 1466523)) (node (lf 123709958095056) (lf 1130504671472320532) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391803) (lf 129754720993336) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 1144009971319816208) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664485213765386246) (lf 7084369473998944649260) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9224444023324234301610) (lf 138004682637422) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 954852741669879836) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715618958) (lf 9371720692151699734552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906414733) (lf 117659824472116) (lf 15906414733) (lf 15906414733)) (node (lf 16577880247) (lf 792723703497785352) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108257235091) (lf 11678277678) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577405111) (lf 9371729701549977747484) (lf 16577405111) (lf 16577405111)) (node (lf 761883) (lf 1130504670667014152) (lf 761883) (lf 761883)) (node (lf 3408145) (lf 9002749779680795328532) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663780156267462668) (lf 963886879429279828) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499741) (lf 8265042151815214858270) (lf 499741) (lf 499741)) (node (lf 1892515) (lf 1441819) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 129756331606096) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 286736) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 13422362640) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 139649520484396) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017663206) (lf 891820488761327684) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11610988683) (lf 900806791725080606) (lf 11610988683) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 7379562404179991855128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839151123) (lf 116560447045686) (lf 5839151123) (lf 5839151123)) (node (lf 16443580601) (lf 1071953477465128968) (lf 16443580601) (lf 16443580601))) (node (node (lf 7822230220957885309074) (lf 963869287243235380) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953443865) (lf 109961632350236) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 1130484879725854732) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 101166076067876) (lf 3473695) (lf 3473695))) (node (node (lf 1335331) (lf 774702701744422928) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 900815587817930792) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 15838961772) (lf 7852564517) (lf 7852564517)) (node (lf 3359067) (lf 7231952429390097743908) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 810737553325326360) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 7379400274593406222360) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028745) (lf 7822239238048180518958) (lf 7047028745) (lf 7047028745)) (node (lf 16443662515) (lf 1130538760359821392) (lf 16443662515) (lf 16443662515))) (node (node (lf 86871016292486) (lf 105564055535656) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973740181) (lf 9371909843336049639448) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 8265096213702441074752) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783983) (lf 90169349013516) (lf 17114783983) (lf 17114783983))) (node (node (lf 12282224775) (lf 1008913531129298998) (lf 12282224775) (lf 12282224775)) (node (lf 499739) (lf 1008893184392364062) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 1130493675953225742) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 130853024677926) (lf 3391789) (lf 3391789))) (node (node (lf 125906229502117) (lf 954848888546885648) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 12885426216) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274567) (lf 1130512369127571492) (lf 7047274567) (lf 7047274567)) (node (lf 3178857) (lf 8707691956389057855526) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277175) (lf 9002893914660080746552) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 810742494416699408) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 95669054717996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047028777) (lf 1130537658029604902) (lf 7047028777) (lf 7047028777))) (node (node (lf 79791760605869319544422404) (lf 878288799225069596) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318524477583) (lf 900803493189976088) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415749) (lf 7084369478396991160372) (lf 14027415749) (lf 14027415749)) (node (lf 69826975260727) (lf 90169080578056) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 7379472334386467536924) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510272585) (lf 698139315229851656) (lf 6510272585) (lf 6510272585)) (node (lf 3514795) (lf 11812372500) (lf 3514795) (lf 3514795))) (node (node (lf 101165338624136) (lf 1144024264971190339) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056347) (lf 9371756724247253647390) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 1044920335634071572) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 108864805060676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 954862082686615568) (lf 1400875) (lf 1400875)) (node (lf 118210990497927) (lf 105564659515436) (lf 118210990497927) (lf 118210990497927)) (node (lf 892973) (lf 1130511270958104632) (lf 892973) (lf 892973))) (node (node (lf 11476787339) (lf 1008895937198424092) (lf 11476787339) (lf 11476787339)) (node (lf 105564995961004) (lf 95667712540696) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062970472298791052) (lf 8265096207105371308084) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16577781975) (lf 8707601867903835865096) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657349) (lf 1008901984982138926) (lf 86321931657349) (lf 86321931657349)) (node (lf 16577388711) (lf 7896017197248293535772) (lf 16577388711) (lf 16577388711)) (node (lf 1810643) (lf 1130512367248523272) (lf 1810643) (lf 1810643)) (node (lf 3490067) (lf 9002758786880050085908) (lf 3490067) (lf 3490067))) (node (node (lf 990895282651873428) (lf 1008922877850550356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 123155906297886) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 16845832248) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 135255500439656) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 116561319460880) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059428) (lf 14227767312) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7047028807) (lf 8265105209906579554348) (lf 7047028807) (lf 7047028807)) (node (lf 139654017630382) (lf 1130533261996294212) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11611119757) (lf 954852741804097566) (lf 11611119757) (lf 11611119757)) (node (lf 29140480991253) (lf 8265006119719660945432) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 8265096208204882935862) (lf 16309215443) (lf 16309215443)) (node (lf 2056435) (lf 8560117987306438590472) (lf 2056435) (lf 2056435))) (node (node (lf 10671562899) (lf 1008913530995081268) (lf 10671562899) (lf 10671562899)) (node (lf 101717107974297) (lf 116558702215196) (lf 101717107974297) (lf 101717107974297)) (node (lf 794717) (lf 828747552983023628) (lf 794717) (lf 794717)) (node (lf 3195173) (lf 127554355527716) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 900803493189845008) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 819754091852234792) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 16846274670) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171591) (lf 878301993096364056) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 9371648634557661675544) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 7379562416274619760686) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206178758790) (lf 1335336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 6641539521041959993372) (lf 103916265447573) (lf 103916265447573)) (node (lf 990909030104334484) (lf 117661166649416) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9408965512754617893054) (lf 135249326424076) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 819742003801768070) (lf 900825483422752832) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 417835) (lf 7379472335485979164702) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 1044920335231418382) (lf 6376054815) (lf 6376054815)) (node (lf 3408175) (lf 13154779204) (lf 3408175) (lf 3408175))) (node (node (lf 1026915284114751620) (lf 783713199668314128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575601) (lf 963880277192015912) (lf 12953575601) (lf 12953575601)) (node (lf 7449927719) (lf 1130534359360454692) (lf 7449927719) (lf 7449927719)) (node (lf 3342697) (lf 891813893100847160) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 7674737355146901635140) (lf 1335429)) (node (lf 22542605918217) (lf 1144008871808172048) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 9371729710346070769708) (lf 13490495621) (lf 13490495621)) (node (lf 128108541542600) (lf 138001058758712) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 110511187370117) (lf 783715955829489692) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403519221903) (lf 1008889885857480728) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624713357) (lf 105565196386356) (lf 13624713357) (lf 13624713357)) (node (lf 65427854778423) (lf 107761266884616) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 46731190542357) (lf 954857684640227372) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544570728498) (lf 8264916049926136627228) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 6510256153) (lf 16845438984) (lf 6510256153) (lf 6510256153)) (node (lf 3260681) (lf 114359142055956) (lf 3260681) (lf 3260681))) (node (node (lf 1286299) (lf 14362001443) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 9371765731446508404766) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1130534358286712852) (lf 1892581) (lf 1892581)) (node (lf 3473729) (lf 134153572876356) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 116559171977283) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 954863182198259728) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 9371810775139363586092) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1957999) (lf 1130531062167699512) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 774708756708950046) (lf 15944059559947) (lf 15944059559947)) (node (lf 12886352044) (lf 7379508360984463310872) (lf 12886352044) (lf 12886352044)) (node (lf 6510223433) (lf 9371954894725486215220) (lf 6510223433) (lf 6510223433)) (node (lf 9372058511608756486326) (lf 7674593206973476683784) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108257235077) (lf 864790095440904244) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813353) (lf 100066027552796) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827027) (lf 1130533257969762312) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 7305739396888977145876) (lf 3391773) (lf 3391773))) (node (node (lf 1288063580369010702) (lf 1144031964036055126) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4362592311) (lf 9371900839435329765406) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 13288128539) (lf 7315726437) (lf 7315726437)) (node (lf 3457353) (lf 135256305746036) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 123158389325840) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1008922871206674448) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 98967723868206) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726417) (lf 1130538759554515012) (lf 7315726417) (lf 7315726417))) (node (node (lf 17043571204103) (lf 1008913529518686238) (lf 17043571204103) (lf 17043571204103)) (node (lf 64325255864357) (lf 8265042148516679974936) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852433477) (lf 109964048269376) (lf 7852433477) (lf 7852433477)) (node (lf 208914994790460) (lf 7305793433487435923464) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 12282224793) (lf 12215148598) (lf 12282224793) (lf 12282224793)) (node (lf 12416639129) (lf 8265096193911231774748) (lf 12416639129) (lf 12416639129)) (node (lf 761885) (lf 1044920335097200652) (lf 761885) (lf 761885)) (node (lf 3162407) (lf 135250937036836) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 1008889885857349648) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 954862082686615592) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 16846340214) (lf 15906676901) (lf 15906676901)) (node (lf 3490145) (lf 9076843009546522525732) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1630343) (lf 10939990040) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 6641539518842936737816) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 9371810776238875213870) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564533) (lf 1130537662861443182) (lf 7852564533) (lf 7852564533))) (node (node (lf 44531361882121) (lf 116561319460904) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 7822131141761518780444) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 117661971955796) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17047486656) (lf 11812323342) (lf 17047486656) (lf 17047486656))) (node (node (lf 963870386419859590) (lf 13087801408) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 1548459) (lf 8264916051025648255006) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 9932333076) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 15839133804) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 10603446288) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 14362001448) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1130538757407031332) (lf 16040927463) (lf 16040927463)) (node (lf 3457393) (lf 891820490170613828) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90117) (lf 3228021) (lf 1044949474571255888) (lf 90117)) (node (lf 88859811120685952419553314) (lf 105557411561488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 1144030862041055272) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1130511269750145062) (lf 16040911047) (lf 16040911047))) (node (node (lf 40133315338247) (lf 963853888912908312) (lf 40133315338247) (lf 40133315338247)) (node (lf 11142328850567594852390) (lf 7822131139562495524888) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 936859236700815496) (lf 123156980039726) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547861) (lf 78074452492296) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 123151745310760) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 819740897712603164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 139653010145376) (lf 14430134471) (lf 14430134471)) (node (lf 3227907) (lf 127552879132686) (lf 3227907) (lf 3227907))) (node (node (lf 3825410069) (lf 1144021520621748288) (lf 3825410069) (lf 3825410069)) (node (lf 1564827) (lf 7895990176750040891422) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 96766955577364) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277113) (lf 108863999754296) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 11677319184) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 7896017206044386557996) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 138004279984232) (lf 15906726059) (lf 15906726059))) (node (node (lf 109961364447366) (lf 10940022812) (lf 109961364447366) (lf 109961364447366)) (node (lf 8781505959783715651750) (lf 94568200896536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906513037) (lf 7896107282434980642868) (lf 15906513037) (lf 15906513037)) (node (lf 13798732086115580952630) (lf 130851011411976) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 83418980840614172431630340) (lf 1008900885470511148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 7822203199355556839452) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549291054145536024) (lf 96767426232328) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3244301) (lf 6789140490831622602772) (lf 3244301) (lf 3244301))) (node (node (lf 10478020865789331144716) (lf 17046986878) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499765) (lf 9371810767442782191646) (lf 499765) (lf 499765)) (node (lf 1925351) (lf 16845668388) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 130855172161606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 100066497314832) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 954868679756480528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 116559775957036) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735087) (lf 1130537659237564472) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887652990688889487364) (lf 819741997224189982) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308936883) (lf 7379517368183718068248) (lf 16308936883) (lf 16308936883)) (node (lf 15034097864) (lf 7896107283534492270646) (lf 15034097864) (lf 15034097864)) (node (lf 16577798329) (lf 891809492369981448) (lf 16577798329) (lf 16577798329))) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 7822284264148849655836) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 1107970729612066824) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 9003056024455457079316) (lf 3359007) (lf 3359007))) (node (node (lf 12819095695) (lf 702645106632753168) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 11543085096) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 15570108443) (lf 7315693637) (lf 7315693637)) (node (lf 3277145) (lf 8707610890496253411364) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617368583) (lf 774708756306296856) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577765) (lf 6346382606463792283672) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047094345) (lf 7084369475098456277038) (lf 7047094345) (lf 7047094345)) (node (lf 7986913395) (lf 1130534361642156102) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 95668450738216) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 139648178307096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 123158187999296) (lf 134704470319301) (lf 134704470319301)) (node (lf 1720444884563640382) (lf 8560226073697495678984) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12282224787) (lf 963870386754863158) (lf 12282224787) (lf 12282224787)) (node (lf 864792845495992472) (lf 783713199668396062) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832803997) (lf 10403037198) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 114360350015526) (lf 3162411) (lf 3162411))) (node (node (lf 88255274414891845003001860) (lf 810733698323546128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 12214255656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 882795697320525860) (lf 1892455) (lf 1892455)) (node (lf 3228003) (lf 1107982276497424422) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 548871) (lf 3162487) (lf 1071984266475061352) (lf 548871)) (node (lf 127005875364007) (lf 123151745089552) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565910847266882) (lf 6641611587432091074604) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15503777959) (lf 1130533259983028262) (lf 15503777959) (lf 15503777959))) (node (node (lf 40134926082057) (lf 1008913529116033048) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524510375) (lf 783709901133512728) (lf 97318524510375) (lf 97318524510375)) (node (lf 1486246156182241290) (lf 8265105211006091182126) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1103514964915290292) (lf 7305577260705321746440) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 783720896249823267) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 6420241642551826022428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272597) (lf 9371954913417183887446) (lf 6510272597) (lf 6510272597)) (node (lf 3350935) (lf 1071953477867782158) (lf 3350935) (lf 3350935))) (node (node (lf 12416393365) (lf 954873077803057219) (lf 12416393365) (lf 12416393365)) (node (lf 2056371) (lf 98966650126366) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 1130511268542185492) (lf 942181) (lf 942181)) (node (lf 3473723) (lf 130854232637496) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 10920724715757726105608) (lf 864790088797028368) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12027736542807803314182) (lf 100067101294636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941613) (lf 138005085290612) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 954870333855924252) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 6641611576436974796824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472298791108) (lf 123157382692916) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 17114783975) (lf 6789140484234552836104) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339626131) (lf 11677491246) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388647) (lf 7379508363183486566428) (lf 12282388647) (lf 12282388647)) (node (lf 778267) (lf 882790748243132424) (lf 778267) (lf 778267)) (node (lf 3457297) (lf 9076536755975767752724) (lf 3457297) (lf 3457297))) (node (node (lf 103914386137229) (lf 963886874261880899) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 9371846796239801221150) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 1441947) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 130855843250256) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 1335312) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 954873077803057168) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416071) (lf 7896161321232462676012) (lf 5436416071) (lf 5436416071)) (node (lf 1144045712696983726) (lf 1130512371275055172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049477) (lf 10940039198) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 105563317338136) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 117659958689846) (lf 14430150867) (lf 14430150867)) (node (lf 1908921) (lf 1107982274484158472) (lf 1908921) (lf 1908921))) (node (node (lf 7822230218758660702340) (lf 963869282075697204) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511025036863824265240) (lf 7822320292945868685340) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956932425629850) (lf 10403020812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 107763145932836) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 810731499300257808) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 11677319208) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 16846258284) (lf 6778560549) (lf 6778560549)) (node (lf 3391835) (lf 7305739405685070168100) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 810731500307120152) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 85772107743256) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754491495030974873608) (lf 7896026214343152943150) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577880275) (lf 1130533264412213352) (lf 16577880275) (lf 16577880275))) (node (node (lf 95667109314694) (lf 109962102112296) (lf 95667109314694) (lf 95667109314694)) (node (lf 99517816152213) (lf 9371954879332323426328) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206549) (lf 9371900858127027437632) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783967) (lf 11812306956) (lf 17114783967) (lf 17114783967))) (node (node (lf 14429708423) (lf 1144014371850010678) (lf 14429708423) (lf 14429708423)) (node (lf 516147) (lf 1144001175226744862) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 828747553117241358) (lf 8523620447) (lf 8523620447)) (node (lf 3440941) (lf 134151559610406) (lf 3440941) (lf 3440941))) (node (node (lf 125906229436549) (lf 1144000075715018768) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028280) (lf 1008911876090232872) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274535) (lf 1044925283906158628) (lf 7047274535) (lf 7047274535)) (node (lf 3211625) (lf 8560181054193896308774) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3309943) (lf 8560181064089500958776) (lf 1106053)) (node (lf 1035927981061849222) (lf 11543085072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940565910645915652) (lf 7822203208151649861676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282128667113555558440) (lf 1130538757541249062) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605869320014209030) (lf 107212853018652) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 131403519221927) (lf 10200875032) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513099) (lf 100067638165556) (lf 15906513099) (lf 15906513099)) (node (lf 69826975162455) (lf 91268592222216) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 29139004465171) (lf 864785690951942188) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 94568469331996) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272537) (lf 1130484879457419272) (lf 6510272537) (lf 6510272537)) (node (lf 3547567) (lf 101165002326036) (lf 3547567) (lf 3547567))) (node (node (lf 237595) (lf 14228414548) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 100066161770526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843843) (lf 1130531059751780372) (lf 843843) (lf 843843)) (node (lf 3375425) (lf 114362363281476) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 1008905279020367888) (lf 3154485291) (lf 3154485291)) (node (lf 127007083520135) (lf 7822284272944942678060) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726061) (lf 891813891691561016) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624270987) (lf 1008913529384468508) (lf 13624270987) (lf 13624270987)) (node (lf 11879694508) (lf 8264925054926368129048) (lf 11879694508) (lf 11879694508)) (node (lf 1062970471896088716) (lf 9371900851529957670964) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577781943) (lf 792724803009429512) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339658901) (lf 1008913530592428078) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 8264952078723155656732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 1130517864806744072) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 828759098391986196) (lf 3195157) (lf 3195157))) (node (node (lf 990895282651873420) (lf 1144030864524427348) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 139648580960286) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 13153894427) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 130857722298476) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 117658683621392) (lf 13221601413) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 14362001424) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 4899528713) (lf 9371909854331165917228) (lf 4899528713) (lf 4899528713)) (node (lf 7449976937) (lf 1071964473856475204) (lf 7449976937) (lf 7449976937))) (node (node (lf 774704907278172292) (lf 954849988058832926) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987412517) (lf 9371810764144247308312) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 9371900852629469298742) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 8707691939896383438856) (lf 2056427) (lf 2056427))) (node (node (lf 12282175635) (lf 1144013272338382900) (lf 12282175635) (lf 12282175635)) (node (lf 12416639157) (lf 117658213859356) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 882790748511567884) (lf 6510321693) (lf 6510321693)) (node (lf 3260709) (lf 129753378816036) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 10200743952) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 864790088797028392) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 16846323828) (lf 15638241445) (lf 15638241445)) (node (lf 3375457) (lf 8560172045895129923620) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208351879) (lf 864774695835664408) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 711652306692849688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 105564793733166) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007157) (lf 1130534364192292972) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 548904) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 6715326497336932417564) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 123158724870216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089185) (lf 8781388846397831544844) (lf 2089185) (lf 2089185))) (node (node (lf 963857191877623942) (lf 12885426211) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 11584834534455200006170) (lf 94568603549726) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8523603999) (lf 1071941932995690510) (lf 8523603999) (lf 8523603999)) (node (lf 3457327) (lf 13288996934) (lf 3457327) (lf 3457327))) (node (node (lf 1026919682161262724) (lf 810734797835190288) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953559217) (lf 1008916274136809512) (lf 12953559217) (lf 12953559217)) (node (lf 7986798663) (lf 1098968479434702884) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 1044936280431722552) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 8560226106682844512324) (lf 1597573)) (node (lf 57727112241189) (lf 810743593928343568) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 7084360466799689891884) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 138001864065092) (lf 1925227) (lf 1925227))) (node (node (lf 83572078723204) (lf 878300893853155356) (lf 83572078723204) (lf 83572078723204)) (node (lf 96218744414351) (lf 6420241640352802766872) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832771269) (lf 7822284277342989189172) (lf 14832771269) (lf 14832771269)) (node (lf 13798732086116386390102) (lf 108860778528776) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 46732801155093) (lf 954870334929666092) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512781245968695334) (lf 9371720694350722990108) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 5704851481) (lf 738675560167014408) (lf 5704851481) (lf 5704851481)) (node (lf 3293449) (lf 127553281785876) (lf 3293449) (lf 3293449))) (node (node (lf 1302683) (lf 14362001475) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 7379562407478526738462) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1130537656821645332) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 135253084520516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 83567380201488) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 1008906378532012048) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 109962706092076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735147) (lf 1130533261190987832) (lf 8523735147) (lf 8523735147))) (node (node (lf 15944059559941) (lf 878296495940796446) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466419) (lf 98966247473176) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 7379562420672666271798) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023669) (lf 8560036922513145774088) (lf 2023669) (lf 2023669))) (node (node (lf 117110136316053) (lf 864790088998453300) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 7822239228152575868956) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 1071941932593037320) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 7674674278363839266836) (lf 3440925) (lf 3440925))) (node (node (lf 1288081172555055118) (lf 1144031961552699459) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 4362592303) (lf 8265105202209998159902) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 13288824902) (lf 7852597349) (lf 7852597349)) (node (lf 3293515) (lf 792724804888477732) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 139648916504592) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 1144030862041055248) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 7822230230848925761582) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317522370664) (lf 1130517868967493702) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 25840603766799) (lf 1144003926154002462) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 9371846792941266337816) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704818709) (lf 7822320312737077985344) (lf 5704818709) (lf 5704818709)) (node (lf 208914994659388) (lf 7674728314962298044424) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 14429708441) (lf 12214362166) (lf 14429708441) (lf 14429708441)) (node (lf 106115288703129) (lf 9371900838335818137628) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 1130531059214909452) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 11812519974) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 1143997876691730448) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 963869282075574312) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 747687708499165220) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 828759099599945766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 10201096216) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 6715326495137909162008) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 109962840309806) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852433461) (lf 1108016360619688046) (lf 7852433461) (lf 7852433461))) (node (node (lf 1224988445433233416) (lf 117653516083240) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859460773) (lf 7895918118056491204636) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 101164599672846) (lf 3162371) (lf 3162371))) (node (node (lf 963870386419810438) (lf 954868685058244672) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 1548443) (lf 9371720695450234617886) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 10403086356) (lf 17114587351) (lf 17114587351)) (node (lf 3359031) (lf 15973351534) (lf 3359031) (lf 3359031))) (node (node (lf 30239321546759) (lf 954849988058529808) (lf 30239321546759) (lf 30239321546759)) (node (lf 581699) (lf 15033172008) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 96768164585510) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 1044942877501489220) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3277173) (lf 1062963873080770640) (lf 548869)) (node (lf 88859811084653856798556166) (lf 109955994943504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 1008923970718318632) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1130512369261789222) (lf 16040911015) (lf 16040911015))) (node (node (lf 22541666230281) (lf 1008889885857439768) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328842320922066958) (lf 8264852997332330070040) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044945627757707400) (lf 139649654702126) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547829) (lf 81372987424776) (lf 16443547829) (lf 16443547829))) (node (node (lf 10109185075051814354963) (lf 123158389325864) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 9002857885867424759956) (lf 10469310492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650899) (lf 8265105231896812109908) (lf 16577650899) (lf 16577650899)) (node (lf 3285391) (lf 130851414065166) (lf 3285391) (lf 3285391))) (node (node (lf 3825410057) (lf 13422362691) (lf 3825410057) (lf 3825410057)) (node (lf 2056383) (lf 8264925058224903012382) (lf 2056383) (lf 2056383)) (node (lf 15101321425) (lf 138000521658388) (lf 15101321425) (lf 15101321425)) (node (lf 3309881) (lf 114361557975096) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 954858784151683088) (lf 57728185999397) (lf 57728185999397)) (node (lf 56630687899719) (lf 8264952087519248678956) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943819) (lf 138004548419692) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 10469531676) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 7822194189957278826520) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906611397) (lf 9371846808334429126708) (lf 15906611397) (lf 15906611397)) (node (lf 17114783987) (lf 135249057988616) (lf 17114783987) (lf 17114783987))) (node (node (lf 86321931657363) (lf 1008913530458210348) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819308727) (lf 7895990175650529263644) (lf 12819308727) (lf 12819308727)) (node (lf 1549291054011318296) (lf 138000521560072) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3162383) (lf 7231862348601457147924) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020038606868) (lf 17046683715) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 109961766567966) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 11141341222) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 135253218738246) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 105557613084688) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1008911876090232848) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 117659287601196) (lf 4899528773) (lf 4899528773)) (node (lf 140203773485231) (lf 1107986673805738040) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049483) (lf 819744752982736926) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 100065759117336) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 8265042165009354391606) (lf 1728595) (lf 1728595)) (node (lf 2007273) (lf 936845488643768328) (lf 2007273) (lf 2007273))) (node (node (lf 6641530511650192507012) (lf 954862087988478004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 8265006121918684200988) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 1130538755527983112) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 91270471270436) (lf 3408159) (lf 3408159))) (node (node (lf 14966579343) (lf 711652306021711888) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 963864884028997672) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 15570526312) (lf 7315693605) (lf 7315693605)) (node (lf 3293529) (lf 828759099465728036) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4764852231) (lf 774702703288090648) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511117) (lf 6641530511643681980440) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416009) (lf 7379517380278345973806) (lf 5436416009) (lf 5436416009)) (node (lf 16577896691) (lf 1130537660177088582) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911367) (lf 98966985670696) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 8265096191712208519192) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 139650862661696) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 8707908112678497615880) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14429708435) (lf 963877534855512118) (lf 14429708435) (lf 14429708435)) (node (lf 516157) (lf 900806791724859422) (lf 516157) (lf 516157)) (node (lf 1810589) (lf 16845488142) (lf 1810589) (lf 1810589)) (node (lf 3244331) (lf 127554489745446) (lf 3244331) (lf 3244331))) (node (node (lf 88255274414894044026257412) (lf 819740897712504848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 1008906378532012072) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 1130511269615927332) (lf 7449944167) (lf 7449944167)) (node (lf 3260771) (lf 7674674288259443916838) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 548875) (lf 3211639) (lf 1071986465498316908) (lf 548875)) (node (lf 819750800901554310) (lf 139646432772112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953868501719538221060) (lf 6715398563727063498796) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266164902) (lf 1071947981182058534) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760533807327459983364) (lf 1144003925751349272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318524510351) (lf 810731499300388888) (lf 97318524510351) (lf 97318524510351)) (node (lf 1925323) (lf 9371909855430677545006) (lf 1925323) (lf 1925323)) (node (lf 2023543) (lf 8559955857719852957704) (lf 2023543) (lf 2023543))) (node (node (lf 1466515) (lf 783720904101576748) (lf 1466515) (lf 1466515)) (node (lf 1499191) (lf 6641602571436743295004) (lf 1499191) (lf 1499191)) (node (lf 5839167561) (lf 1130480481410842632) (lf 5839167561) (lf 5839167561)) (node (lf 3416479) (lf 90169885884436) (lf 3416479) (lf 3416479))) (node (node (lf 12416393353) (lf 963880277192015939) (lf 12416393353) (lf 12416393353)) (node (lf 1400987) (lf 7896017198347805163550) (lf 1400987) (lf 1400987)) (node (lf 827459) (lf 891797948303196180) (lf 827459) (lf 827459)) (node (lf 3506491) (lf 134152767569976) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 10920940896786378440712) (lf 900818886352863248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 98531217821732469624815622) (lf 7822239236948668891180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893035) (lf 138005219508342) (lf 893035) (lf 893035))) (node (node (lf 11476770955) (lf 963856087935901724) (lf 11476770955) (lf 11476770955)) (node (lf 106114751783085) (lf 6715398552731947221016) (lf 106114751783085) (lf 106114751783085)) (node (lf 990906280788394124) (lf 139650057355316) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 17114783959) (lf 7305649318299359805448) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670547) (lf 13087653934) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577388723) (lf 98966515908636) (lf 16577388723) (lf 16577388723)) (node (lf 12765570287955020955674) (lf 1130511267736879112) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3490065) (lf 792724803814735892) (lf 3490065) (lf 3490065))) (node (node (lf 846763051944411276) (lf 963886881576763476) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 116558836432926) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 2056368) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 134154378182736) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 548880) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 963880277192015888) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 8265096202707324796972) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407344877742) (lf 1044942876092203076) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537246853) (lf 10603749406) (lf 10537246853) (lf 10537246853)) (node (lf 31339638579237) (lf 7822284261949826400280) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 123157516910646) (lf 16309199059) (lf 16309199059)) (node (lf 135256306679992) (lf 7305739390291907379208) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7822230220957683957892) (lf 963877534721294388) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11511056563710483300376) (lf 8265042150715703230492) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810525) (lf 738675560435449868) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 108862657576996) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 819738698689216528) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 963865983540641832) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 15972810779) (lf 15906709733) (lf 15906709733)) (node (lf 3490139) (lf 8560118002699601379364) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 819744752580083736) (lf 11208302727) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 7822122132363240767512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 8264961095818015064110) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577880243) (lf 1130534363923857512) (lf 16577880243) (lf 16577880243))) (node (node (lf 95668115988618) (lf 109955995164712) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322573477) (lf 6346391615862070296604) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 8265105220901695832128) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783935) (lf 101164465455116) (lf 17114783935) (lf 17114783935))) (node (node (lf 14429905055) (lf 1144014369366499382) (lf 14429905055) (lf 14429905055)) (node (lf 516139) (lf 6420241643651337650206) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 882790748645785614) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 135251071254566) (lf 3457325) (lf 3457325))) (node (node (lf 810742502000967812) (lf 86864103194640) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223011896) (lf 13422362664) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986864231) (lf 1130533259848810532) (lf 7986864231) (lf 7986864231)) (node (lf 3260777) (lf 8707908129171172032550) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1138821) (lf 3342711) (lf 9002902921859335503928) (lf 1138821)) (node (lf 8486322024707295297670) (lf 954857684640038928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295834821) (lf 7895990184446622285868) (lf 14295834821) (lf 14295834821)) (node (lf 15638257865) (lf 101166881374235) (lf 15638257865) (lf 15638257865))) (node (node (lf 79791760605869320014209028) (lf 774708756574732316) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 105015240155279) (lf 954846689523728408) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027415693) (lf 7822239241346715402292) (lf 14027415693) (lf 14027415693)) (node (lf 69826975162423) (lf 11812274184) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 46731190509587) (lf 11543273516) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633258023) (lf 7822194192156302082076) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839069209) (lf 9127026696) (lf 5839069209) (lf 5839069209)) (node (lf 3178761) (lf 107762072190996) (lf 3178761) (lf 3178761))) (node (node (lf 253979) (lf 14227767363) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 7896026205547059920926) (lf 1548349) (lf 1548349)) (node (lf 942147) (lf 1130533258775068692) (lf 942147) (lf 942147)) (node (lf 3408193) (lf 127556503011396) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 7181033515) (lf 1144013269854748688) (lf 7181033515) (lf 7181033515)) (node (lf 127008023044231) (lf 7896071249239915102252) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676909) (lf 1130512370469748792) (lf 15906676909) (lf 15906676909))) (node (node (lf 7453250302387237781643) (lf 1144021518205829148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105564995961004) (lf 9371729699350954491928) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062970472298741900) (lf 8265105214304626065460) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16577650871) (lf 6789149491433807593480) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525703317) (lf 1144021519413788718) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 9371756723147742019612) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1044920334828765192) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 1044931880506163220) (lf 3408153) (lf 3408153))) (node (node (lf 8117414155484147122316) (lf 1144030862041055299) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 7896161313535881281566) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 13154607172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 135255768875116) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 117653516083216) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856059404) (lf 15033171984) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259986953) (lf 9371954890327439704108) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976913) (lf 1130534361507938372) (lf 7449976913) (lf 7449976913))) (node (node (lf 1171471) (lf 954870333990141982) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 109961363914776) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 9371909859828724056118) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852630109) (lf 9002839845076273135624) (lf 7852630109) (lf 7852630109))) (node (node (lf 14429659283) (lf 1144013269854871604) (lf 14429659283) (lf 14429659283)) (node (lf 106115288719513) (lf 123155772080156) (lf 106115288719513) (lf 106115288719513)) (node (lf 761941) (lf 891797947766325260) (lf 761941) (lf 761941)) (node (lf 3309861) (lf 130852890460196) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 954846689523597328) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 900818886352863272) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 16509747227) (lf 16443613413) (lf 16443613413)) (node (lf 3408225) (lf 9076680879959936892964) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 900803493190197272) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 6346391613663047041048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 7822284274044454305838) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852679253) (lf 1130537662727225452) (lf 7852679253) (lf 7852679253))) (node (node (lf 44531361898509) (lf 1597480) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 7379409283991684235292) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098995421161226388) (lf 139651399532616) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089153) (lf 90169483231246) (lf 2089153) (lf 2089153))) (node (node (lf 963870386419859602) (lf 12886237248) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 1564861) (lf 7822194193255813709854) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431)) (node (lf 3506479) (lf 13960085584) (lf 3506479) (lf 3506479))) (node (node (lf 8412526040113556504708) (lf 819741997224149008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 1144024264971190312) (lf 12953526449) (lf 12953526449)) (node (lf 7986798631) (lf 1130537657895387172) (lf 7986798631) (lf 7986798631)) (node (lf 3375473) (lf 1071957878195994680) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 8560226107782356140102) (lf 1138823)) (node (lf 31338833174537) (lf 819750793317302288) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369674949) (lf 7379508371979579588652) (lf 15369674949) (lf 15369674949)) (node (lf 7449976939) (lf 138001998282822) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803497552822404) (lf 878301993364799516) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384971407) (lf 6641602569237720039448) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906513093) (lf 8265006135112823734324) (lf 15906513093) (lf 15906513093)) (node (lf 13798732086116386390070) (lf 114358336749576) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 29139004465157) (lf 963864889196724268) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512784544570728486) (lf 6715398554930970476572) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 6510157849) (lf 1130493675550572552) (lf 6510157849) (lf 6510157849)) (node (lf 3326217) (lf 130851816718356) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 14362894422) (lf 1269907) (lf 1269907)) (node (lf 532541) (lf 105563719991326) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 1130538756333289492) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 114362497499206) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 107212852920336) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 1144014369366392848) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 7822320301741961707564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960495) (lf 1071957876786708536) (lf 7449960495) (lf 7449960495))) (node (node (lf 24740152582149) (lf 783715955963707422) (lf 24740152582149) (lf 24740152582149)) (node (lf 3691421747) (lf 7822230218754297856024) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 105565330604086) (lf 5436416017) (lf 5436416017)) (node (lf 16577896681) (lf 8707610875103090622472) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339626117) (lf 900818892459933748) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558569) (lf 7896026204447548293148) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 1130534357481406472) (lf 2056415) (lf 2056415)) (node (lf 3473693) (lf 8560117993903508357140) (lf 3473693) (lf 3473693))) (node (node (lf 1288081174635470874) (lf 1144031966183538774) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 4362592287) (lf 9371909846634584522782) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 16845946950) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 6789149506826970382372) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1006706695) (lf 139651063988240) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 1144037459110920208) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 7896017207143898185774) (lf 7047028805) (lf 7047028805)) (node (lf 202317522370640) (lf 1130531063107223622) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 25840603750407) (lf 1144001175226966046) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987297813) (lf 116558433779736) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433429) (lf 7896107289032050409536) (lf 7852433429) (lf 7852433429)) (node (lf 208914457788476) (lf 8560172030501967134728) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12282175623) (lf 954863187500105782) (lf 12282175623) (lf 12282175623)) (node (lf 12953526453) (lf 8265105201110486532124) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 1130537656284774412) (lf 1843421) (lf 1843421)) (node (lf 3309863) (lf 101166210285606) (lf 3309863) (lf 3309863))) (node (node (lf 29140078370853) (lf 711654505045000208) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 1008905279020367912) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 138000521789476) (lf 16443547813) (lf 16443547813)) (node (lf 3539297) (lf 882802295128490022) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 7084261376612771282968) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595131529) (lf 8265042160611307880494) (lf 128106595131529) (lf 128106595131529)) (node (lf 13724904574675183108148) (lf 1130538762373087342) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1225023080250851340) (lf 117660831105064) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460757) (lf 8264852999531353325596) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839151175) (lf 139652204838996) (lf 5839151175) (lf 5839151175)) (node (lf 3187075) (lf 107761669537806) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 954868679756505152) (lf 1253401) (lf 1253401)) (node (lf 2056381) (lf 6715398556030482104350) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 16845537300) (lf 14967038111) (lf 14967038111)) (node (lf 3424567) (lf 16376004724) (lf 3424567) (lf 3424567))) (node (node (lf 30239724199943) (lf 1008893184392282128) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 17046683688) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 138000521805862) (lf 15638257863) (lf 15638257863)) (node (lf 3539313) (lf 936857585956028486) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155655) (lf 3309941) (lf 1071971072335528016) (lf 155655)) (node (lf 88859811120682653817520134) (lf 327696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 1144031961552699432) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1044926383417786406) (lf 16577781959) (lf 16577781959))) (node (node (lf 40133852274697) (lf 1008895936929988632) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 9371657641756916432920) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044949476249747592) (lf 8265096203806836424750) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443416757) (lf 792714907404632072) (lf 16443416757) (lf 16443416757))) (node (node (lf 1220755) (lf 139648916504616) (lf 1220755) (lf 1220755)) (node (lf 9002839869819446395028) (lf 1008892084880736284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650887) (lf 9371909876321398472788) (lf 16577650887) (lf 16577650887)) (node (lf 3293443) (lf 135249460641806) (lf 3293443) (lf 3293443))) (node (node (lf 1261038683667202056) (lf 13423370312) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1466539) (lf 9371729702649489375262) (lf 1466539) (lf 1466539)) (node (lf 15101305041) (lf 828747553519894548) (lf 15101305041) (lf 15101305041)) (node (lf 3359035) (lf 127555697705016) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 1008901980485435408) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504451858498) (lf 9371756731943835041836) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040943787) (lf 130853695766555) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 13087506460) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 8264916047727113371672) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832672909) (lf 116560312827956) (lf 14832672909) (lf 14832672909)) (node (lf 16577880279) (lf 6125057697579801018376) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190675) (lf 1144008874291871788) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639143) (lf 8264925057125391384604) (lf 12416639143) (lf 12416639143)) (node (lf 778333) (lf 828747552714588168) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 8560027921910960783380) (lf 3244303) (lf 3244303))) (node (node (lf 10478164998020038606860) (lf 17047249022) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499757) (lf 7896107270340352737310) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 16845684774) (lf 1892547) (lf 1892547)) (node (lf 3260741) (lf 127557308317776) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9463472261) (lf 109955995164688) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1144019866924613648) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 123156845821996) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452463) (lf 1130538758749208632) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537246859) (lf 864777994370547742) (lf 10537246859) (lf 10537246859)) (node (lf 16308953267) (lf 8264961083723387158552) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 9371846809433940754486) (lf 5839167571) (lf 5839167571)) (node (lf 2007225) (lf 1044931879700856840) (lf 2007225) (lf 2007225))) (node (node (lf 7822122132367603810436) (lf 954862082686738484) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638497305) (lf 9371810766343270563868) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 698139315498287116) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 11812503588) (lf 3440927) (lf 3440927))) (node (node (lf 999903581552459918) (lf 83565568262160) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 1008900880973791272) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 16846225512) (lf 7852564549) (lf 7852564549)) (node (lf 3342681) (lf 1044931881579905060) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4765048839) (lf 878296495538143256) (lf 4765048839) (lf 4765048839)) (node (lf 130304812916909) (lf 7084252369413516525592) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874249) (lf 100067235512366) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662547) (lf 1130538759688732742) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206178758790) (lf 98960543219752) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 9371900836136794882072) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 7896161332227578953792) (lf 134705007206597) (lf 134705007206597)) (node (lf 1720444884026638398) (lf 78074720927756) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14429905043) (lf 1008906383028650038) (lf 14429905043) (lf 14429905043)) (node (lf 499755) (lf 10603528222) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 738675560569667598) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 129753513033766) (lf 3375405) (lf 3375405))) (node (node (lf 99517413499013) (lf 10469212176) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 900825483422728232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 891802896575283236) (lf 7986815079) (lf 7986815079)) (node (lf 3309923) (lf 8560118003799113007142) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 7305793459875714990136) (lf 548883)) (node (lf 1035927981531652258) (lf 783720896249823248) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953940559313576148996) (lf 7379481350381815316524) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 1130534359494672422) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605864921497911300) (lf 1143997876692082712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015240155303) (lf 864774695634141208) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663115) (lf 9371954891426951331886) (lf 1663115) (lf 1663115)) (node (lf 69826975260759) (lf 9002677715489687502856) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1728659) (lf 878300894926897196) (lf 1728659) (lf 1728659)) (node (lf 31339772796967) (lf 7084324429206577840156) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167513) (lf 698136016694919176) (lf 5839167513) (lf 5839167513)) (node (lf 3482023) (lf 91269397528596) (lf 3482023) (lf 3482023))) (node (node (lf 101715094446217) (lf 1008916280780783688) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056363) (lf 8264952079822667284510) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 1130512368053829652) (lf 827427) (lf 827427)) (node (lf 3522875) (lf 135252279214136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786378424328) (lf 12080021520) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 127008023060679) (lf 8264961094718503436332) (lf 127008023060679) (lf 127008023060679)) (node (lf 893029) (lf 882806692436803640) (lf 893029) (lf 893029))) (node (node (lf 13624254603) (lf 963877533110681628) (lf 13624254603) (lf 13624254603)) (node (lf 105564995961004) (lf 7084333434206809341976) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062963874826322060) (lf 7896161325630509187124) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 17114783927) (lf 8560027915313891016712) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283283) (lf 954870335063883822) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292327) (lf 7822230220953321111580) (lf 12819292327) (lf 12819292327)) (node (lf 1827037) (lf 891797947497889800) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 7305658332095684329492) (lf 3522833) (lf 3522833))) (node (node (lf 990878240020267148) (lf 1008922875703066708) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 117658348077086) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 12349300792) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 135253889826896) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 1597456) (lf 10000375941) (lf 10000375941)) (node (lf 11068316684945203691532) (lf 1144024264971190288) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453641) (lf 9371900847131911159852) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017663150) (lf 1130531062973005892) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11610988677) (lf 13087522846) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864371) (lf 7896071238244798824472) (lf 64325255864371) (lf 64325255864371)) (node (lf 14295916691) (lf 139650191573046) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 7674674271766769500168) (lf 2089211) (lf 2089211))) (node (node (lf 7822230220957885309060) (lf 1008905283517022260) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719541) (lf 9371846795140289593372) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 138000521592844) (lf 6510321749) (lf 6510321749)) (node (lf 3178789) (lf 114360215797796) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 864774695634010128) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 1008901980485435432) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 15973179502) (lf 16443580645) (lf 16443580645)) (node (lf 3539291) (lf 8707691955289546227748) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355786375) (lf 819738699561877528) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 8264843990133075312664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 9371765740242601426990) (lf 128106595147973) (lf 128106595147973)) (node (lf 16309182643) (lf 1130537662458789992) (lf 16309182643) (lf 16309182643))) (node (node (lf 95668115988614) (lf 109964249595944) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447589) (lf 6420178592157042720796) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364932) (lf 116561655005256) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114718399) (lf 114358605185036) (lf 17114718399) (lf 17114718399))) (node (node (lf 14429905031) (lf 1144021519950659638) (lf 14429905031) (lf 14429905031)) (node (lf 516123) (lf 6641602572536254922782) (lf 516123) (lf 516123)) (node (lf 8523604055) (lf 891797947900542990) (lf 8523604055) (lf 8523604055)) (node (lf 3359023) (lf 12349472824) (lf 3359023) (lf 3359023))) (node (node (lf 1026919682631049378) (lf 774706000279355408) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 954873077803057192) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927751) (lf 1071946881670430756) (lf 7449927751) (lf 7449927751)) (node (lf 3309929) (lf 882806693846089784) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 8707908139066776682552) (lf 1204357)) (node (lf 31338833174565) (lf 1008900880973791248) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369576645) (lf 8264925065921484406828) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 101166882185272) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187370119) (lf 878296495806578716) (lf 110511187370119) (lf 110511187370119)) (node (lf 131404458762415) (lf 963853888912687128) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906463941) (lf 8264961099116549947444) (lf 15906463941) (lf 15906463941)) (node (lf 69826975031351) (lf 101164197019656) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004497941) (lf 954857689941966892) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579666835947558) (lf 7895981168451274506268) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 6510256201) (lf 10402988040) (lf 6510256201) (lf 6510256201)) (node (lf 3211529) (lf 108861583835156) (lf 3211529) (lf 3211529))) (node (node (lf 221203) (lf 14228676692) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 1071941933398343700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 130855037943876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 12214255632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575462789314) (lf 8265006130714777223212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307833233580) (lf 1044936279022436408) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1155085) (lf 89620801191966) (lf 1155085) (lf 1155085)) (node (lf 12886352046) (lf 7084360455804573614104) (lf 12886352046) (lf 12886352046)) (node (lf 1712209) (lf 9371909858729212428340) (lf 1712209) (lf 1712209)) (node (lf 140204310192311) (lf 7305658325498614562824) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516071190661) (lf 819754099167117364) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 7084369465202851627036) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 1130531058946473992) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 7231952420594004721684) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 864795044384964764) (lf 8265096195010743402526) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876069) (lf 16845930564) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 135255903092846) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 117660831105040) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856010252) (lf 17046683664) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436416069) (lf 6715425586424339398702) (lf 5436416069) (lf 5436416069)) (node (lf 7449944145) (lf 1130537660042870852) (lf 7449944145) (lf 7449944145))) (node (node (lf 17043571204107) (lf 963857187447791646) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638464533) (lf 7822320290746845429784) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 9371954895824997842998) (lf 1744981) (lf 1744981)) (node (lf 208914994790492) (lf 9076626821371245559816) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10671562887) (lf 900819985864613942) (lf 10671562887) (lf 10671562887)) (node (lf 12953526455) (lf 139648446742556) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 1130512367516958732) (lf 6241820701) (lf 6241820701)) (node (lf 3326245) (lf 134151425392676) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 963853888912556048) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 12080021544) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 16510050422) (lf 15906676933) (lf 15906676933)) (node (lf 3473761) (lf 8560181053094384680996) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1368199) (lf 10200834072) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 6420178589958019465240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 8265006131814288850990) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679221) (lf 1099009161364930670) (lf 7852679221) (lf 7852679221))) (node (node (lf 44531361898505) (lf 116559171977256) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 86871887822876) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 7896161336625625464904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1843393) (lf 91268994875406) (lf 1843393) (lf 1843393))) (node (node (lf 963870386017157254) (lf 12885450816) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 1548467) (lf 7895981169550786134046) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 1107970730014720014) (lf 17114603743) (lf 17114603743)) (node (lf 3391797) (lf 15570698344) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 900806791724777488) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 14227767336) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 1107975678689460260) (lf 6912794663) (lf 6912794663)) (node (lf 3408241) (lf 1107986675215024184) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 9076843028238220197958) (lf 1204359)) (node (lf 57728185999399) (lf 864786790262095888) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295801989) (lf 98967589650476) (lf 14295801989) (lf 14295801989)) (node (lf 7315742763) (lf 138002669371472) (lf 7315742763) (lf 7315742763))) (node (node (lf 109960357789828) (lf 864780749122306076) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403384938639) (lf 6715389545532692463640) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027366541) (lf 109963242962996) (lf 14027366541) (lf 14027366541)) (node (lf 13798732086116386258998) (lf 127552476479496) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 46732801187861) (lf 963864884029186092) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 7379481341585722294300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549291054145634328) (lf 747682759421771784) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3178765) (lf 134150351650836) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 15033172035) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 7822284265248361283614) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 11006148635) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 86865915133968) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 900825483422728208) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 8265042159511796252716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735143) (lf 1130534360702631992) (lf 8523735143) (lf 8523735143))) (node (node (lf 24740957921293) (lf 810737553727979550) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282405043) (lf 8264952076524132401176) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 8265006136212335362102) (lf 6510223377) (lf 6510223377)) (node (lf 2023657) (lf 828759097586679816) (lf 2023657) (lf 2023657))) (node (node (lf 117108525670533) (lf 900818886352986164) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 8264961085922410414108) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 1098963530357309448) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 9002839851673342902292) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777399822) (lf 1144037461594194016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 9371954882630858309662) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 13959913552) (lf 7047258149) (lf 7047258149)) (node (lf 3178841) (lf 7305658340891777351716) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2617319431) (lf 734172511369134104) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 5829873772398985314328) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899512329) (lf 8264952088618760306734) (lf 4899512329) (lf 4899512329)) (node (lf 202317522337872) (lf 1130533262130511942) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 9961376916589078724614) (lf 94568939094056) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93089501971846011145191444) (lf 117657945423896) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 116561118134336) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711431637323710524) (lf 7674737322161552801800) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14429659271) (lf 954863182198366262) (lf 14429659271) (lf 14429659271)) (node (lf 12416622745) (lf 9371909845535072895004) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 1107970729880502284) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 107763280150566) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414894044227608610) (lf 85764591550480) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325151) (lf 864791188308672552) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 828752501791981604) (lf 15369543845) (lf 15369543845)) (node (lf 3162467) (lf 891809494383247398) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13745036271623) (lf 954852741401444376) (lf 13745036271623) (lf 13745036271623)) (node (lf 61026049777679) (lf 7379409281792660979736) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 116559910174766) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443662549) (lf 1130538762775740532) (lf 16443662549) (lf 16443662549))) (node (node (lf 1225023080250851336) (lf 123151745089571) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 9371657643955939688476) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667591) (lf 123159664394326) (lf 7986667591) (lf 7986667591)) (node (lf 3195139) (lf 108861181181966) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 963875879145463872) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 95668115193886) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 1130493676355878932) (lf 17114587295) (lf 17114587295)) (node (lf 3178809) (lf 16510222454) (lf 3178809) (lf 3178809))) (node (node (lf 56628540203047) (lf 1144001175226662928) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 963886874261880872) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 828753601303609382) (lf 15638257831) (lf 15638257831)) (node (lf 3178869) (lf 1044943977013116998) (lf 3178869) (lf 3178869)))))))
set_option maxRecDepth 524288 in
private def p32208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14dc2a484aca24f0c4c5f0512583960782891c06b0139199e3688666a2430fe42de8459081d199e333854aa2330b5c2df804103c51dfe2de845d0c251d661a5875910321dfa887c107028d442e2b084150959440e0ca83c3037943e61dd87c2a1db0e742a8856921d7160c1f487d90fb61e6a861c239055a0a9a0a7c19309ba06920a4c149002e053a854c1d30096177417a81f2814701ac051508d804a007c2be80e88e031c5c37fc0110e021bfa077c07901dd3c0e2c186e71dff40ec3e9443f855a4232106c00b000243e2077c4030a0e181c21f408387ba1bc2040c5d30c3101fe02f806100ba01fc04080831dfe3dcc7b0805b05220754077820c9dfb16fc0f040ef81de05645494ac383aa084221cc1d52245020e20180f900be017402d843901063dd47808f632186182c89090c8810710e4040808300be017402d8ac321863bf47b4860321da43cc2368f5e9dfb016c305911f219244941988f031e0e179c879846d21523bf2861d0c31dee0a647b450c385260a447824ac39df23d6c7bd829f224910e607c805f00ba016c21c8f751e023d8c14884e783aa182c1084439810201fc041805f00ba016c273843921862b0c88f91251e05430e8818f649587075430582911e0611cc88791188873100c885808100fe020c02f805d00b643ac8618ef721da03bc7af846d087205b40ad8ac2a187016c30590c3224b43243058403224303bc0b6843ea1d7139c040808300be017489090eaa2470c9c10951218522182c02d90c3a18643ca887d10f0425430e23690c31df9139e040808300be016c7ad860b220643cc7bb846d21863dc2271c4e309ce152a88fc1d50bfe084287dc00b000243ea88ec5610961446e34386cca233100c23985fd0879445e15f8332a22b015c0a547c3873a0fa23c0d1070f011c1638287c30a41444e12282b4a223041c0bb510f82c22a42378c6cf0de11e0e3f98782a217442c186805f00c2017402d8eff1ee63d84148910d83aa0832885c0f90102020c02f805d00b6100c8858f631b4a3bdc6d3910d01de03ac0e280b321da3d7c23684390a06126c2a5510da216017c02d80f91ec6017477b91031eca3d6c040808305323da4875d0ed21d612743298f66a1db016c8818f650806443421f860721d9443602d91031eca141c876d0ed1ed9442e186805b03aa42f26bac4cb0a95002616b8009000217942df910c900f11bc8804123a216184a003c0070002048a399c81b0e651c2638488069ae735d46b9854aa21b184c0f1910ba20e1faa855c7d10f51048e09190ab0a4144263e0910790361d42882c4fb0a41440e23991018bfa43ca87fc4db15ad1d5e08483928e171c2c3ab40b5833e02d287ec28f05160e4a87dc5bd0c26429420850f98a4242b420850f78fe61f0a85bc0b301d11d0e85b8742a1eb100c21c50f3880610ea873c6030c160a8a3a6c40321cd1c4e3a685830e261f7286cd0d90e8543c631c82a6a1df1f4c2c150ed8bce42a2875cefd1ee20a447af50e98d9e085430286090de1439e305843aa1cb182410950e383aa0852870c10d02e1437e0838170a1bb13042c4502d8abe40b286dc3b50361436641687d2a1af04fc096802ea1ab04a409c802e8363158c0d850d38ac213c2868c607219f100c21f50cda172160a865c4030c1610fa85ac199216943260ea860b0429431e2ae84c10959431626584f68e47203c39150c38bca42a2860c55d095942ae8558732a17f206c3d150bd8c16084a85dc7390fa91da64108768a17341143ea50b7905a207285ac565075e06ca859c7a90fa21d52858c3ad210d42be29090ad8f4642ae40d87c0a05f1594817473b8ef2205c39d50a9801600042de840f214f184c852c7a310361faa851c19b033e03a2850c0851d51427e84a909d8c4218da415c82b0cb9426e3bc88171045426611c82a2a12f16942d58648a12b16642cd8648a1271cfc413481f816e18ac843470d903e18c438687f70cc120ae415882d0fe942460428e948ff3050c20f84f88e1f1c3c3fc5075874a41d2847d03b103942361d683f6a11703340d9508983ae07641c95087847209ca842c48f0a95420e034809f002a03a2840c07101d141861dc90608ec71e5439cc8210e711cb683583e48e231c4439646fd8dfa1d8c11b507f81ca071a3bbc8210eed41f620284070a9541ee06781e704e9411e8238660a0f3044433984f2a0ef18c412a50758ab241ce31886dca0e30afc837c23907620e4a836c1930ab20692835d0450f2941a61d9813307d9419e1d89065856e09ca831c1b3035e0ecc0a55061857a0c6282fc5590db5417609d8190a0b7176c21050598e9e194640c87588c9f193c2d18650a0af3c14076c0ed003a03ba82ac83720a70f943cec7130f391f7e37e87df0b2d414637388330ee71fec3b9476f905a1dba827c107005d41360cd81c6a097132c27950498cba1b74823c7f7208b208440f504380d203a20dfc195077a0fa40df90418f2640fe4168742a07b20d43a5c7db0e9540ee416882aa07302dc139503787560fda81ac3b104dd40ce1f49031905620b43c9502f83320344816c3b503651cfe388873ea057064c05f81a701fa40a639c88210e5106c60cc813503610fb60cc81b087d70fb41b283eaa04f064c2a9839b034940960ca856d077a06f2811c48d0955408619f83b907d5) (ReplayFast.packedGroup 6 0x1cba3c4c7db0f1104163ed81048f231f6c3ec471d8f221c72245c7d109151c1e3e887068f8b1f443e247b98ff61ee23b0c7fb0ec11cae3fd872a8ef3205c3bc476590421d92381c8210e051e2e416878a8ef720b43bd47c98fe6204211bc80f046d1c8640d87208df7206437d45978fce165a3ddc7e50b2d1e363f185968a5b1f3c296478b8f9214b23c4c7cd0a591d963e5852c89171eec24543738f1a0dca398c78b06e51c0e3c48372846f1d9411b41058e620412008c70300211bee37d80108e0f1c1c00851ed833247b291bc603086d476e03291daa46b157c8b351c980ce47228ebc45323ad0dde2018376a2ff074c8bf51658da245920f0c5c503c1455e0339156a233089488c443f879e10fa21cc077087148ce2ff8080a05b066481646718da219c2121c1d70485083e0ea820e835b06640d641af833206ba0dac199036907d60e981f483e7074c0f941ef83a607ba0f8c1d303e118a63698628887b100c21e42c983b20b2226ac40709a907b60e981eca0bf0ea482f421380ee084a8ffc60723fd471e03b91c6a3c301cc8f050c980f64322918c4d70a4948be1c383810665109e2f483fb22f2109a916c4cb0a1148ae0a8802ea14b117485251b9831a028a103c5eb039a451c1034277820e46e2138c27106f209da914c06f219d46ae22e91aaa44f010c8d5522580de488e30190f2a0e30f5483852218596052a3afc7910ebd487e24784b0a43b0c841c9521b8af6020a90cc3e106994296021877f214a46aa90bc06d0141485610f8095228f451c30950e581360054075421383aa0cc4872421183aa084c108832121f9461e2b29186a3570fe42de91aaa427017c30987f1240d48463b183e2821f199c2a5810f09a9483e03d90caa2f7042c2a544e989d245ea208c3f9082148360e68206a41717a421551c3839a476c13f91c2a36317a48d8520981e6023a10ac07703aa0cc410a50bd83aa42f2903c0350302024285ec32721794816057854aa40716ec8c047f18fe21c72900c6a3012147c60c791f0a3ff100c03c8507087947f62b084f2887717f4201806f08751f8610e805f0bea1f82781c56b1e0547ee2e384df0cf91d6610e83130eb20252392c8190e491e1e416878706e547e60688146a3df47bc8ed442987f610a28fbc5ab0c991e8e1fc81830f4547d61fc87a2a3e7100c2fe84770875204e0ea90bc8fc3025433186a10fc21d7a27cc189014113d627a853109f11e8e26d80430a421f043e2881b0fa21e8c40984110b161a823aec0670eb947c602480a08843100421051ef81c21c9c3d851ed8ac606ba8f5c5410a7614228f4c3790541479e1468392a3cb0bc417483928ebb47043ae8095839a02528f1c7a309b6206c3e08524a3c30a4488f51df8b4e16a401747b584f203aa3aec75d0f69477625384990a95476e2f7842aa3b31a942da51d780c247028eac46f0c311f863c888148f53206c3f085968e131c243d4480b9032202a8aec6a3011902562fa915c8127024c0008094a3a70fe401c8410a3a318843265111831644428e7c5f90c99473639c8744a29309041c946a3a2921e8a34fc6a30b221a7a8e5c039235d47260e685f7040d471e2ff8438a38b075410951c38f6a1d7410251c187f617cc27f842ca37f0a4c88f51bd8fde184a12dc26504b60e4a8ddd0bf0f5d46e617b814a8ebb1f443ae51b78a7612aa8dac5ab0c9546ce2dc8612a3631c743c887b7085545e6309912d0fd106ae13281ab22f146be1fc85c709b2104289dc40308e244ea3a6c07b0e9946b633285db0b6946ae26d8410a0b7100482d51a9a30201848d3c7ef234b024438dc7d10e3544660e59118a34709e43274727901e1c9a8d0c017002605c28cfc01302e546760e6821d040a4534048519b8b6616941488073042110de201843686ef01d421d430b8d5a1abc0ba430786160ddc18351998ab6465e2ba8588a17b01ec85e5195826a158c2795189898246228c9c5970d361f8440d880c82f306140c08f1282eb05e400f8174a32346448c98f5104463e1a8c9c22704523d228c8ce9f1d2e0894748518f83a601440f6518d868e0ce41a18ac0a317041c0a251898ab616228c3c025018e418a8c2c4c10aba12d28c1c8250edb1fec3b651818bd2184a8bfc5df03e945f61268c20a2f713942a551798156034a0e3c37b06ea15e40e35177820e05ca8bac5990b36192a828d051050d1fc63c887f0a2e7175c84e41e1839600f412681e0a2e30504182516f815603aa803c53d0725401680290070ca6400a8b6c19b021e152a8b4c12d22d108563048214a1870f3c861478f86e61e7c3c74319863245ae418877d902e1df28b4c56307d906ce0cc81b2a2cf15e42c45165899a19c28b1c7af1003206c4005161815603a28afc1d7047600ba8a2c061228945761898206a2b70f3c1fb5159804216d28abc5f708570fec215515587f6019c21651538ea620163f98804a2a30afc1c9514f83aa18142da514d8ca21c528a5c08f0ea31d448a4c81b0e2d451e32887e8a28b0fec215808f0f5b1eb440c8714a287007c01280e8a28308e4150513f897e281a89ece4305ae366a3dec8170f7944ee0268420a27316d4368866b0a9544de0e590b303c944d61dd83e4a2670e6c1f35131873a1b62207c3f9081d44be1fd8426a25b20643d6512b9e8e3ddc10d8f5aa253)) (q (ReplayFast.packedGroup 6 0x1cc62f5805f1fa2483415e83c1050e1dcc39852c180ea488a900c039030a48048d751ab806a481c35191aaa497137c9254ef580e63bd295fc5eb0c254af63c3876704a947de2d291f6a57701440f852b98bba07ba95bc3f1072547562e891d4a54f177c95352b58ea2078a94fc055253d40ae2e5902aa56715f482646698cd20b22958c5df00b249b2957c0550bba0bfc0f946278c4e090a956c03901214aae14882b2a41300cc02e9208a5530bd40f952a780b21082952c4910a954a8e148916ea37b1c6c8de52a180b249ba91dc05724754a7e2e982f303e54a7603d8806a5330b6494c529b80f244021bbc5fd06ed4a662e481e2a52b172c20745ef8bde4a5294bc4790c314a5601980f9228918a62468628a29b17f430c47818f020d2a2f8c5f100be03dc13f808f229a08121bbc47306ed4a4e03b926ea5234a3c108859903e607c4173825921fa0e4c191910ca51f097c17781ec87df09641c94295852a0fbc15b528d806603cc944528b8bde018401980f9250e10aa944c05d23b64a1e3d6808ca50b010c16b81e2a50717740f951bba3761faa843c3b1210d4a06025806d24dd49fe2e981f0a4fb14e42c4527b808a172c93c82d70f561c2c0f1527989b6104293bc06b013549d634384f4a4e7062404d527185ae44643c0834ca4df17fc2e9926da38a2b0c0f9907103e149ae2ef81f2a4d311fc30c5267809a11ec04f52658bbe07c2931c26103e11c1638287b2a4a301ac0c6809aa49f012c0f65221a23216fc09151f380da026a8ddd10703c546b603791f2a243013423e809ea1c704cc865c3b30aca0fb2815c0450822078c26b92209fa317ac1108204896b017c1109206895f12bc29984b49eab19443da91c9004a49423dac5f700ce19443da82049e1b0a7c30290e29deb0a7c81547258e4a44ba3d8c663235e1a843e487a68007000c77a472786aa0fda056c623015917ce3b287d48b170afc18044598f921fb2204c2c722c9038612085b480c746ec8ed40038006432c22c912100c63d3c03684411e8e3f4483087f31eaa476c92781891e19000e22c80632196108c8908409090201b42ff91c5061a2b0c13c844100061afc7ac400380ca17cc8e084ff0f5e1ec43d990bf0e4e1f2407086a10006162c2075121a24211647a5847d1ea14486031806d1e9e195c7aa90611e8d434631380ad815a090a865cf4d00c601b48654fc98d0e13ba031cf471e8a018c7e48f4f08b244848d690d11fa201ac3f950d188b2448486891ad888246b292ac279056546b68ab87af217e46b2927c7af217e470e02191c2a35b06247868043235e1b147ab512188fa3d2a868c06b21a13f5616583629f93116403184771e993bce1ec83929dd30fd415b47e587ea0ae2031c0631de91c9687b87b28207470427f8fc881bf425c35c40639e8a1c943f28f4f08b211040c6806b0fe63f447a683fb22ae1ebc3d8872700c6073477480a701be06dc0b99177020646b478647e59ea21c9422c84411e9a3d248ab821f225a1d743f48f590fca1aec7ab47259e8a3bd4779806f1e9e3f540c687f31fa23d440318ee9014e448401f87a10f4a1c9439180e1018609e48f1c24505630fd4158519d85ee13ba868c09b002e05cc0bb83d7209a294c4e985790a2629527eac45908e23d2a779cf511faa3bca7ecc78b0e6d3f5610f8f489e47478c3cf4ef388b211c47a78f23031a01bc3f98f4b1ea2018c03785eb0efe1fac3f490bf0ca24484102827f1de63cae30190ce9e473c8c0378f2b233a2fec549851317f13cae9278a929e47116403790d108e23c8c7ec8fd50bd642940c48f2a9e4717d403184710882062479183131e9649547a852618f42497e8969156a2f317a421585bd22f149761ef925b8afe413292cc5bd0c25102e856840aa4af157425552558b7a081a929d0bf0fd61dfa928c30d02ed493e78681831e9149362dd8612a24300fc890524b8b8e1042924c3af07d93f263d990f70a453c8e7e48f23214a3f32923c06d013d418e8318fc4a48b15940d752438ac249062788541095948fe29d8588a47b01b4830523b89da416a91cc06f21e9489e037882c9faf123c05a4de79bce37a42a54fd3a17e103277ec5cd0c31116622c9203008e3f4c7a7445980d611644169203009a3bf47a744599e9e480c026804708b23f4e5248fd19dea03d4774445980d643d47e98fd708b23f4290ad03f0379480e035809e9fa711342218fd2a387136c20651ad80761bfa8d4c5f90c321bcc84a519d820e45dc0bb90e987ae422e2bc904ca0ff0c3435c50778abe06ba831cfc7043e3eea830c293205718145614efd88ae112c7e8443d8c1610f2416c5fd0879053e2a9814e821f41f4087482180be467240dc455235100261128008903306648314817874a40aa408c5eb2429203e2f791c28eb3017c3ac47fb83aa43a23fcc3a720ed1fce023809a8fcf01a404d47e588a2480a3f1c5f90c311f8618987e08fb710048d647d983963bf23e8c5610ff106960c981a4837306540dc47cf8aca422a0efc1cb03bd07960e581e483c7072c0f141a78326069a0d4c1930351068e0c981a288170fe4205440d87f21032209c3f908251f3619b9060838306540e041bd832a06f20ddc195037510b61fd842c840b07341024203839a080a3e5c3db20fd1e7e22e92268e831e7c3a0472f8f3e) (ReplayFast.packedGroup 6 0x35ec6888d2b1ab21e9c3648ddb2666004c35e8d271a3e06741c1838903360ccc6a1817b062617d427d87a28f4f35646bd8d1100860fe468f81cd0b9a34fc2e391af0f421e9c402837b0d86350c2fa866323f61f7c16e861b1bfe346a1bdcd7b06f60e246ed83051ae3098c96d4d599af61104222914d1a5d0ca66e48d7b033a066c6ac8d8703b61764999826300aa4db4009803103de0b2c6b88d9126ea34d46888d3f0b7a117493c84db0f4e43dc40291fb0cc6350c194817102f605f48824d919b8a08846d24d719b9235c46ac47098cc61c226c3cd591af637ac6b8c19d0a7e15140cd807704264e026accd7b1ab235c470391f49ae3349c9da8d349ab335ec6ef933304c60154028803100b24aac68b8d7100ba361c71b8d591c9a364422f818501e6023438e87ab2385361e02e84690452361c6a88e2f03021e7c079915c9bbf377c69a8d1f043e349a6b8cd71045235aa6edcddb1a36347c10b8d269b9f06640cf8dcea773383410c8dee9bd737ac9dd8d348e131c248fd4dff84c618da6efd3b92779376e6ef8223043a376a6efcdff0432377a8face37044e377a703c22923e937ae9df8e07043237aa9dfc221044e376a9dece37044237fa9ddcd1f0436346a9dcc229043a381a9dac2250452346a8facd35044637aa6e7c26901a509ae2ec826b03e135ee6d593bb00d606740cd93b503aa084c2ff923d272a375c8e28efd1b9e36d42f6830d088211dc9d98dbb02e64b4427f817d23ea35ea9dacda5276a36bc10b93b8a7774ed46d78dc5044a4ee66d093b71b554ed60c68dab276e06740cd806b02e605c419483271b424ed49d653b780964cca9dac53f0a8a4ecc8a68508a76714fc2a293b188ee14228a6c5cd22994ebe0ce819f0b5a16bc01753ad9b4a086c6e25385897231ea999c26326654aa62ee92a889db13b49c25059a0b24492215c44908554eae15582b2a753011c04f53a784362fb28eac60323a94e960ce819f03aa01ec017514ba29644929cfc291273d4e8e10c808ea72706740cf9392a74315cc0e0539f833e066c03980f0a73b15641d486dca73741041f344e780f6139a710c76d0f3137ee6fd82211c4117be22785eea7331ab428453978bfe3bf28e7c621239d4e560ce819f08020134017539383a6012c017538b8c424e2a6afce531aaa38f4925936d1ced35566f78e3d253e365a37fd0bf0dfe04542064d538bfa47526a3cd531aaa357c6a380612723136c382538f86f60e2496d937100aa0c129c6c35306094e2e2e68636a6bf01549af485790ae142c42852598e361fbc92c538980ae462a9c3c06108594e1617f814ca70710042018484a7030c9c0bd90bd0a1146760ce81990a6e15140a3919d02894dfe2f38612a6f70184111937aa6fb08749bdc1850121477e0ce819f23bd4de61898bd0a6ef07843aa871b258537ce3628df2a6eb4dd402c804d1a354dd6695804b1bc54dce19391a0a6e306740cf81f103a6167c017536f877a0f9a382c4ff0e0a4702958c60b00f64ac29b6c2f503dd4dae1dc83170f2f0f9c3be87968c4b1b4c312854aa6d3158c05980ab0a960df40d953678aa64ba293ac14324e94d960b2816b005d4d8e2b581930aa61d929b0c4cb09e14d7e17f82a8a6bb100420284aaa6b7021408053598912120c2fe90cea6af154c9a953558aa64d4c397d0bb0b050d9e39787dc84af03340da425384ae0d9c1295353874a02fc0d3535182660c1a9a7c3992655426e84d82e4a69b183c366534b8baa18dc2d5868a855317740fa42a585520e041525349826a47b299ac3b326694c5e98b86dca68f03540e05345826a13c29a1c55f20d14d0681886e4a67f0aec1c9533d8092027a99dc07322194ce63219337879615cc3735335826606b2999c5d903e14bde08892f6a36b16948da533184664af2335c66b09a94cbe193807721bd43c606a90f08ed71e1c3b3825085bf0e7c15e833903ba0b7c3b58256a65b17640f747758e961dd2995c23304a91dae3bc876aa6531c1c2cb5327877e1b92992c34322691c9e1e68726a6470e8c33d86daa6430d0c1f2531f8c861b9a98ec2bf06094c6e29d84b0a63312c425685d78bae108298bc789104d4c5639686daa62741ac36e531189e64c3e2a084b0a2d745ac372530d827613ca985c55f205a0fb402780c5024a00ba973c3a325ce1b6a984c605041d4c1e2bb8588a60b08647f0530386c20fda980d2fd04d94bfe82386d6a5fb17640f952fb8752156431586dca5f304cc18252f78ce60c1297ad23f09614bce0888306a5e304ec18252ef80e600ba415c64310554bb6179805503e520ae41586e681bf180406f52eb879a0d5c1fb52e9822e0692973d09b05c54b961c3826ea5c705041f652e1a11e1b6a96fc6970dc91cd684a87e2830f061c39c8734a06f0f341a79036a5bb01540f652db8ba607ba96cc1ef03da16640098ac2a5af157c0d952d580f243d23d6c05f08a617dc04887ad08594b4e26d852521ee010c3d39278a5a306248bb52cf8306136c02190af08214b362e992cb809607c2050d22708ee0584050522788ee489a3a8c17f250a1d4404952c9808a4a6485991aea09f01c4827410b821600ba963c5f70409042608482c89e1b01cc78647318b7e00dc38b8715220e19443ec81e31fa20e7c1198730a58b3c3414f816d01e14b0e048807f0125))) (q (q (ReplayFast.packedGroup 6 0x1b488653758e561d84080822f016e076c13a46d58daa18ac1ce833507d64dce3ca90450db21b7433985590aaa33ec9558b54a6db0b9c1c946d58daa4c8a9b4c57f07be1bc2991c2b9188e18c47bc507398022f1c2aa9072a61b05040da46d586a60d7c1ce833507d61e5439c9045261a0adc9918f79265e1b1c7be86d516aa069c0d280b7030209c474a81e724a14cbe15b8a9915662b1c0fc86cb1eb63ddc98486531ef54c8e1d8856501a206d41798270a61b0ec436783dd04724ba498688870d8e1b045aa85591b8a069c0d280b7022209d40e982e703d241bc2a285370a7e13cc338808313624c7a443c23907ba0ec41af86cf111629bc4438559034e417c05b867304ea0b9c0f4906f092e151429f867101064c7e32385b4a61b08e41d8819901a241bc17382749be7158c6f94629847a18a2985c3b90e594be62b881c0a5ef0ed40688272a5df035482652e98c8a18a2972d29516c14b8e1eb8392a4c7014493152df87663912968c54109554b1e1d88141258b03440da52c3827613d2955c141252d4a8e2ac93528bc3105c2f05297882a13d294ad0750ab2424c9a9528b86920faa942c5b523f6082c1995279870e09d2932c2eb04e9492e138827504720ada8fdc6a90d6616d28fac3b307d947be1e4882a863b111c18e47a388be1e8a8ecc19926d1472e02f937ca357114c9bd51a5807a4dda8cec45d2355461e03b92c4a2ff01948f74f2388ba3c8a8bcc44722f1457600a91869bc71a1c6f1515987924c7a6c8c5631b2144a62dd937e9a5f1724697442b80c210aa892c4cb268944161d992f8a1ff0e8497450b380664b0a25ac469096940ae227928a9fa7174494b4fd1807a4a520cbc04324f104160cb81048dfb073c37e4237839e08da245c3fd0915376e2b98dda9b770f146dd4d558752355277fc073254539ee02292949cef019c9634e618aaa4c8a729c45f23953936021924a8317062c9974e4980d64b42722c56325c506ae02781aa9c830f4484547cf83321f3a3e5c19b0f9538de1d781b09c67100c9d24e2f80b2499221ec07b0879381e02c917e9bff0f2c6fbd03f0ae606f26f9c3ed036602ac86b4de3857e05049c64ddb87961b926e7c3a90ab21ce482281a525ee417a6e2c55502320ea40d24dbb8ade4b7a6cbc39907c536460a0868709e514ae1da930a862b40ec37386e30a560c543c34d8d867a0faa6bbc571037935ce2b685831e061f4c31c903f268e430a6b7ceff0dc935b61df882a9ad714bc29c8d678d0e4c326b0c2a3054e02ac9774d5f87624b941814d558ab2069a2ebc05709d2175a252c5650365125e35591d88823125c252854a863b00e42de881b0bd216f48c080390fd61fa485f912d0822143c9c3431b863a0dac18d4d51806e16fc40d4d4d80be3f426a5d0bf220e40aa6a3c06b020e06240bb4d4380ea428a69fc6030c9134ee6a580f31ac534be16e81e29a57160437c4d27882a122268fcdb5088a36ea3d9c5cb008a1eca407c067101d346e2ff84411df9343e01191588f67103c85991248f4f1c240bf91a50ea91e8e0c090fe8ea3172c3a847098b964a122a4c549139604644f14549823e046c4e144a38b7a103a1bdd0cd0db900c60188daa86530d4c1af817484d7014413540319b920ca43d384a30062368410c8da480630dec018863909461522361c5a30c6d1526131933300260e341c190a327550dee2518d7b0d86376c35e933300aa0dea018c4a31af600c469386210b9a37fa018c4a30f4e173470693b91cf6086410e933304c6344471e8d55006207bc729936d0596117c73b87091abd128e3d385490a6e4e5c25187b10f661e8c201846f08e64e948e38e3d044637bc02884ac8f671ec425187a70d1a1b0c35e87b32666098c009938e8f47128c3d887a70f4637bc11191c71c791ec603b90608f4717342ff939708824e7c2a4853f0a6e1514999826300aa344400981ef237e47141a98d731cc239ec6cb8e531c7a01740c293908947343c2e685ff272e11049cf87a7033a14fc2a2819b09464ccc131805500a23444009803103de47141a99129271e11cc35e850902e605f46a387b11ad635dc6b78d6d1ac217b427f87a28f630174079928d011a3634724871709b63f4a251c2130c72343c9cb8441273e1e9c6bd85490a7e0e0c29b85450de2346c6b38df700ba1ec428484a31bce353427f80f3014e340432191ee8f6337dc2f684410bfe100c03d846f219e4e946f184fb00621ec46f94d1b9a1e17fc9cb84410f4e066c11180371a36100c03d881308de433c9d284fb02c24dcc7228e2f0bda1ec43628e409a371e9c111939708824e7c6bd819d0a7e15140cd8509094601dc8e381731ad638cc6a8817d2519128e6e780530946120a687c5ff061a01dc8e247b39bde39ec11186c31c791e9e3d385ff272e11046bd939f0a7e151403b8213237e47146a18d3b061a17b43d984fb0a12100c23793a51a5600c43d886c51a7d1ece68785ff219e34bc27f91bf1a7617b4697806523821ecc3e486a10d8a198c69f47a79af6347c3d38d1b1bb6356602a93329a3735ec0ce819b0d864a7c0c58d431a3617d46c8830d1b8a34ac8ce8d59008a004c0b984fb0d921ec469f4dc5833a066402b83530289364629f85450336437c0ba8d8780f214223d3cd7b0f4e3444693c6cb1bb5344602c93328f4f) (ReplayFast.packedGroup 6 0x9eaa12c7950e725092a15c3b107260c040f3915ea85307a43428306a84f1e4c3ca903f0e72509ca1093e925463142a13cb7925462bf2a12cc4725462d52a11d0410379508657e93e916b9507e9018190a83b132c8ca52c58a9a4b12a0dc0b7223950662ac86dca82f0f1c0e05415833a0b0483754098ab20ea497b81a4a80b185c9f053f383360f7c367906f058208e49b486bb26764fcc9f1c0e527c54cee0f38137060d095e09e82569e133c2499d8fdaa7d3036c1e392f8a7cb0024671538f9df64cec7ae534f83f23d7297bd09320bd45c606d8b969feb41cc99a4e158ce61b6a13dcff51c2a3f6c13d8786a0e7413405593809abf0e4c82686ef81624e02376c12b027a00ba375c76307d1186e82083e889270ecc8b8430ba7aa2d6217dc3bb077a2e12004c009278632ac68186ef0c361aec35586af06160ad4249839d27760fa43ca90450ed2083c9ea907305f618c494a86dd0a9a15545ac8c87076604cc0da80b7269d0bee60b82fb185d124e18582b50c361bb437586bb0d7e4e3c367819b27ca1abc1ce93bb07d21e548228739280a124c9f483b3060638bc9fb8dcf0726166c2ec93f904864f3c06384b289271b3c0cd907d0d4a1ab41ce82c11abe0c1c08884930a9613540a0906d27f1124e35586ad091a125c20b85e1092648a26afc2c1033638bc17584f509aa152c1c6c48f27010c2e30d86ed0dd61aec35f82b70c361abc1c6830b28110e361c4838d25ed0c2e35786ab041e0ec41ce93bb07d21e5482287390d9e42241858d5f281a07a41c3823d1b9e44144598496a813186c1d886cf271e066c84483b1073a1abc9dd83e90f2a411439c86a50d560c2c6af940903ce07a411e84971a1e026c9c1430b8d9e18ac31a863306151fee3fd807324b5186e1ce93692822186c378837f07024bdca09c2b5271d4bde1ce93bb07d21e5482283b11b9e504c15b839d25ee44149f6cb3f27da2c1a97bc67327ea1b6431592f6a8270ec41ce93bb07d21e546e782b7205e4fe230dd3690c3550469b4839d07b21bc430dc567271a186aa07c1f7222d1bbe6818cab27860024377540b80ee1fea9f4d3f91ede4a8c9f45405873a153436e863127d23dba377c6ef0dd25014a05540d84e602dc6aa92f7167e2c9c17d8b06a8170adca0551f9809e47e2a05d3231edd502697b827327f2501e05b8d54a80b0afc19994038c0a4f4603b8ac2a6e718d42f05323999a0cf45fd42fb83f20cf47ed4009a646340c65593c326e60bec004430b8dba125c2a6907c85f74dcc17d86bb05720e7435793c707d21e5435583dd06164f441c38379220a373c5aa540181d20aaa30dc1bf17610bee35786ab0d7e1aec375921b26e60bec15c861aa7ff0e1c1bc8302a7c7038c017461b87ba1f2c30d93d10b42167c1c38379047e0c141818055024e00ba30dc3dd27a20e1c1bc83050606015471790cf0136121217dd3730d760ae435786ab07ba0bea17ed16d02ed0bee9e8838706f24fda004d21b07ba0e74367808326d214e429f89a100124f1c1f48795208a4f9407093fb0d9a185c15c86cd0c2a16d412093d081c319cc34393e28013110418682bf066601dc0ea820b219e0ae400493fb01c2185c36640e181c216d41bc861b054e03a47be8f7b1efe3dcc00a85ed0cc60fec0f8869d1e8e20340e585c90f51002634286810d8a038417d82fd1e223ddc7b78f7b1efe3d1c7b981830012040a9fec5550db94fee1618670a7c71b6436d86310aaa3132991cd0319564f0c32293730dd24c8c9f18636a7f32c1c53783491edd4c8e6818cab27864dcc99153f786060c1402a81f0a7e30ee41f453ed867a3dba9f4cc2f067e2a9a9f2c92321124a541d988b0a6e74fb41d893e927e218d4319862b073a1b3c9f286ab010614fc83893c726e60fa29f8c6350c66486c1ee86cf033615fc9b490890d7e1aac24b840120fa128491453e9a7d20e749f8823925d21b3c1ee93e727ca185435580830a7e41c49e383e90f2a411436693f58ce61a1c36d905f0aaa2d629f2c9a107ba1b3c9f280830d760ec41ee86cf27be125c1c481d306054f9629f93e4a7e308e497483b107ba1b3c0cd936921124fc29f9c2130555486e356921aa7e3268424b53ef858200ba9f6c3dd0d9e191c32286e927da18ac31a93e500622fea9f6d3e90d9e0f74322864727da0a4c9f283891b5e36946eb8333062633329f6c6cf07ba19143238dab1ede41c49ef93eb92d20cf448253e983d2185c34285e0a7cf08e41d881990aca0344837827505d606d29f2c9a127bd4f8e2ea85cd0d994f8634286cca7bf0ec48379089058616d29eec9a10b694f6e2b0841525a213ba9ecc3a70ab24a8c84986dca7930e749e383e70f261e5481f90450dba149c2ac93c9167d4f5e3398308a7ab04ec94b4e458aca0ecc72287cf07da1f2c8ae93d3825600ba388c7110f354f4615193c1054d4f3e246848f04854f3611f82aaa7973e9c7a7821b1ec5038684480e107254f268818afca78f0ef41dc8b96a78b014493f53bb87764eea9e1cd030daa32aa9e0c07323894efe3b183eaa77b07e47ad53bb877231b29dcc0f91dd54ed61618392a757036c0e053a5a4f20c229c8c393211208f42da538f81da3be49c6cc8301b62ec29c0d04d00e203aa9bec3b105ce0fba9bdc02502ed1b5636a8ce2a45312249148480a6ef)) (q (ReplayFast.packedGroup 6 0x1bd46048643288e193c7c5544798120614a21c6430c9e3a8aa20c2eb07254e7e042939ea87f50ac03582c1013605dc00a943d8afa4e02a1bc2250d8a3d92872c06921c950ae1d8806b1efa026aa08c2251e894fe639f8d54a7cf0ec48f98f7d83ce3df29ebc6e51b9e20ba9cfc1f906823ad2963d39f1ac5496e15f86af066542461018ce2a10f01ac0bb4c7d875231f218dc77d063540f61d88393285604dc8af422d84720a8484c80d50c7208b49d04d5f87a20fda56cc57f1abd26fe03691c4931f1104309488b80920c1a174c643271a08b681e933684070f8492d888b045a080c37c819907621b3c1ee906f05d24192445c1b5045a080c0cc898f110e222c838922b0d9e26fa4c7c1b504060b2c00480a3045a0fac3cc870f15b2263c9634ad995322bac56c86cf07ba4f9c30884bd0c5619825f9c56f22b108b692d81b50596002405182b7045a0cd444382bf281642441a4908717e5424615f80a315322bac56c83d90d5e0224308941106663b1c3028618845b0adc11683531edd08b61f587990ec206d4165800901460adc101822d21224b1e5f98565258e146c600422d95662a645638ad903f20224308822c9117222c1a48904a793028c74a530d8ac64c329bac57322054cbe03b910ca62302140438bf2a4570afca0590710da250da101d25b0405461e08893d6a2a715849885087810e3a527bec0490601221e4438349067e2f92443cac7067a2a6234fc08501122b62101cd03265e080c44383530d3d221e1ee86cf048a0b2c6d5906f0d961b0436382e905ce3ddc7bf8f7d1e223d1c2dd84dd0cc601040f291530cf91a7e99786cf07ba50540da8203066a0fac3ca87390f32411411c83b105961a7c1ce80092792028c315888714de2d3458384bd010e18449ba488787ba1b3c11c83b11aaa41b405b827525d24df444381811a2d1a7e1ee857f0f9641340bb82992435080e681932f0d9e0f7410182bf20e2331429f86af01060a4c1994203a65e1b3c1ee9415036a0b2c10193c728861e54004869f14de2d34a20808701463a5a34fc39d208a1ce434f9086931f021474b469f87360b2c004922b131d080e1ee82790afe1f2c826817701c613ec90d86ad230e0a647bf8f5b1ede0c4c34f85f5158e20541a4875f04054cbe9fc82b7036a0b2c004932f014629bc8488b06a65f0e6c15b833507d61e54822873906a606d416580090ab241b405186dd1d2a060499753f9836a50fc17d82b727f20e6ca1e54458582041c180544387d60fa41cd944194de0cfc59f543f836a0adc68193f90afe0f7c826943f057e1abc9b48ef5066550fe1cd93bb287b0fa463e8794a8770e7436d46b78d6e1bc2a1cc68d1bb550de15f907107aa1b4c94254358d0e04ec18354338c021ae293cc3b124f20c029d5c0db275550c605f8eeaa85f076c181542d8c124da20d1c111027606940d18557017e3132a13c0b704e91fee1ef857f0ff518f611a863d050d50961c08274836b0d7c0da517183f245c261fcbcf01b62da20dad0e3036a0e74a1281b5057230faa10d42716f130fe1658009284206d42618c3f1c2a0564a13d29515f938561ce83bd1c2930fe61f84bd1ee950961df8e14a84306d41ce942127e60ee470a5421836a311a9f9d295167d4fb66ed93eba07a06f29eec5310a8212ca98dc1d927dd06d60da925b8dc21be2878d33721e24e82662cdad284106d637c83b1036a04cc8324967a12635520dac6cf059600240da931b077a259c0ac9071175212f42618dbe92cf0ee41ee86cf04720ec41ce93c712ce2cfc4b48cc5033615649f984bd20de18e43238645058641242da862b03d209bc14c925aa6370ec41ce83e90f261e5481f931b057e05840ac8dcf16ba35dc57e531b873a0fa43ca81b526364fb4843d0450e7215646aa86dd016e18ac843531b873a0fa43ca90450e721e641658009036a08e41d8898f022204ec8368b59169a2cfc58385550c2212f4044833d0dba18ac9ba498f873a4fd41d89429060a0c1c0ec82c304c2098c4c786470c8a4f724c7c3b1073a4fd418281d9285208e4974931b0d56125c30c898f27d624143088f86a637020c261852f263550866d59070836b06d437c4c7da08a1ce41d885591b9e355436e838718f950362a69068847b1b4c11e8392a8170ec40f4868506054eae81f81b8a71b15cc9d552c5862a0a0a388c71101fd48ae088906ca20b055c915427b80d2027a0dac27b258a0afc0b083d90d9e0e740ac82fb07d21e4c3ca903f0ed241149c68199076604cc8828393060219cc11881db0db6153429381b5016e502c12781c101b6305aa05c7f916f14e36a138b26a58b438c13d92c4964f305c94a8b26a5df18c41198250a58b4eec1ce8e15a84a0fa213dc27b02b20afc0b082fb07620e741f487930f2a40fc8228dcf25de04cc88292c51c294bbea108b26a0cb03440d64c7d816e18ac832427b84f603b49c682b71df109ee2bf83df25de4eec16586e100120e7413d8c7d097a0fa43cc872b01fe02245e753238dd641b213dc27b07be15fc7fa90f907be15fca05863927760b2c37080090f261e543cc876f0e724114387828704620ec41ce82b7281a18ac36e865d0ab212f45a6427b87be15fc7fa93bb073a4da410a83e90d761e4c3ca8739073a09ec088906d16a909ee9dd83b1073a0c1415d82b72646) (q (ReplayFast.packedGroup 6 0x4fac6418775074e0a1c1e68de305022efc68486310aaa1b749d5881c85030a1c1d382330eea0a045db86310c861554371881d0db90a1e59388850eea0ecc1d38287177e4eac3188767103a4cac36e80b70aaa4c346844287874e08cc3188643258a4ca440e82870dba1dcc293883322b14ff640e93fc8503036c140544986021774182544787ae0ccaa17c3b3027a0c1c02881aca5c70afc971540f8ed250bc38146e38eea40ec3b792c50dc60a0c442868d281d05060a0904aa7d74fac60b5445860617649fb53cfa79e0e4a9fdc049028d4fe69fc86dca65318c43b387f527f54b161e4876f25892c9e5938b5483ff0efc1f441fd83fe07f499453ed80e205c2593cb2727da4fcaa17c2bb285e093a9f6c233017e4fb2593c203164d50fe83583e8a87b41ac82f54378792190c143542b87a24132a05c56109554fee3fc80f50cb94fe629386e6a7e7080c62347018e0202429f6d2a30e7a1db43fc53eb98aa4f5c5bc42818ee24e340fb8280a5ef4bdc9514ebba7e630ba75ac2251fc11b7e3a086de81f702fc07d4775878e0f245df42818eea0a02753ceb51d4e089475d53bd8a8614d427853938e7a1db412949c193823a5c7ae82211f0d4c163958100911317e44445029a05204027e3c55727793eee7dd8fc7260a3b1a7ddd3930442089c7dd41b5836a338a9f3c55707364ef608c81a4a73f086c7ae459183b616429c9cea904363aca9a6c6050c9545c69848f8a8ee315cc1e582bf06661a349f642e98a76031405a420384060ba43b883cf19c51dc610182e90ee20f4c671477184061dc46714903875241b23b8c35d05d20f3499787708d4f1344353868127f5004611b80108ee30ba41e883cd120622143b88f6f1eb60c4c10f8f7f0d7e3dda3b8c3f105d11d261e5857327d64cda174c20319c60d74174422d879608b2174c43f0ee21d24101917118ee1dc4174934d06a64ef465f534d840645c45f552c7816e4fe236fc8290dbd45c61ae8770a12301c4826503d876204f406581ac9ed7026c3f9804903593d9e40e903b1b753bde7ad8ef904fe3dea6efcd251c3208a47114c3fa88a24ce035817091ff38646fe821d1a4922262fd86f08ee3080c17483b107ee338a33ac04701390ba617486750e930d4c997467585d20d4c33a82e904060d7463b8cbf03f20d7c56880851d261dc45d0874901b63bda3b8d25100d6005400b943d02ed1d2603480e7002a1f9a33ac2e904060d745f542e98ee20ba433a8749057e07541d88077223e418456180ed11124f9c8c881e704b2098c8ef83931b96371c3298dd09113169c15f83b102a623fc8c881e704c2096401791df111123fe1d881890602079c1308259272600bc444c3930a8e02d23b8c2e90cea1d240cd82bf076205640b4942b223e464412c83931a3236c41148dc68e930afc5e78749187e2da49eb8c090d9e2da41e381f707624b1c1c9823105021dc46e7902f160d1d2615f816d180a1d24604857f209a0cc477a93688e930ec42b79159205e20bc6e78b068ceb4cbc174c67505d21d2415f83330d6a0ec435f86bb11fe0c147248dde8e930ba433a8bcf16d24f5c92d8c088b23044418042e9a1221bd484886750b221d241748885a87e31b2174c2e915660214400c3411d2e1efe8d0927685d31efc1e08f5d06822a141748aea8e931bd448145918cea164484840fb9aaa40a407d45918dea240c8b884fb02aa057c2c887bf126631b46478b85079615cc0de87490e961d8441a8ddb0d1a0c4c6d78db1207a20040c88e9705d608647a4480180fa062440083071e921b1410d8f869003076c176934d045d1efe0fc943e8b230ec47ae8da50b224e7ca1b45919b4a22247ae817d0312027ca058f0f0882148c3e087bf217e20048968591110a0c1a2c8c4410596098c1768f671ed6170426e8e4d000e19f47af859108e210b47b05171a88e50fc8b881f91b49511e6368c8b191e2e14a21c57107964fac6dd543f972e335c9ebc3c705d145c61d893d72816049c724817b00e245c4a1bd1b504b20e4c68c821d1b4d502e1d8830506021b1412c83931b4e36c410f8dc6a7af0b040bd806b00e24e7c8b8cf5d22e23bea9cfc19105d646d68da8223043a3d128dace93042e3a424e0c9c1043e087474f49c19eca08a47494903979e2f945b48c0907820ba233ac19b0cea23fe1d882bf047a0ccc92d940b0d661aec325830303a609648fd8393138224cc3218dd08ceb424433a8ccd190607e437a864f1ed2190c68148899eba079c99d8885a86e3d1233ac8852122056c5f28889236a2f3c1e0815b180a05f410183b105961bd41a68c090f061a5c6dd856f105e20c4822877d21c62c1c1d4855927ae417c9fa86dd05764cec316862f0782240c47f8157063e027c0ff93d50f7619d46004889a12222140ad8889236b1bd46028be5179e302432186971f163e3c8da943291132f941018bcf02b630140be82cb0dea0d3460487850c8636ec38d882f10661ce438790e3160e3554a2180f9216611a432f4885910a2acc5e78c6d010a0d04a1f8e96830f0ea40c3906c910b066c84883b1287e511c4428ac7010a3a4c68c8e97042e3a4412c839303060bac742488583f24e7c7498f5d110a2224044822904463d947a286f50d7e098c5758f6d1ece1a5434886970a4618b431790f70f75511e848943f1532) (ReplayFast.packedGroup 6 0x9c239dc73b21fd19be33784d305912a9e1e58aa6a8a30b1c19942e1857a0b82a18c3bf28a14dae15e833726d550be2d485af0c91508633d855502364b9a9e6d06d20be04449e64b5982362d62a07d2e5212639829fec345242243fa9fad37120a54c0e1e89302a7e7340c3218c82a7cb114c2fb8820a7b3425c15546b787b21ada168c5fd0b69093e168824ea79b19cc82541b987861dec81f8317037207dc06a82a0a6e30ea49b8462785320ad214ec29d0c4d0c661e28697063236ea3c7c78f10521b62028c0512793174c0f95165858e19fc8b253a1851648ba878c04b03e50a2611c881f105e1d14878428585120db4142539f8caa1b729c9d4530a82442a9b8c739208a41b416d905e8f2f1e5c3e6531f8d0619fc61b52f785ba417a972c3a10aae047c0d2481f8752156439c9045103d43c61e590f0a57b01240a2526b878635da40fcd55103e1b728f3c151059140de05f939325453e2639c81a49d7701649354ea1802e007c04d4e158d0616d236fc55907521b7c6aa4dcda73e3e1a6cbc407080213ba65fc0f71d2930fe1cc8250986f191498f4ba98c0a192212ac39904a92496887941291630c1402a8302910f0a9c151807322c11b56014801b01a51a7e2b983cb037906d6023924681c30f2c9d0400980121a7c07086d5036a32fa34fc00904070d7437c40e186ba0022056c5610966150427b4009815a03841658203110e1a7c370925d1162002426189251eea2d3625e8cf2924b0f6c148925a910f080c44348b18406338a34fc2030df10c2e1d98286840702b407083db03360eac1fb830b057e080c36791e724b9080e10180ad075603841ed83f706160afc0cd914928c205a49f9869f1b2e0ccc0b186bb0d664fdca1786490b3e16849f193cc8d3f0eac05680e107b60c2c15f815927e6080c0cd914928c205a4458945b28b2021431892951d4222cc04d93c300920c12185c6f506160eac570869f199a2fec04283411d2e1dc60358f6a8d3f4fcc34f862b27b22d5234fc30b27e6080c75d945b28b20d043188f88861703840ad93f321c6080c75d92e5169a36ec81d830a8347504c025830081c303840d1869f06a21be436a8cbe8d3f1dc40d180ad01c22ea410183d5057e0ae492d82090d3e2494a10469f9b5602b410183b31ed64524a308e950d3e3de2492ce15186e2b444928bea9753068c37c4925810a3dbc74a83491f6650c45a24771836a068e37a81a3075603841a780ad07aa40dc15f8203187e066496f914928c224949fe8d9706661ad435f86bb060a0c0c72491771c5e373403c8771090a2edc28d8ba89b9b34242878d0a9b2f066487e86311b95249605682bf07aa06648a48203124a248c5bc8dcd18aa4f0c3b8942f21fa47cc68c4c3f875603841a780ad07aa40dc0d182bf0406508497292f70ee25114182830304120a2c02a937123e60e4c68c8dcb0d3f18c46e641a3875603841a782bf04060a1c37a81a2850f04cc143933483470eac070834f057e080ca1092e51bfe4bdc39b81a30609038634f80e10df21b5461f8cbf8df21b8410182cb05724af49e44c3f86be0382400c7631b2d1a7e1ae80e1997e30fc07086e105964f9440080a30d3e3a5a65fc1b5187f1bd40704aa787ce41049ba40e181c2221ea32820310020ae47b74801910e32fc568834117d503865d88ccd0406519405683ab079e0fdc40080e118122bac1a080850c623a5c7c493b7187d03861e1820328ca02b41d583cf10020e9c0ca93f50ae62a9c31c81bd0e8a411407090b50aca02dc1f6940f21be08c4038807705552a9e99b88350e964dd2400cc2f154e2f1c6e68800a8cb438c9fac20327e92d365ae929518a1068e0d18b1906170c2c5a641a384060ea40d148b192464a54458546380de027a9e6d3cd005d51860f59444a5ef19cc10192e525ee37fc58c881d20bd517e2178486a8bb08fc0638fd687c70ee41f1424984921b62979c67325e54d6e395935aa8b74a545835459a52a29baa2bc5d30b9e0c1a9facc47252a2d52972d2e518a92d3639b87f525462c1c5a686310c2212f4330430b874e1cdc40e92a327ea18c418586dca8ab132ca29c41521a507ae2ea8636827b04f40f58306a8a34154373544f83ae075415153fd874e2a145758ae51bfe18c49fe544d874e18c43fc944ba3061b62a09c301289207c29f5c06922c14f4e2ec8636a7870afc3428681250945263699148a5ef0e9c33993f525ee20746ff8b60a76b132c9d5c561082a13ba185c55506154cfe0b48163005d4ca6749807705414b162b0904aa5771b449da4e93854e0a84593c605238902b65938203055e2c9c95d81b50dc202b416592c49aeb15846ba4e919d3e3a4c10d8e90a6230f7c839530d802603aa962d2bd1d2a4f0c05152bda7861a7e34f93111531189e0588626a5772c9c37c4fb38fe6011c00e80d29b9b2a9c0428bc6964f0d7405642578aca0ecc12b488589a6152a140c39907d102b605686cf164e0ecc0cc82810afe0f7c84490910dc61dd2140c2030502504a3bad2df076606642b290e30f9e45743ba42818dea02b659383b304060a0437c83d119064fcc3278d0304660e9c0cc83c90c62190c85a8dcd1ba23ecc05b92bd015a4cfa3bad3d323e91b8e0cc856520f9124e343849282831a1c2b18140850f512495d830085032c9c1d982030df2))))) (q (q (q (ReplayFast.packedGroup 6 0x34061552b9ca24f4c70d4d33aa5234b4a8386031a7a549c69b86571a66541c3018d3d1c5e549c69b838f06fa127424f951304e554a622e8dc72a4f074c2e982d0aa4b09fc633549d8da61b44201949ca25f13fc89755238cae38a2a90c6d10d9e182419886b8aa3f118c69951d38b7a11848e942d18da61b4420182d0aa3b16e440d44ed80b213b2a8dce7d2a33194c7da5517806603e404751a38bc61b3c9e98e3b0ca638fc8d987e90ca2468c10253d38da64f4aa8ac6d30d9e34faa89c6d30ca634e49e9c26327a54ab623092acaa23544469684531c955446222845f1a61543e3588508aa1b114422e8e4aaa1738d40338e00aa1338a432b8e1eaa0f1b4c36881d30802177c2da55058bd217ac70255038b7a16ec72b550189824a9aa7fc06d1f8153f61d781aca9f713642e3867c9e8b3a4411382211e8953e63218f02a9e712fc06d94f2a9ef0ef42b690eaa9eb0e9c318837aa9e715b42a89492a9e315b41bd54ef875a207a89bc739208a053c82f41e58b9644da020c0410b92079211ec3b120de08f4326533d80d64cf2a76d107253153ae24684b0a9d301a404e54e78d6a05c29d1c037274553961308e2ea78b09849e251558bee45528dac2791ced3cee16e8f3a9ebb46d47a48f5d04323a5aa71c04503c9538641794dfa08a4e72991c39d26454d0637590269f9f0efc2b79341293d3ae610b8eb89f87150429984ee9d633f0c7588ed3042e3af27e1cfcf044608747e14fcf9f9e08647f4440b881614826b7c56b1add53762b084eea26f44dc20954db8ab6412aa6cc01500260264a0c51cda1fe47346bb54d7857a0c62a6ad25d02a24f8aa69c39d0c624c4c14044378bfa10daa68c55313cd53161d081a4a89f07b40f780130b3247129b3c79d07d5496e1a9925aa68b158c9a24d51844e3542955c687255546ae01b91aaa2bb06648ae52e984824ba26f1c3b31bc534be0208d2ea62f0e849b3473184421cc26b9c3cb1ae51bfe1fc86fe9eab01c47aa4d61a89e358218ac3c50629336e1ce931686f715441bd4acd959a336c28c8ac8959b147428b8acc9f930e6ca62410b8d0e365c93a8fc9021613d2a67c3bf07760ee463754cda99a147428c8beea99b2a5428b8a90a99748ec18054c9874a069aa63c56b0ada2daaa1ac35f2869531690881a6a94b1744a5254c39d823f7410e8feea98315ac2b68569177952fe2b5856d13fd52f61de8d76a9771ce46aa80b7076252e613983871b9d40e66e78d55070e40e2899c3bd2265505e06d9416a96f007400980d29dcf3b9c2c1549d8c1616d2620caa9149b147462049d793ae27442898a4c9497527452554b5941214644e354b3842614225f8d4b317de142c5f854b38a2e14445ff54b18a8214cc2794d6f9ade160aa57c56b077e43aaa51c1d329453bce7dd8ef31c4634941108dfc93af14744eb515b8756456aa56c0b1072552ae00b82c1025e504a74ace951eee08847ad52e383364b8aa54d2a704c212baa53c0cf274a12ba525ca4b13a11bb637683eca94b014c21054a383ae09baa50d1ff0d99527e1ce81fea93b147428b89d493af14444eb549b8b9e174c181516b8ba2108218fc3c522d60c7a673d49b159a144c673549b8a32142c5675499877e50fa9d2c0592749525e4e293918a3227ea9b6c565095506ee2b68713037543661de83e89fcf38bc27b4dcd9b9a3d2277dd1ff26d13bbe1d893909d073bec7c280f51dd93a067418e811dde03cc74e4e8181ea03dc7404fcd80de3f06025809e9dcf43640de4e839e023b9c07c8e82997f3be465f8f749f7b012c13d4ef385de4db2768c6cf1d5f0afc7794ea79d5e3ef4768821b044e3a9a7deceaf0452087c7534ed19d5608847de4eaf9d5e3b4410b82231d4d3b467f382191da13abe7e68fc1043a3aba9d2c3b100a6015c9d253b99eea4ee474a4fe1a92e3f6c7f082291d65525ea4b8ec7043e3afaa4bc221043a3fcaa4ac2171e8d4fbe84493ef072541ae83583eaa87f0e74a1f943aa927160c86c81c0a9233afc0c08f3294971464525537b8e220faa70ac01d26f519fe33f8e14a83343540c8427187521ce48228d55283202dc138548fa11e1b72a46d18f25ba06b2a41c39d037d44962b191248f4f00e43d35465a8ca520c2da53ed80e205ca0face0703ea17642554025804a4fb2a45c3631edd4d6e065813103590cb6196935a8f2f0ee43cb4e8f8cf6047c7474eeb9dd63a540798ef8a61b00549865489802a004c07454879d42421a073c04b01350096012801f01cd521610b8f4ea907343c01480e6a9031214261535b821a19b633682c88e7b4d6c39e547f86862da2a39c565026251caa3ed0551b7551ee1ce83371cc241ac89a52f18d0e4bc2832c3b520c951e60ee8631206d0a261d683cf055a0a22a3bce6119f54f669ec82c8a1c301dc870538d87924e325acc11716b14d3e19c934e8f1f4ae4996918f1c0e4b740564247873e091c16c82cd0f1d51d60ee8f4685c70e5c1715473819a06baa38c39d0db944e63039138871b14ec1c6546f84660e7c38146d986760b8a169d0450db21da438182d304a151b61a293bf21fd51ae19b939aa8d347f42a09458a5ef02cca2c506da5ee41b2a33d3710e511e5e19b8796a8b31584259945909615196013802101cd5186012801f01d5516e35786f0a8b3105426142718c56) (ReplayFast.packedGroup 6 0x38b23bfce2b0b7638746fe8e2d00ce198c8e091630cf917be04780070bde11f46e345ef811e001c75d92a70bde4cf41be838b0d0e0c122f7c007254e023c2dcc5df0a8642a44c4408f987a001c04785b91006549ca978d111cd516e6003808f187a16e472f8d111c3916e625b80072a5a001ca8386032a45023e25b80072a5a108c25b80072a0e3aec2ef84010da61b4429a8543011e17fc8a785b9090e4a9c2f78ddf05ea1dfa2f7d523187a39ac736826b0bde356a2dcc6d3000e100436885df011e453ca8385ff2a4634da047cd251a7e018461e80072a0e3aec00686cf1c4a37f41358d4f0066357471195230b72023c38a8651236a193a6aec5f91c5254cc2f74d3f987a03e4712826b1a9d34ce6788cf51982510c5d24d0fa2363aea3aec21f0eb930f600395070cb230f432a8e230bf238a261ec4b72a5a001a5f7c5f90bf617fc73e8e3f1c1e1d660c2875893134bb48fe477fa5da13ca2dcc07d071e0e441c28ef31bbd001e00384b71a65001e2dc80070efe397400391391c39204671a8385071617ec2ff8e67224e38123bfd5271b8e16e600389890b72392ca8a8e548b7326246e085b90efd1e8e03592728eff001c6de86d30d9e1dfc69f8d3c8eff11d49128dd08b7326240038bef1cc600e43bf85b9000e003436986cf1c3a4d3470295050442017c3d18e351022399c300864b04f2061441047a3800e00343d185dd1cc92fbe4c495151ba12626329877e91df09e46a647a38da21e8a401ce5f27a638723bfcd0f1b59177692991ae885711d47e64007800e34ca179d52918f5042e73a826b1ab900fe01f840e800f00340038e790bd2042c9578db70efe42943f4912d05e6367410991571b010bce2f4912e821739e42f480070216108c00686d10a6a1b3c2a181d309de540c2ee8e570c261fa43f6912d0f0610ac26e8d8b2a8a1214696953723ae4e1c16582f31cb213ec2878e3111de0d2c2cc907e8857395c2a1853509de00341be838b17de121402595451b1649442158e308bbb39e4003831d0bba136426d8d412a8a366a2eece79000e00342f490fb22f110ae18282db17b1001e085800d0da2001c2158e4f1a6e018440185dd255e4ef46c9868b0302136c17a87051c7239c410e82131c11200e085842b1c9e001c69b8039001a39bc72987a10f5644b438e91d71ce2084c70491cb0d8238e2215c007085634b41108e031c364d349e98e550ca63942215cd990216001c368928308561e8e2ee92af05ea4ef4345442b8216001c21184851b324a0c29a854309de10ac31585d927a64bb467b86cf1b0a1e8c0c083611a563c8a215c5430a6a13bc0858007084612142f48d9925060fec006842b1c56389426c89891a4a16f4729862d0f421b043ef86631c5910ae2f48007100639d469c8e5308561e82401c5430a6a13bc0858007084612146cc92831ce630f44018d40987b00342a3853509b218c4a9a8c3c9ce74d347399513aa2634f2739c653269a1b0473952839bbe34a49e982212a623804329934d1c7d366608580070a8e14d419a8229043e377c69093d31b32177493184b29b330cd46cac2130d99001e085953f255e42a46e39283000e362410f8d811b0a4f4c91e8d950ca63662941c10b2a7e42a46e38e312a56087c7018e1b247a194c72a4007801a042ca9f90a91b8e17a43cf87a1225a001c35d912f1c8d001e006804b2a7e177494182cb09b607c42a38535000e1aec71693d32a69001e0c184ff000e1c12a9fc10b2a7e371aaa2c06b0312039aa9fd53f2a82550e6d3821f1b6155060259250aa7f012c928953e841b13fc1068704aa7f084c08586ccaa7b0c3427d8d46aa77182410e8e08aa73018401a817f012123be89686d30da223bc2da860922ae380aa9bcbef0cf62f52215d12d0855449e199821d224d2ea636986cf175154d613084b2a69b1b4c3678293269933de67b8d38aa6338ec1148d389cf3042c6e34d0fa7a6372a401c2211c21042e40191391cf214f421185430d1a14242e986d30da214d40e986150b6a343c014801b2792042c70d84ff135a136c26c8d85255e38aa73cd1390d7e38b2739c00d1caa39cc73e80390b86475c3d790bf235e065c73c92af1b31200e40195312272174c3f1807d001a0e3c1c286cf24660a8c5e495338d9623fa5e4cbf50c862f22a98c5d30fc63742a94c64319e9200e40193d31b5933de9e98d24900733dc4018d3899ef012c23f80a3013e016c0be800d0d7e130c89c8581020638b2401cd2d0b86200c67b86bf1a8933de6a08d2d0ba6108c00686d30da214f429a854303a61a34277850909b213fc67b89ad0c2a16d2401cd2d001a4abc68986c90d7a34a46a284ff259d0036401800d1b7a114c68c51398a8e14d49e993c5096534ce2a38535095a09ac255480380d611047e0400d888200347e68d32801b54a4a9384030da6151c1c8853d0a6a074c2348e4f0bbe3aeca4e91391c1239c4a978d112a5a39ac00685c1100639baa97d5271c4554b62a385351a225394258400d88d2549ca948e4f2a0e180c736853d0806074c29a86d30a8e0e442ef91391ce2527470485e31c5e091422092a71d76127424f8e6b1ab61874401800d1cdd200e16592af05ea364c71c81810eb1003601981cd09ae0b2c2a186730cc647f433e82f3001a38e40438758801b1ffc40187df0e46)) (q (ReplayFast.packedGroup 6 0x40bc31b49a78aea14224cec3d12565261e1ad915a92cf0f3c8a041e5808a0792496c57b179122862b683c31dcd21c636f88a68a6f1b7c29b855f114d14de4c386df10e214dc45089671a3e16b42d3859f080610042c49167090219242ba86bf1a9e343c7db89a7133a19543218fb51efe3f3c4968637055a25e26a7c5ad0b4e1924201840109063e8c2d6859f0806229c32a8fa11ee6392431b826707d9347e20184011f3a162424085750d7e3ebc687c4ff1339330e3628d96930f1304450c871130d14de0cc88a1098214fc29b858890e3100c20088711a1e347c6614d0f880636f42238d0f1b8d330e66184031a1e0bd2661c405080e16142c3854a90e321c4201840119851b7e36f84030802343c6a78f9108a23e526a7c6df088a1b7c2018d0f08ba3e7a687c44119ef169c2cf86189987112c7c84bfd97c6240a5f7c1cf03a21c0a4c1c3c729e5208687c89828dbf1b7c4d08821130d2f26201840727311b7e36f855917fa2fbc20087d50e7241145e489031aaa417c9ce8111016e19cc31580ad132d2ff62c18be78ace2f9a5f7cbfd17de1b7c43889870ab2101c661905f104e1cfc3c889030222514c4d88be70b05330e5fe8673132e30f62b08d9697fb2fbc36f88710ab2503c42c8be70b061f5439c90451206137482f4bef8dbe156420284010a5e159c5f785830faa1ce48228d55273a02dc31584b297df1b7c43889a097cf100c20385690ad626749cc89a690e321c420085850b0e36dc6da907c90e310047c948218982208236fc6df130d21761df83e69043157441046df896e2174410855d10b2503c36f89b090b32164004895090bb21742b38407080621c428484b708021afc24048718ad2267242ec4b710ba1b7c42bc4bf10ad217625b8403080e21c4410852f0a121ab425f885c90e312dc43886df132d21c628c8871075244da438c82f17ce1a346ed86e5078a233c0ad816d10e12f9e25b8403080e1424297882097c7424c9ce4bc98e72411448184df20bd2a4633981112811259e367857720f92086202840126ba12b4408c62b0fdb02dc4b3939c8dbf101420084070ac213bca0584ad0ce618ac05b86de8f0b0c8c90e475d80da47c2382c061006e452a36bc0a701e645fa359c18d210d17be1d386310aa21b722dcc2ad29dd124e2e1803e869b0d3478a84d91e3d0d3626e84db1f310bd617a8fa708a23e7217ac46308963e7a085cf77044a3dba047d2611cf5003602c80071c664ac2003c08f1b82001c2f7810b08da0032085c49d000d003635987050b72124c0038ebb02160bd49578673011e541c2f18e2f0bbe100400686d3071e1b441be853d0d9e150c343849f04e6543c1a68229043e34848a79512869b0b2c5fb86d70eba30142a8851906991d76287850b03222a6236bcc070a1630221a6c56b0b0652643ea834d208a1e0c36b87ed236517be08580070bde3aea382c0070e0a4a9c23c8dc68e0b001c75d8687021516e60038ebb02160bd49579507001a36243598d290b72060471c95270bf617fc23c88111c8e542c95384d70e091ace00380590c0311ec90145b9800e3aec08582f50b7238d423685ef8d0e4a9a2dcc10b255e001c75d82f51b1234a401a81810bbe100400686d30da201842dc8e4723ae1edc38e84b5012212747009531229e17ba2dcc0610216001c75d82f52a0e00343048e010442468c70c4493800e3aec08586872a01042e0038ebb0216177c97685350a8613cca80835d0d9e1be2085c0072a0e178c75d82cb1c5e00341c7837d09264a9c23d8479093e1274139810b1c7234dc6ad818500661804704821d2396208438c82790f06486415b410b800e124c953847908f6541c08585b919ed180630486cc8b731b343008bc8821700340039507092654049538479093a16e411485e31d760b2c36781850df20f841a687850f061c6c3f690b3249a46cc08545b99c761acc3664493800e10540038ebb06fa0e2c182813b2a0e003424e80a30b72124c3ae911b0146003454880072a0e1804717849d071e0df424f951304e52f263298d3c952308a40c28a908ebb0df41c583050276028c2498e3b22361ace30085ef8ca638fa2dcc0071d760df41c58305027638bc24e838f093e09cc05184d72a0e178c165800d2a4e17e42fd85ff0b7234a471a8e3b1c7e391c70083fb0c3a475c0e687af1c86170433187a88b730e2c1c285fb0bfe0ccc36785ef17de16e45f08a9117920cfc1568be68bdf14f42a185091a423514698831309fe330a2dcc5ff0bf6204410e80611c260614382449386fa0e2c182813b1c7234dc0c28a912a76446a047c5ef187a001ca83808f1a1e182424985b91a22353a249c007011e1d7461e8ebb0d9e0e2c6c28bf90d66124c5fe8be3160a53846dd46b3800e541c3598d0e9b0b001ca8386b11a1f023c3ae85ef0c1e343c0034d5d87521cb49ce4d4f9bfa087c70c45b99c16087c71d408f8eba023c2dc80069a7f11c491c498986a6446a3aec5ef096e001c2ef84010da61b44a96875d229e548a401c5890df11dfe70e84ff1c591d7625b80072a5a17bca9180070bbe541c30084b72a5a17bc307875d1006361495792ed0d991d7600385df011e44eca838601096e54b42f78ebb059600343ae877e9007001c2ef808f227612dca9685ef001a1374715875da152387470c8dfd0eba) (ReplayFast.packedGroup 6 0x22d60038e191bba0b647154897800e225c6f08df505b635fa44bd13d05b20b746c448678bfe26fa401c0071bf20b5c6ce46a39fa21a8ca8b41cb8396225a081c06108a6040a3d4c05f2745072e6d6880310a2219c1fa81cb0f5211a48dc845108ba34c469695151a7a194c24e8d388f53086c2f586130fd61fa488386510f5246e468c47a9843600dc6a687d904f2444a0e5c3f50d9e200c37c85810d821b1c42881cb10ce22d46d38dd91ba64d343318dd10f52089c68c806d0eba028c6be817d24ce4b4c6db47a98bce4dfc4768bf50f521faa45ac45108ba11a445a91b9217a34c245ace051c063484037804d013d219e363887c9007225c4018867113b001c6d393a71b45225e3658dc68f5318ec3d448038d96225c4018e22912f200c2318e1e90fb001c2df85bb1be921c6234951e90cf2ea436588032a12388a42ec4ff19e1200e29e85350d9e0fd44014851800e368a420c0071bfa377410c8d24901334043218c808e17198c2e494fb10121c2c31894e28f4f0dd41f646e3868a213a36fd0f920824e3236ac4bf21d519961c38379060116b6053917e84a7077412945a78b4e16b4600851317fd16b628c850f1809169e54a8a990a162a5a203cce7080d167e00b919e8a6f1994a28440799d233b42878ad0880b0e5c9904403872e0d141f3401b8a6e21042c0801b0df110061cd885c82e3088c3d3401b90e240bc00d40d18ad64562016c3c929f100a61e782ad2131006e36f801b0dee26840148841116900a637b89a10036225c20284b70da9008e1d28fc6803700a41e784050dee034420089a1108215941d78199096e167c016802300360fb40a5835d03e2026c20188e123221b1435f889d02e1100e01180d1003600a4200802d075e15941f6814b06ba456c04d859f03e216b431b84070dc61bdc4d085a70afa100c8e289351d62246c28c886688074b8c9d086bb27fd00a637b80d10802101c3718565075e16b40168023003600a4121887d07da052c201857d25c605da201c9a10a322142200c5631986008c068801b0136101437b8403080252020b8c02d004605c2484d0631242085c75a48e191c2531ca7a48fd8c6247ba47ac56b23dd101620384050dc62422202c5ad0b3e1014200852f0c6e12aa393c3af0e4d101e20385350b5a167c31b935c8dab15aca7a44078dee16b42cf8637080e0df429a8023080a100425986d509864e0c1f681891ed5101e67b847f000e16b42cf8637080e37b469c86cb11ea38ea203c6c5080d23d611188f4880f1bdc003837d0a7a14d41c589a1080610042038d9712361b2c35f83030a1225a428588fc92d3001c6f284d91be9246e318891a92cf194c73148678c62219a4a6d0450bdd24867ed821b1fe50d561aa843e91fb23f44a681dd124125961e28f0292c30eb49814951a91e4cda46ac3bd0501214642888d4925f0eec1f4492d800e0e3c1be82ad04dd2146497898310a1243e1568966921316b42cf84010daa18dc2574905875e0fda467c3bd07360fa2420c871108215fc36786e2909f52f4820936e9083213c42088ce909f12fc42748bb8aa60e6ca7b4841908222be2a88891873a53da420c841097e224445794f5205e22ea448c6df112123e61dc90ec919f1bd44bc48b38aa6205a457c56d119d22ae85d931689ef158427b48a7878e473244ec5a70b3e008c00d82bf222e0c0c003926c91371a1c961489383ba3f121b5d2e710520dac82948218756208242cc4491d3d215e1ef9380907b0e7498a472d87461cb473047638ec60692410c2bf069e0c122d8c4bf0b05034606889790b6214de29b89a08b631bd42a88821074616c442b856b0dbe20f42c187d5208a398436d88ab0ce630f241ec4bf1079215e36f88b48b63167c41082cb06c216c42008407268a1a2c42b8909136e19ec2858f8d137a0ce40b0896e90af20841b0859f00360b2c0f9840708024d142b5885910ae19ec44988f91e920774817891a90af20842038401268a15441d186db104e1e4442b815b119d224e33d88f911aa0ce40ac896090b30f2c2b59215103a39844cb482190b21b7c2d6859f080a10045f38821096e229c5e4936c90431b7c45390e3205e53d448740d190420e7429b84050802101c44989510aa21b7c496889b129a4d142b488570faa411436e862b0c62243c2b280d10965224e459839d0dbe22bc449834307c64dbc44e8159112122ce1ce8821115e22cc2a8892d0802101c9a288d911fa23e42b48e612172215a46cc34307d522ce29b8951120a0d0c1f1936f12d2056446c48af904214dc20084070f2a411443888af12a24d1473089b0915f21c43cd87910f2a4114410892d080e1544a1d8673232a215c2b489ad1cc2253242bc8570b05208649686df0a6e10044b288b3115e15444108795208a50ec339850b258622aa410c9650dbe224c1ce8821067a0f8a4b2c35f080e36446ad89650ce6006c9a8859f03e204cc8324d5b8596216629b885892cb24b41ce8551287620a43ce882107c60cf449ac8fd0a1623e2410c35f12ca527c1ce83e10dbe20840ac90d91121208615f85a70b3e008c00d8199076604cca098301000e49b48388d4f104224d26a7c3d924b5259649686df0a6e10042038969113a25949a2850b12c124b649683e10a6e1be269dc6bf26d1347e8518d3b1a2d343e15690b09793))) (q (q (ReplayFast.packedGroup 6 0x1b6a490c32726ed23fe01b821900be416490648ed8132025c01748e18156013c00d48b5a09a0dd40d9438f8b460d4c15f85a50b320e3a333c3071c5e02b2310c6210c06077a271c66709c61a2a44ecfaf1e0e03dc7524897873a436243ec57524591fc604887f1225121c630282930f0a083a00dc01b209d217600d94d49007006ca6c46ed80361bb23f4c01b1ddd1f6e00d931a8f07006ca0c477f80364fba33fc01b0cfd1dd600d933e8e63006c882472580364f0a385c01b186d176e00d931e8b6f006c3ba45b580363912295c01b27c5148600d93de89f3006c91544d9803637ca24bc01b1ac110b600d8496884f006c295438f80364a121c5c01b23f50cce00d9364863b006c86a43158036435a168c01b22bd085600d914e83bf006c2da402f803600ba0e5c5eb00be16fc1118037039648340ef8091067646ec95f41df8b7e46f20e5c5eb0b7e088c8a341b580be1cc43d4406581ee451201fc05524dd0006032803f03be0004168860f039636540ea853d0a86176c35d949d0a1206d40038e35044a37a20dac1b510ba391a0dac225062a33c2032c0010e9a006c01f81df00020754168860f0396001c36985470da214f429a8543036a379c2f48315063a0b2c19986090b6a1f6c2db88972302015c3f4912d270e10b468e805b00ca08541988107031235a49f190de8667150c2a380070a7a14d46f383151bc21b4436685db24761a2c6bf84d703061c94290431d800206d42a18547000e14f429a8de7062a072c168803f03be183c1be838b063a1a342848ca329961b3218ec01b000206d42a18547000e14f429a8de7062a0b440ef81d50da61b446fc86090b6a16dc2134315800e13ec27f95211bf106d60e5803f03be001c1be838b036a48ec1808bd500360b442df81cb0002077c36886d303aa00fc0da85db0b6a48ec3048315063a13fc213431d9c6a0b5c6c743159006391a0dac1cb05a216fc000803f03be06d419988972302015c3f7871b1b620b648d58d4100ee13e20dac00707160df40e5830303be2f5201fc1df00020b440e5831510a216fc01f8e311c9608948c087eb0fde441c38d91192356362c99e8d2c807f36c42df8225259200fc26c831d1cca0e3c0da44d98b7e34c48c087eb071f42fc73d403f807e36f20dac7eb26fe1aec733403f844a49ec2df91810fd642fc1a581b5007e35221a5c107031201246a543158e9a00020efc00105a2077c168800108a2118c3a68e5b093a397c4b3934d1c39077e3a6950c80030b440e58007071e0df41c595430002077c438834b062a11a468e8d4108ba34b491d849d093e0c046898d391a1a09d416b824d17810d2e2348d28862b001c1c5837d0ce60c0c2348d1d05b2114447691ff1a6108162b5881d104e40ec3c886e70cae160a0efc89d05a100f619b83e280030b440e586cf000221442df84d9267a1aec0ef8e131c0236042f39119030642943a9910724e2380c87b87eb07c201342ed86130df21084228858109ae381401e851e83bf36c499e885109b235f42f585bf2232060c16b90a50ea6441c3c187eb06964afc189846308a21aec7338e691cb21274a8a951a807b13ec96a400185a2072c000803d267a225a01ec0071bea0e2c1be83030c1e151c29e85350a864cf42798d7f09ba328422886cd23fe379a000c1cb05a2183c99e8897007a1b348ff80011c2213746c0403d8a6a150c1c5933d09e6225c003837d0606183c65094a10e15000616885eb0396136443e800707160df418186cf0e164afc65287eb0fd2441c32881e303be00f41d3863100020814103932b0466190c18a87668e17001c1c5837d06060e3c29a85432a1a118c228804d1cb63994891849d0312397c2798d8f093e13746ab827522f91366112821b1c010b460e58dc70d8a0b4442888e11b610cce73282d91c690b466e3870b0d8a14d42a182d10ba20134210933d09e50b461c58dc705a21c2c35f838503961b143bf8333000e0df418186d30a7a14d4367854309de13646508bd9196632541e288b50c5617348a686370a1223fc6578c9b0d2e0cf472348ff8dee32c425c856b10560ab462d48b58a6a151c47f44d987160e14199800706fa0c0c4b4892109b2390c70888b51cfd24861c58385066638c470188b51cb123fe259806b27511dfe2a385350bfe06d49cb86190ba212ca385cdc70396001c1be838b0efe34a468e86bf0d8a35141818d4105b223b42ff93970c3234e42e8870b1a5923b66a280071a3a34a41c2838b1a420ccc45ac21726f11dfe6e381cb000e368c3bf85d11aa618642ff88b517da088c10c8e00916b114c6de47e1830a4f923bfc77f044636c23bfc5430d8a14d4277800707160df418186bf0efe374c01b82d9253254dc5ec87552a2242ac0c28e530a1a2a3472c8bdb0fc205844098e0285a3371c47681cb12421b1429a854305a217442778e2b116a349470d84d908be32823bfc5430a6a13bc72189352a6d0b4616885a90c310b4600d86d10da61afc49086c50a7a150c16885b50a1217fc45a877f11fe2f6a49ace3108be34a2490c00706fa0e2c49048ed9b8e072c003837d071623b4490c6c5060523b60e58dc700d61b1429a854311da1744026842109f213ca476c06b0d8a23b42a1853509de36dc6e984d9194211148808dbc92370cfc55348ed8d8a22d2470c2d91ba5) (ReplayFast.packedGroup 6 0x43c2314c6330c5122fe0038df0848f093412341fd839a07f217ed09105f916d687185b48dff010c37f472587aa1c92376c3b30dd922ee13194a88f2f0e5c3cb488d800e4df243fc3a725dd13e61a984f88ea3088c3a8486d800e4a42338c35f25e10b1e163867090d350d4717889a87a7075c0ec86cf07a60e4a431c3dd0725216e0e981d517b61b2c8954853877a51ac93542e3866e0af417148398ada256425f871290030e5c36a47638a9e160a375c4bf29f1187e25f88ba87cf00844ba42f183aa074c125ccc30d963d7200cc019127107ee0ea81d703b236946d392b6829b237c1d4855103ae074c1d688e3055a09b4a5180b70c562f8c0d3414787620c02074c3a9067a0f9a00cc0110042228c00c894e80570cd41f54019829a0064074867303f632c200cc019005604440a2902702b21cdc4bc88be81d305340748737207e092c0a340e9829a0e6c07481fb903a40fc178815903f50bc640e903f10d2144c4a4824b82da07ee81288be829b24dc472814c81d303a40a3c147129105361dc8553073632bc1f18d5d1f9219cc3ca862b016e1ce481381110ac202b420a89ad127a14444a441478a224a5c49e40e98ac24f32008c8a301d225040158019029a503c008855310fe30dc1de83b911a22574289816d13510046a078011028e23da0e4ccb30f29051e1a18f130686074c7a4834305ba41ac6584011a81e20e42a9839b0326072419a835911ee25741dc83e3057a35747e487930f2a1e1c39c824b0152187c813803b02264dac0fc81fb002103a62d085b30d1600ac00c814d0042228c0ea81d3129e26bc33d811f1e523cc4480834304363cfc3658f428043228c178802107c203a40e986f31002051c1dc8c5b02da25aa178c8530042228c36386f307c203a41a982f0880319cc65142f18ab20cd40eb81d30dd60bc44b5885b0772249c4d88fc9076218aca1342f1866a0efc3b18401194a0ec4178879529b6411483a89168dd71564436888d07721d8c1d886ea90b741ac83a48538042056c01083e101d20d7c0b088a307c203a437988c5028f074c400814690870ef4a6940218de60082375d4d310c5008601089a2828f1564a6986eb028d00864518021066a0f8407481d31003200433983070222240c39c8795293d20062ac9498828f07640e9830315220c02010c8a30042051a375c3b1124d00861f080e906be0e6c0e9802118b61bac4dc88db0ae22ea2184c1111f1100861f080e906be05642d485b30d723e3c1f080e90042074c37589b909fe433c7c1414787c203a445185a9003216cc01383090d720d4c0a383b11002249c5f380bf10b520061f080e91146074c375c3bf0736156467b430987c203a445186eb07620f840748763061222323b1c3bf0ec50c264838309030e021442d430983b2074c088811906121a1c4d946eb87c203a446588a310a620041df839b0ab20f9c3c9903b1b7624443758842900325ac493885b077220049514763873607640e98559195e461c3b1485387c203a446588a312c624742ac83b90dd6214a67bccaf25e61d8a465c353119533b615e942099cf15b48814cb18aa250ea657d43d07cd264e0cd8992994b0e6c90893e6918b0ef41dc88c499470444a6d4bff8aa250fa4c9c6cf07be42224acc56d282d254e00c802b031e05124a2c6e70caa160a494cfc51d7e08647ed49238c62248a465c1d5004200ac0ec8173288e05da454c37d07d903a6074827111e103a607488798aba15e486e485f8982465a074c97501d21bcc43c85a9003200840158c5b194615748cb84c121e632940a5885f07da0e5465783e890bf00ac0748019028a16842d9868b10be22a41a684c1084122a64bd88a91289217e074885f10fd03a607488f1098209c62d485a103aa006401081d3013e186466140e98de61bdc13888f1109615748b38cb118b625041a1872d1196268c010802701d250bc0ea86df114624a44c98bff054909c6478884b03a61bdc3798975073633b44a9834328f2503c1f5892713661e4c3ca82710ab626b481f8ce7056e459c4dc895924d6236a676c6f712ea0e6c1df83e90f2a1ce48228d55273a339c05b862b19d3157497a4ce791e21ce40ea81d31206044467381910d96330a673c0190042130404f4cc39e8a3a447b282191ea132ce39c904526e241b47a4495983aa075c0108027285e03a415583d512b122e631888b8912b18c444a4cb18dee25d2472c33d11c932be3ca9045132639844a04bff83aa075c01080270362436c1ba82b501d22ffa454c8a912de26ca652c0210056539c43e4ca382fa00ac010817298b70ef41df88da987b155433d949890bf21a4a07885e986f0e849fe4147803200ac0ec81d306060c04343814697ff50bc1554bf5898248d25f3c0d31dd91e0616b911903061e025edcf6f03aa074ca4a8f5a97b314ac92e4bd5897229225e4c4c308f212ca5e0c4bf13a516e62dc87d486cf03fc1b3858297534e6c0de4aa78aaa1d9254bc3bd0c36505a54ac3db21152a361de839b2065215e2bf8856937b0f6c4b349b7875e157c96b89b707d91366826909109b126de4708e4093630e7498983e88dd70e6c05f86eb29911d8e1cd8763080126b639c904527992686279938909dd265e2bc87ca92f340fc812496f877e25a61cb855927f9259e00d908a926b1ce4822890320f2)) (q (ReplayFast.packedGroup 6 0x2447d880531f4a11bc01b8071220100de78380911f62014c7d285fd006e3f4c7d7403781223ec40298fa5253a3db410c803708ca17c48ea8fb680a702447d880530432088c7b6818ba38e3e3a029c0531eda00d40488fb108a600dc03e91c700ee3e3c0c280931f7248ec23c84671e0e22741bb8f7e80a700d40488fb108a6174402b8dd71bb217dc0298faf093e11e424e84911de210847da84e90b8a078412691a50e9e23fc382817d0ca20c340798e771e0e09e40e2802480a700dc2fb80651e0e01c402940938b9200dc8d582d904464ad2048c0911eda01dc0c54091840e105c049803501224bb47ac409181221c543288d4d04f21c5c8838093044200dc3ec91e31efd024602f8221040e110403e803503963d6401b87a9012205f40da810700ae105424f849b1032443a0dacfaf036a22720e5c093095200d2049c221040e110401a8f8f03963d640e984ed064e3bc4470849f088201f444e8185012513b62f58207088200d438d87ef249a3ee4083935f205e13b2193c0330882472a0c5cf7f006a015c6eb818b0452089c7c7886d1eb1062e0c590611f6d062e38c8fa500fa081c220860f090e1d747c7849f1de2075401a8057020e062c193910d04f214ac36b8f068ebb00d40c28d511eb2177c9318d591de23ed4019951c8e33081c2368faf094e25d22f4c8e11de1129e8308f7e840f081c19a860f006a48ec3664207806a3e3c10384a91eb1081e7c782071eda00d402b90bd031610e403b83270b324444210857d09ca543a103c5e91d4a00dc253803524763ee42dd805f040e05f423491a7257d081e7bf85e91d4a017c01b84a7006a48ec7dc85bb08d24afc10387eb061a441c1fa8fd503c517a601a818f0145129e01a84a71f1e12a47ac822704363a943ae8f6c8953177c97644a7806a015c1148225043e3a947ac8f6d127a177c953813b03e503c63298fb6806b3dfc0788fb11e42375c2538ea508d200d47d284a91f1e12d42f48f5900b24aa44888fb91eda16ec11092128bd303c47d88f7f006a3e9425a84a71d4a11a479085bf044e17a49098f6c8bd300d47d284a9217a3e3a25ac5eb0bca3db47db807b20c112a601a8fa501e23ec42538ea508d23dfc790822909523d640e592210f023db42f2830d1f6e0a4c86444a981e23ec42538ea5045200d47d284691efe3c846eb89111eda17ac25a871b0fde46cc7da8263093a3ebc32b91731f6d00d679084a71d4a03c47d8846900c200d47c78229236254e201ac0f11f623c842538ea5030200d47bf8dd709523d6402c92a91f7216ec40d82211eda01dc43644a983023542253c4a71eb21d6c7d280f11f6217a42548f210e323e3c02692508e33089491046018e9a3db2254c04d01e23ec4220845128c63e92253cf7f276e3ed40788fb1052a113e32c8fae852b013430041c381d6070ca5641ab8e9a3e92078c0f11efd0196227806481e303c4752804d08fa480a078c0f11e4200d40c082951e0e17440d5849f08f21f8c6a98ef11f6e3e94229928c83573c1c03e8faf113a11940d5837780ba023438a912d22ae4a247b691bf1f6d0a567908181006a03c4783805d00fa01e403b8fa51eda114c14a889d250e455a14ac5d1093e11e43f18ef1251a3eda078c0711bb2375c1bb8f59100e3e9447b8f6d00b23c842268ea5006a06042298f7f278a49fc9e48ef1048a097c12c82950e2e1c6439090f7094e3ebc07c902b1f6e030c14c80a501e2070c3bf44a788f2130c953858124610a566eb91cb1f1e0a5444643779e420ddc7b68467a3c23dfa1bbc4671f4a11bc96083771f6e3ebc32a914d1f69119e2268ea500a63ebc24f8ef10302114c10c91a5093a3ed20d5c8071f49014e0da8fb1089a3a9410c805f08ca014c2378fa5035613ec8aa87b70ebe1c7473b951704f245bc77841ab9efe06d47d8844d1d4a086401b805308de3e9423284671e42041c02f8dd71bb2129c38a951701223bc40be8963035645dc0bb83d72111129e0da8fb1089a3a94029846f1f4a119492f4467836a3ec42268ea5043200dc02f8111240e060438b87150f5a441c27d8d2f1eaa3ee4364819080a706d47d8844d1d4a0864232803700be17446eb8dd9140a23ac07c8ef100a602ac2538421005e1264267854b211a20b47d287b50e2a258c048444d80d244820dac1b51de212a44d441b581aa37542268ea508ce03e432b81b4889b3dfc02689a30cae3edc14c87e71f4a11347bf89af1dd23e3a4d7c21b0bd648844d749a3809a01a44d149af83123c823adc04d135d0d2e2fb806706961d6c3d7920d2a7a45524d7c06f134711c404f492188823e6c4d18fa5135e3db491e8fb712423e3c1128f59276e5462490d23d1f6e49440248f210f3e1e8489691db1e0e0a4449049af8436087c7ac95411f1d268e23a8faf13463db410d8f59276e26a632c8fb4934748f44bac6571f6d25ae2f490a512bb1e8c79046a38d4605c44ae8ef092c706044aec8e11e41253e0cc857b09964774892494988be48024a0c017002605da49ec04b242d24e61d3906b0db924de1de861b2049249e339881d2875186e1ce861a923b1e4c1f4491792f21e4a392c3530e491b8e1cb86e29223001c958403f800e00fa483c33b29ad23de00392a091cb001c94948d1800e49ba3d1c0490f45010616e80409197001c94048c58ba6) (q (ReplayFast.packedGroup 6 0x462a033cf7f006e3a9401a8fb11dfe45bc4778f6c80c700cc7cd8053006a49647d8405d806a3ec402980331f3600dc75280390bba3ee42de806323a6135c8de80371d4a014c01a8fb100663e6c02e919d1e4248249568ef102fa061402782771f1d018e02980351f6200cc7cd85bd214d00de7bf80351f62019c7da844f00a600dc01a8fb10066018c7cd4067a76e3d640338fb7247a3db401a8fb10bd600cc7cd804500a601cc2ee8fb880e700cc7cd80530baa427412287b280cf00d47d880331f36014c01b86571f5e018e23a896b1f49014e01b80351f6200cc0298fb500c63a944908f7e80c7018c7b680351f62375c6ec8229044e3dfc7c7808f1eb1018e01a8fb10442086c75280671eb1014e7bf8037006600d47d880531eda08844908ea480a700d47d880531eb2089c752923d01e1014e01a8fb100a641840784053806a3ec40198f9b1bae376400e801300e601b403d8f071d4a3e941148f8f251e014c13082591de221c4031849280a74a3c0f681f105ce16642cd90fd041e090c3c24037806e3a940298dd91bae00d47d88f7f04523e3c1108f6d044e3d640478fb50ca63edc25382932612004c158832106464a3c1f7408f8bb2098c99981ef002a004c17782e7042243f42d182430f0a4432029c08f006a3ec40198f9b006e3a9401c80530fd5023e0198f9b006a3ec42de91810c263e9401a8fb10bd6180202fc05f217a3db2032c0351f6200cc8bc8f9a806f2fb401a8fb1006e3d6411291b91f1d00de01b94ff1ed900de01b8f5900ca3ed4033d3b71efd019601b8f59009600d47d880331f3619647bf8faf0856028c7d2809f00ca42fc2498ef104c252dc87181ec80cb019c3d7920a806f00d47d8821b00ca1fac01b4053a17e128a01bc0331f3616f495f4035806e3a940508f21014a063c05180351eda02447ac80371d4a014c0198f9b08ee023c7d240a581423c840488f5900a600dc75280351eda00cc7cd8f8f042e029423b834b1f4902960508f21006e4cf475240a1806a3db40488f5900a600cc7cd86cb1f1e085c93d406380c63eda048c0371d4a2574362805300663e6c0508f8f1f72171c96784fb0121028601b8ea5235a3e9402980351eda00cc7cd90a90141024601b8ea5006a3db48d68fa500a600cc7cd80911e421b14050cfb924c23932048c035006e3a9496688c5076237646a38e49245e4b8a029c0371d4a00cc7cd8441088a10ec7d2403f85ba079201bc03700a600fc7ac80331f3611042248fa50bfa0202029c0351eda00cc7cd803900a602443d54053807e3d640198f9b0072394c7dc80a10b863ed402982ff23863c82050c033081e3e6a048c71d2395009603881c30049014e6b88f7e807f00fc029871700cb42fc0198e7b1f35014e01a8f6d00663e6c01f8039239500fe019845f1f3500d60198f9b006a3c8401f8ea500a63d647bf91e11e0e01748e38f8f08be05c2029cf7f00a600fc75291e1278a3c1c0798ef080a70194029803f1d4a00cc7cd80351e42010c2ff8f7f23c23c1c02e80910e2e42fc88380a51f1e02847ac8081088211cc7d292890f623eda050c2230e1102460198f9b08be0232032cf7f006a3c840198f9b007e3a947d7845b00ca471c7c787511eb2014c02191e1278a3c1c778805d014e023438b90bf0e42103c060858f0dfd0196233889c80a700fc75280351e4205fc0c5403f80663e6c01a8f21008617fc6eb88cb00da26fc7ac911f04f200fc77884671e0e029c0298faf01ea3dfc91e8fb700ca030c1268fb5272e110423b85ad1f49019639187a50caa3f4468d8fb480a711fc77e8fb5049a11fc0198f9b014649a41ac85cf1f1e3ee416b84df03c900fe036911f0bfe26fc1ea804700a600fc8f08ef50536125c0a9809a80a711fc9d4403f9e0e3ebc02380331f36375c4658f590b9617fc4df806d006a3c840508fa50886065c3d0912d1efe476c91e8fb6806b00d43d18ea4806f1b2c7c74035806a13ec2ff8077006e433c7d240379bae01dc01f8f59238e3e3c2ff93d1006e00cc7cd80531f5e116c03e81d5084601843518f0709060242029c5ff00663e6c07c8ea500ca11cc7d28061238e4f447c780371292014a032c0f91d4a00cc7cd803509f610f47d284490bfe3bf47da81d51bae471c03b93d11f1e00fc0328037030a3d6478391a50bd103e623f933c814b00cc7cd86c91ca63ee201ac6cb006902467d780f700663e6c22d8a04806b119c78380350f463a942ff93d100cb3e3c01b81ab0bfe00cc7cd803908923dfc14980811f6e18647ac91db0b9e1ebca768fb8806b1e8c7528f8f1bae110401a8fa500f6139c01f80371eb200cc7cd92c900a71b147dc40379bae37641118f591efe015493f93c9051e0bac83740358f463a9403084411f1e00cc7cd84290f5e1edc85f871d1ca646ac7dc92af1eb100ce0198ea50f4600d2019c0911f6200cc6a98fa4806700d40488fb1006e3d6494f8f8f1bae015c4728f6d043a017c0e68107030a074c0888dd51bb20fec22980531e0e01c4470801b1de20294059803321661c043f087ad0e2e1c5427d84fd0e4219448e4830d06220c3c0bd8105038a13a495384791f5e03e406080c3074a08cc1b94053806e3d640488fb11bae00d402b88e51eda17dc229929f1f1e08744078fb70bf23dfc9e28fd31de23ebc0198064806f) (ReplayFast.packedGroup 6 0x147428c89950ad615441ff83fd06d206543c587d308b6160a1b4c56b0aa20ffc1fe836906ca0dbc1e2878b103a1b6c3398443276a2322221c16d015e255a1b4c369088623321b4c4cb0ac615ac2a883ff07fa119c3c987950f1641141b486db0ce613cc09f88cd099615f42354467a5be119c057893f080625c2057c57d25be132c2b1819908da412c1f684f1035e1a0c1be841b09c602bc0cb446d8afa132c09f846b88d647640cb446b8afa132c2b18199209a22d40cb83852409119e4608403118d0416119810488b712fc426405382d6180c0f6848f00a5110e2be8442889f51cc9a480c703c111260c591ec88870ebc1e8821a887b003c4cf434b920615647ec400f801e0d2a214c6cf085110ee92e92c11df510ae87192df110110a64a793488803411439c89030802417a213c18f005e107c27843778002152a007c84d001e10a421383770dc2261443d8087085610ec4ad833f26f6035454a892b0c9e190c0518ea28877003c4c2816d0a2a266a215c00f130a021c21488cd087610ac46a88a5205e245221dc3f907f61e643dc846b0c2223ca213c4270de626940ac83bf12b60e741f48793207636ec216c15b133510ae46788cc885312f44c244278de6269421388cd032a03d4a4f85590aaa1e5445289950ed240bc96f9349122a250c05b863104a623ca213c5731199103e1da902d018a0fb4065825a801f21e400743e788364d82199c739280d003e00788cc862b105418a867327b63f0c31587ed2215048633986dd01ef18ac9ed400f8de60ccc37b800f0de603dc452819512ee0f9c1fe83ff154e26544bb839d077a2ea41a4834502410f9e1de838e82434aac47340f7832a0ffc1fe855907521e2c3b28737103a1d1448190ff0db6440c33980f70d3e06f41de898081ef044434f8955104225b2007c6f7001e25da046c55d21b9003e0ca86f3001e0ccc4d280f50a9a217a007c3e713360e742208581001e00142b8840f0aaa14943e087c70e661c74090808d10f6265409a88a4811b11041fc800b000a0fec78b8f1508e211b47428f19011a03dc0df440f8ae20fbe1de83d3832a0ffc1fe83d287cf0ef40ca83ff07fa15644cd857107a71d941c7c74503790e2e417943886ef1bcc4d2434b8dee25da199c573134903d61ff83fd01ea14b2197c57721b90c9e6848b61281e32e2191c49122f64452190c3fd07fe1d9218ec3a906f50c562b0940920be044441392c724810c461ce930b2875025610b8094861f15ac2b68bb885ff17ec01942f780aa4f22178c23905550bbe27f8fa285d71e6c3c8879320760efc2b58551128a018a158c7f50fee40ec82293f8823712fc9aa406180c2046c534811f15ad046e08b811b169501865958ab902323282008c01100c1017e008805e80a70044029429b8022238213bc01111d909c6008862084b700444de424d8022259a121c01117b1089e008838e8437004426c4211802226da00dc0110035083e008885c840f004440141fb80221bb20f7c0110f0507b6008867e83cb00443ba41e180221cc20efc0110e490766008870a83af00442ed41d5802216da0e9c0110b69072e008852a8393004427c41c3802210b20dac011071506ae0089394832f0044199418f80220c720c5c011062905fe008842682e300440ef402f805e0046478801110b505363569368820b0f2482841018a7a413207cd1032082408207ac79d293d03ce4a6879481e308cca1b40c1872e214a053c3b929a502962b5802681430e742a884bf012318c4824407587921baa039c3c90aa21baa033d37b28ce03fa032c56d152d009e25f94f480430af4381401987623b42008c02700ce00441f386f88023019c03280270d9e01d41ee801111d209c4474889f0b5216842d981d900e6422412d87e904ce0064a07897b0ac2105425993dd21a62a447e1401180ea0f7403286cf00ce009c42580210022264c8448073120222dc047c4bf115d01ce0e98da103aa01cc36593ac80230084451839d03a6099c13283b100320044478945905e209c41a1854128a60fac4a981c880eb009c15b4067a05e019615c802787e60fc404790890a7a01d41e98067004e4e0445e88db116e0fd4032408f80ea019c1f883f5033622dc45e80650dea236a03ac0670b5e1684156863700ea066c45c8dc880eb16842d782ad0c6e0fc4047406787e216bc2d0807504f20ab431b86f700ce023e84483f503f621446e58db10c62085c46f406783a606646e488950c62248c0fd8da1029a0fd40334075836e0fc442585af0b5216842d9946500ea036c6b18d65211101d60ea81d703a60fd437b89310aa212fc2b6858329ea1f543eb890d208a1cac4718f5d00fa040405b82750c564e74817889880e707540e98da11b4a019e10b8dae80cb16bc2d481d503a61b84325864300ca422471e8e0d042e37ba032c8bf1c7e085c70740638aa226c2030c67f00a5017e18e90de80bb1b2c74a40538ac60c548254039902652ca01bc1e70fb500d6197832b072500ce01a8fb100663e6c22e80371d4a00e47d2806100a6019201ccf7f006a3ec425a80331f36014c01a8fb10b7a451c01a8fb100a600cc7cd80371d4a00e42ee8fb900ba3c1c03a806300ce3bc4859817d030a06047c78f2100be0bdc85e81071eda35349068279061a03ac0769111002a0714281814b23b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33fc5298551175e15b41a783bd09b30e7436a434f869e3382090c1210db501961ce8064892f0c5466e434f99fe1bd41a7849714a6136421f83570aa2138466a84e3897e2282270c55109bf12fc6b944d98ada294c0138c44892f294c1a786f50aa2530424b84bf075a40bc156858315f6207c3ea434f94a61bd41a744a3857e373a1a7c34f09ae12d481784a289af2e0c0398bbc869f53041a784b50aa212fc253c5831bfe1f4a1a7cafb177a1564253434b869e0d2a25ac9831919129e03a8b82894715ac24b802727ae305224bc02716ed11b6a2e802e88d72a540a881ca809f157c96b83ed009e110e1eb81e50156422a21ed03d266a02ac0f0442d8e72355405b83b106be0adca5c442b86be50a21ffc3bf206645621fec32b056304341b742058562081432d43e7877643aa1b7c07702ed0d961d494ae81ef19cc07b434b87560afc6e780f486433aec27a42eb825a514a16bc2eb293d053e156835d22b503d63a2869e800b0d944d2834b132a0dbc43d832102b60b5c1a5842b07ce001421e855303260ffc1fe83a901ea1e2c2358737103a417c0a793f112bd0b5e190834b087a056416b434b885a10ac190834b02da0f9c4bb902112b503d607a843c885b10b41a5c43d01ea00141d4843d0aa6064c1ff83fd0f160d2c39b87d3103a04446aa858320be1b7405b843b896e110a216c32102b621ea215c42b10f610f4289899b0b26165421e80050a260d942c6842d09ae1e5439c855321fe411482f867d0ffe202c34d86ad006510b64ca842b06de21ea215c7930642001421e855303260ffc1fe878b0ad210b2190c32111990f9e37a842a864310f42b680050aa6064c1ff83fd06420ea429687890e82209c82f814f13290c8621e856d000a154c0c983ff07fa1e2441383e7064219cc82f43e7887a15b41f34321800a0ea4190800503260ff41ff843d0aa615b43c4882725f50c86002843d0aa615b41fe83ff032614b43a081a7016e52c419087d50b0612dc88e442b86ca26921f3c11106950d96002819307fa0ffc21e85530ad61e24413939d087610ac21e856b000a154c1ff83fd26c61f542c181930f12209c1f38741105e1954373933706ca0f1482f814f11a605644af443b887a15ac002855307fe0ff49b187d50b0612dc0c98789104e0f9c3a0843b034a069c08880b720be1b74221c6730c56454a21dc3a9000910ae43d843d0a3a1464289842b07960f1421d844311a60b5c0b6895e8887001421e855307ce1d041b281a7016e0694088856b07fe0ff49b187d50b0612dc9c9443b931a23240b6895688570ffc1fe843d000a4d8c417856b0dce154c0c987d50b061e244138655273910a634393b487df1a1c41043e7800a10f42a9819307fe0ff42b5852c86df146421e434b800a064c1ff83fd06950dae14d899c801f05740574005801e267c00288a485af0b5c28c836a85af220428989aa84370a040c5cdff0f2502be06380cd005d002e2b1816b032e062c1f34005800a002c05782d70436146437a89b486d7142c44142d7815e15441b5888f10e62204285888306de0b5c430436f8af60f7c0b6909110de0ee40ea886b066e1cb21b5c5510a32144c4be89ab06d6234c0b6895f0772534c817891886d7154416b40af815e1bd44d2421b8dea223a057c55107fe0ff41b583ef111e21cc2bf83df015e086c44183b50ad22194a69863106de336a1f7d2df0aa2147428983ef0afe0f7c10d83b5015e25fc4a5891f068a0fee3188938815f15fc05786ad09960fe621d850887df264405789ba86d715444bb82d711990b761ce855106d632c2005c00500160b742a883ff07fa0fbc817891907f226ac2b485ef103a1e2c1b794d287f315440ad884311a50fbe00582dd0a160fbc871894b1cc220a43ce88d911f50fbe00582dd0a2e15440ad83ef0ada23321f7c3e107f20ffc1fd83fd07de232487188c11cc220743c58db91b6611c422142dd85ba10a40ad842b0ada1bd4463442b82b615441ff83fd0dea25f4463902f21c60654489893b0f160e9c33d881d0db510a616e898107a71594a3990b52492031c092836982be00ba16ec46b0dea26ec28589b48017436c71b81b126920df400589811226253c4bf88450ad2009a005c55100160b5e2b683ee8017002c0ad842911b9002e00580f58ad2266a005c1350aa2002c07a841510aa144442340f583620e541ff83fd097e1b542c1836f0be5002e1fc83ff07fa36cc27a878b124d00161b4899b0a16144c2b5902f07a6001424b84931076009c43240059336144c2858511085640bc2a883f9077e03d46d98005082a0b5c43a400587f236cc7038d9f07f636e41df800b000a262c48c894708de11c40ee8fcf17fe370c3f88d1485af40bc1fc8db31c0e367c09a84151af224fc16b82dd107903d62b5855101e90f4e2a8856b13360f4c289846d10c238dc41f8467118d125e85a924512fa04d44394493818e03340f043d387960f4a236c8d70a16234a235c97f0a1625f2233c39d077e15ac22dc5510da90da61b4856b0aa20ffc1fe8467036250741ca867302b6116c36d446786d226540ad846686230cdc1884467a1c6119a22dc45b1039119e2b5855108ce2074730894288cf0ffc1fe845b8f160654466444387f20ffc1b781951182231c730867b10461ef4270811103220cd4396436990f6) (ReplayFast.packedGroup 6 0x3fc678808917f102fe1ba9072817b02f4327880903f902f6379806380c60f8407e406399fe018c6708a530aa20e7425f94f7175d018e0318ce114a615441ce84bf017d018e07c80bd041e294c670806328e608aa031c20f087a018c1dc81591995018e1ce806317fe0fa431586730f2a1ce45a993411aaa04442e740bd99fe3384529858d19c2294c1ce80f9085a056405e83e904561e54871844f0b4502f61dd80bc885b1be42168ce101f2056481786e114a6175459288ad167a2cc487c83bb097e1e5c3cc8bff00c6198c38785c10c5a171221ec3b526b510b637c8ce101f2497421e842d16a516361ce858d07d21e4c81f8baf12b232022eac5d5077632022eac39d17fe018c9a083e90ce618ac08887950e7235542e7c0b709ba51a467c45c58b1e19042f3865e885b171421683b902b231aa216c39d00c60fa4315842d0f29171687c83bb0f2a018c315842c8b870d8421f45b5a3061fe22d9c0af216916b626b82c889270ebc159930281fb03f42498ce08a5b0ab44c3449381f2294c2498009196a1bd4685852d18a24a543188b5d1c6e0ebc682867b180a52340ee8f5726963d4a296c361079e0eb41569303120a2eec1448b5c892703e4529852d092616b4115448b8916165a2d6c52d1c6e1bd487194c1097e15442c187d50b4741142f78c4b1cc2308a249ca5301f214b41158493216914b62a88361079e0eb41569303120a1bd4a60852d0a9b207c3ea85b08a5b2bec26f8b5e89c302dc088867328d1102e3a18e6086df1ce481c436d8ada2eba07ecce101fa294c37a836d06de0f2c2058551101212fc781440ba7ae322a1b9cebb096508de11b85a281fb03f467f422f8c56516207ec55101f205f452983610dea193c40484bf06e63eac3ea84c30e724114220822f01fa240c82f939d022213742e081910816055c9338f96845f1544817822e81fb03f45af425f84b2097c1c944d78b4a16ac25ac64d26d10dbe26b8bba86db342c25a8bbc81fb2d7403a8b2481f32b7c1b68255016203f43798c4514a616cc14087930b861e5439c92a316a63404822903b175e18c42a6863b0c7e14b42b980f91bb626648988de30cc632a435086790b5d03f6058836d0b5a095452986f3188a03f427087950e724a8c5a940fd8af2066c0e987cb152a0354071836f0f321cac3ca904501fa02dc224854d8c6233e42aa947081fb03f425b923486df0faca4f854c86db02c412a85ad0de60dbc1b685b48b8740ec6809337175d16d61ce852b8b660fa43c98d011bfe2eba1b6d02f16a6066c1b644e187d6527c295436d8ab251b41b683bf039232da1b6c55928da0e741f487950e724f9c67c836d000213821b7c0b104aa1bcc817839d06de18e42e285b50b8640845ca8cd5151a4cda2e2c255016216b437985bd073a0fa43ca873907b640bc5a993e70b7a0e741f48795208a417c3398739120604442bc855d19f20db400094b105f90dbe12a80b10de616f41ce836f07d2170e29687928b6b2d7c2da8afa86df02c412a86f306de16f61df83b919a90dbe2d68255205e08e41ce836f07d116de2e0867d100a16821b7c795208a1ce41ed8b531aaa4f9c481905f273a044433980b719f218ac056841f23fa133c0e5836f055514b681f852d175d16d648d8b3c8b670efc1de8bbc8b5f1f242d0440f8abe103a2d6c25501621bcc404864f07c207f615b8f7a800b00140fe45a9800a1bea2d1c0050f19165e00285968b4300143dd4595800a1f7a2c9c0050e0d163e002919283cb08ec0f2458d877a0eec5c1452d9a024dd4665432f8aba0cba1b6c4c10629095667086f70161078e24086072451048e2ac90fe816333fc0588ade817f52bc68040bd877231aa058ca53097e02fc52980b101431544a6983fb014217bc318836d06920d14412876d0e1e095461f8661017a16fc0f185e50a3a048a058c52d016115361a28cb68a5b40bc622452b8692301a05fc0bf19c113b60e5945c816302c456f434f8faa1f749b89366816302fc2a88a53069e066c37c86cf0afe0f7c84880b116a6338427684fd28da32a227ed41520e205da058c0bf069e1be45a98ce1016213b452944e1a0e232a2058d25d07be15fc2a8819b270202c470a8019190232a41dd8c36817f33fc37a80be845713b45a940bf95be294c05f822b205e02fc529822b0aa234042b584e1010a12fc2c190b50fae02dc98244e1804e2f12115c4bf04560ab41d68b53103e1f54270422b84562c5c62984bf0ad6138428c831d0faa312c3158739208a4c5c6aa890320be308c05b81110ce60d7433340bf8dea02fa27cc0b728b113b694a8c4484fb12dc18a40bf95be294c05f827d205e12fc2a884ed16be32dc45584e089db15ac2c187d50e7200b4592931718b909f65298551045f08bc0528d00845f12fc13e422b804e15ac94a8b5e817f12fc2a880bf25be08ac817827c8457009c2b585191a0d02fe1ae83ab0aa22d4c05f84e10fa61f543eb903b0e7241146e787611aaa240c9ce82bf016e0444315927903b608ac6468bcd18d602144b283410ca608ba115c0d1180e33541a081f9010a08aa270c55106e7160c2b58d00817f0d741d580be84fb314c0168c14817f0ea40c98551017e15ac9aa8583182a2f143ea87d70f220f240428dcf0e563c0c07f82bb04fa0dca05fcc53180e4a8c05f873c869f)) (q (ReplayFast.packedGroup 6 0x20ba012c025006e2902012c05f03760b9c01241bb80be0c441fc4025897e154401b802509a206ec5cf851914f913462688b9c804b160402f86f90af61b3c38980248ccb120402684868ca30ec483d4037806e34aa2f0c2bf06a6058418282d19162443a01bc6cf05a2017c1ee94150af600dc353921b0d5a076434285810bc20d7ca0286cd0e32130c2e885cd0a624b422f0c68503d208e41d8863504ea40d406782990bae019c8fc94290d96178452544d382de059c2eb42ed93a6022c52442d19a56017c16882e782aa056c076815f06be0ec42eb81e7019e04dc332867e85a3017c356857b0d9e0ec417384cb06221a1c03391fd0fa204bc16842e7806e1bfc02f86ad0af61b3c012c3b1033605b492e83df26d2009483982b7070e0ec4136827305ce0bb48e786cc88c30ee41dd8a1c88ab115428b846088371a2432840678996361a01bc067006e0fe602f868709960ec42c085e9276a47f43e88001025e1c4c37c857b0a1201e4168c2d1005e437c0cf8eae862315f40cd868709964ed48fe94dd0fa2000438d84e880cf017c01b858100ce1be41ed857d09961b3c92e941503960fe420d927480cf017c01b85810df205b42be819b09960ec4367815b0d5a49741ef93690a12180c012907323a20e1c83340378e021604817803700ce017c18884d30df11ade1df83b91731134e35382390c3e0e6c90d81d903d218d481a829307d2353c1dc8b9286231e5439c9045204e0c4435b82d709a50c463ca8739204e04442a990450d4e187c90d8bad03b24f9c21583108e0300dc033861f07361c0449783e917020ee45be81610e3b146453b470180ce1e5439c90270aa6187c01b8b7f175a0eec26e943e83030ee455640378302019c01b816d0e020e6c2a9871d097e0fa4a5783b9199d1c7628c85530f2a1ce4822902702b60c42380c46719f900de02f83b1033608e492e921b0e0203940718299006e40d4408826c83030604695465b897e23d20c0c15b0302196c28c90f91561196e87c8c7e8303497406a80670f2a1e6439c90450e56056c25f90270aa60c440c080fe86232b7426e943a80cf019c3e9903f205e0c448128af686231f743ce902f02da2ce46c68b0480cf154403384bf205e160c2b68af680cf40bc5a8851902b629aa02fd02f00ce279c02f8707205e019c51789e7281e2942033c31100ce017c817870716810c4681780670622337ca078b4086233264033c4bf00be40bc03383110cb6187ca078bad0e0f4ed454894548cb72bdc2b683970c9b0ef422d431180ce017c32685530cb605b40ad946d158a4ed433983108cb7154ca07946d02b62b72326c06700be40bc2a883970c9a1c1c5ab464d8afa066c35693690e3a2d4426593b50ac2142432d81d7085e193238ec67b0a320c44535841182b22ce2033c05f205e2cb42a9839b0c3e2e2c20880670e521f542c1856b195a497406a80ff07d20fac0c283b91576058464940678aa6019a383c56b077e1b5235bc4dd196110462a9879500cf1ce48229027287619cc26e93b5194d017e02f8a4100be2f54817805f00ce5344448438192f21f4a033d02f00be28bc4f394d113f205b451b83b9186e01860ad89d280bf12fc030858100ce132c00084c31b7e1be42bd86ad0a124a6c03c8fa72446486c35b8fab0de203b41c086531f523dd413485611fae104402f924089a72d6c30f8bb880c340bc03084bb1692327ca078cee89a3036c63940618b0240bc03384c30df21ab42bd80610e0e020c32387190a62150426884d302be192c2589161019e175a38cc50902be488a030c5810986052478c871900c11c1e2c084c30e0d1c6e24781968e33147428b8adc80cf16042be871900ce056c56640678b02130c81786f90d5a49749b480d52582056c25f81491f3a3c6403085170a3a114c55e806714d910b63ea87dd0f3a10b238bc71714b51c6626586f907f31ab41fc471793d6503c51a446194b600b45124455944200b4527444788aa1184223885888c33e7c2308e9a88ab3e447ca84551d311c560ce88848e271ab437c470b8c1a192a250c4a10a951c1e15b8f748baf175c064802e8a9315244f489d5022e28c2382c56d13f11c06367823910c51bfe49b94968df70ed41f646ed8ada524a375c2c90b4a471236bc9db0a32296a364c9d30d47146452846a1870e4992325c6350c6605c22ebc64b005d0dce97e8372895b130c25685d709611a4635d86c106091a0e00394408cff0adc13646678c2a185c0b8466187461b6a32dc6250c51194620e94dc8c970b447eb463f8a861422310c74d2582426201ec397007917760af85dc8b4703142d146138d22165a300c38121220b422fbc57d07b641340b281ca8be741147308cde8be307e418b45e9899615846b345e58c9e18a22eec155005d176e16883928bab40ec06845cf867633b22e2c01f0026052a2dec4c1082a120a127c769072e0eec119824f28dd168e065802e85d7133c175458d8ada1c4c4ac452ba12e0b22216c39d26e24dba174c3db047210f40a881cb03c20ba4826431b863620c2190c3a1034d08ae2ae858509820dda0bdc06b02f507f6026819081fb0ab411c83ad1a1e09b42ec92ed064103e631593dc817b018c37b80f900c602f43798ce1073a294c295855d073a15e41ed8159209a459c04685bd01aa12dc1f487990e56) (ReplayFast.packedGroup 6 0x26b2269c39b195d11e61de8ba8841b111410640e9877203a222ac2250f01074e0cc81d2885f0eec1df83bd170d09d619f827487e315b45ce436f8aa2534a173c3bb050109d61cd83e282d72b1419b8aba828b0e6489a40fd9446190c52b405d8aa2160a014c16b24450096012805d0b86009402e814f00520094265805d079e08e41d6843f205e1b1c07e91fd276a033c0a280010c6900a601486c881b3411406c412988f23a5202ec2750052009402e815b140e03b42c0836106de17a40948bd5098614ac18888c503d109d6014802500ba056c3588a070e0a03b41b085e506de15448178a2307e20b9c13a89c087e32f5422a41e983d20fd47ba42e78cce1a9c173436f82c24cba173c71722b2294401b89e684b3456451e40d9a5f60dba02ec029004a1bd402e84cb05ce0364273932f0d6a05b404a850901da134c297841504e2121206cc029004a1bd402e82e70c9e0964217861501b10b9e327858101462f542618fab1d3a0bcc229846908be3e747d38d531f25017601286f500520eb4a5a82e725d64cbc1f890e501da01746af43f1805219fa173c6d9004a0eb41fa83f109ce4cbc35a816d012a1b3407693d106560b9c2d2859908321a2c7be848487e3009437a864f005252d436c83f50c5240bc1f886ff21ca2674380826d0d7e199ca2887be8e0301ac07346ff9382199c353854902923c4c787821d1d091b660148a4a8cdb27040408f5c8bb719b42ed46b18dea009233fc64f1dee288a06cc6b10c19035e06c80d70b25185e16c8f3a8943440c66343698412243a094d455027204a41b4801d0bad11e6073912a887314bc8db43119ec652147c242e789a64cba139d3dd29b902d611d80b484e3013402484f084df2ecc06d8c8484333d3c1378ecf04323f92137c2231d7109b66e6826d043e5042136cf51042e3d9212cd3b50c5207b2028d29b0a1100a60128051029e00a41739489037201c48b041b9855a08e41d693011a1d00a6012805104b2038c21f857d03360f3c156814f04721bd41d683570d8209bc28481970072033c0148d0f04da425c138405180a203b4028815b261a1f9c028802507a206e41d683f7261a51841e8857d03360eb41ab835d032e41cc30080b3277236b413784a104e506e602881b900d203b4986815b013509fe01b86e683d33e9c7c2821f1ec506e601283f500a206e481786f50c9e03b4986815b02da4cbc31481e902f22a4c4e08f5d0c2e199c35381f283d3462c188910e82f305e474281831d2d01460dc805104ea009402881e9075a4bac75082591265014601286f50c9e18a40f481b9075a4bac997899d04fe3bac74a805d1eba0144353866684b326740124185a92206140c18e8683d306e40f4825904eb025c04c81550bad09660f48161265e00944ce83f107ea1bd41d6819102be09fc4e08f5d04b2098417b8d1f0d0507a601283f503720eb421c86b50cfe09d48f9809500da012402586cd15860cac2d28599060207a213ac0250dea26741d681b907ea10e433f827f0c9e1ad41f8922f28a201ac3f980e708f209d438586898c2a192a33fc4390d6a00944ce83f107ea06e437a864f04fe19fc2738095232212140b3816f00b2175a33fd451138218a43334439804a26743df843888f311dc23a84bf279510e69978025133a0fd40dc86f50b0209fc4e08f5d0d7e098c1308e8108f211cc9ee91eb0a1214bc5e4427f897e09fa0f4d4550d1506e60dc816103d10b262a2826e83d3009400081e903720eb415683cf08720d840ad814f0472450c6d583930cda19a4164866f8d9a18862ce85a50c3110e60b083cf055a08e40af8e92837300940f483cf055a053c11c86f5075a160405182e707ee4bac19a86c10d9610e426193b90372017414f88868373000425f8551298e43bc6df8e9d1f4e0e4c23482bb17c206e45b244398472066c2be826f0c421422173d0c3121e181421c843e83d307a433782e68ca744dc3a2452b9f0a3a7410e8f6285cf160426182e7014607a49dc80cf0192065c07642e783d20004012858107ea12fc26182e687f34f7428442e781463e146df8e9d05ce132c2b080ed261a15f4842819685cf22eca6682231e9d09fe2a883f90b1a2f2a0f4c1e902c24cbc01283610dea160413f86bf0cfe00cc26184bf1e023e147b18fab0626549213fc5810986009437a902f03d2056c1b08161265e193c25f8fab1e023e147b18fa704fe087c5808653298e0c720f4c581014614ac01286f50b020fd4173867f098600944ce80a31d02098425f8f011f0a3a747a78fab030a088c0f48a8a8cff45d43f142e7804a26741fa80a30b02130c7408261232212fc2a882e71f0a061474e466f82b603b231ac19d0ead14ae2618cbe842b0f3c1d690c3121e14ac84b909522920852295c3cf04723a4c861801f0a550fe65b5802d16c50b9e545858d14e509b613985d904d909be2a1866f072507a606d81bb8c862eca04ac5ff27a1017e15e81170db1016e234845d1db500de1d481ba804b00dc5208d2b004a017c353921b03b207a4342805b0c2e4dca02dc05f004a486c35381d90d0a07a435686cf07ba50543708239006e0ec412284fb0b020b9c2618f4f0c6a529c925826f01920a4c017805b006636fc7d68f630cc617d434d880d102a441c3af8041012a3c648f28f8485cf12ec66c41bba26e))) (q (q (ReplayFast.packedGroup 6 0x6c49978e94812b0064159809517ae061496c810b1e8d0616484924f1fc1025600c80d919320acc359864f0d8a02540c290e51ded061655d8581030a14742898149193e4ed405846b387a224120d8d0e51d422674359418181de3cac9b4401983021bd43c080d9003229041d887bb0362056c05e8569097e2d042a985830faa0d7c63e47bb82b60a0c05e478183021bd400c80d902b61e0405e47b9948230c43dbc4bf102d1ebe25c8cd88667154425f831d0b0618ac3ea833327b903e66aa939d016e03e23d2d2951549006600c86f503011c067f0870112110dc625c94f4803306042bf83df0d9e03640cd925d270202cc1b880bd00321e062b4836686e3066c6ba831e86cf29040138c30863f1ebc56542838a16337a0c0c0d90f4a06043c0828314ae0a0c1e8815b017a15a42a984bf063e142c67e431f86be35ac82e904d00fa0d9a141c15906fe056c05e850b050e034441987730c860f242b48a09147207e434b828306e20c7a3d6c50b14a11e063d280d919ca0604520837f8aa601d20c0c18121c6056c3c0828786b60f4409d86871ad6417494b87d12122027a0c0cb41026647d429783b306be06047fa837f050d1e963d280d90f5a2b2c3d68b410f6205043d7c51919bd1eb63d687af14d61ed4068882f208a40bc2f789c88f6b40bc551865b8c62196a3d7c3ab0b0229c496f87a10f5d1ece8178aa88f5b0eac3d6836b0f63144c05e47ad8f5a01cc4f347ad8f620eac3d647b1817a15a45ab902f1892009c52b47af86d602c23d6cb5706d71594924836b03651eae2a393ce8f4b154c3d287a90b021464289851d01621eac03a8a508f57154c03a842914911ea65e0802c8f4b2b8c52b92950cbe31220f2c68703c91e86289850b15cd1e5e2898511062a2b6a3c6c41f032d1e0ea698c428f032d4c2858b50847708ec7eb46a58d0e16ae267812f23f912d62b58c4888c3054492e815b0afe1b3c0cd8565089e215c079c0b30a9613542d285ab0d4a12d206cc0f301b2118433f85690f02286c2a8839d07ce144428584b7205e28b4518831513c51e0625f878121da0ee40ac8c5688c303cc06c8c5907761544a698c1e81b30d7c3c1815903021e34230879713c20e741f480d90f291e5e0c090f90f2a279c06cc3b107c20adc06c478d873a154433f856907c212fc36a837b0b060f9c1dc862b0faa2c7415b94ba8f0b0ee42a9839b0da91e0e3c1855102b21e14507846129a51e160ac8783097e056c05e856921da009c1dc8c0c8f070e741dd855129a6056c05e85690daa284a22cc6a922c908f618a8a4e83034cd406580c503c103ce22c89d308b212fc0798aab05ae2ad43c18a9b0cfe08f40c090ec8f071544a698027077215a4556816d017903ce079867f0f030eec25f90ec81e72a8c07982e68eff146463f445988b21dfc3c0865f141d1e062a8858129a611840b6870e8eff15441dd94d30a2619fc509445988b2197e289867e88b3116425f80a107c21604605865f0efe1c3a09bc353026d1dfe0a085191825197e15a858116163dd428c8c130cbe1c3e28980b08cbf1c1c26144598aa20e7425f94af01420f841dd90f907ce50fc87687990ace02f433f870f056a1474624814d0c72197c05e86ad07be05b43fd860f212200cc09484588eef1a1c96241378d5e04da3bacc6908523192323c56109cd0b861cf83c7048d00462bd921b0d5a191c033801084930af41cf879504921ddc17044278ac2109a124c7930f2a1e1c82282488ed7398433d811f21351cf68e8859921390b4e1d182d2859b0ef4128c55929a5091e119863104a20b341239330859f18aca0d42518ed60b3ca2582508443088439e821f04523af239ecfed043a3b9202dc77500b61cf23bac45708c6119476e4221a02e3b4c1108fe88ed33b8c2288ede8bcf01e40b944598bce198c22c912887b32de41ec8b8e8d3725048c5445988b21a6a0a2c39902891bc60ee8be487b307745b4430b877e51f211ac3d928b5074615f830a826f0f6488b94030de1049e0938137005d00161d482bd022619dc16d86790e060c5c11a8004839f073c0e887868ec3423c8ac475f8ade2b7a0f3c1e7005d05169958e2102891d76562869715bd1d5e530834314c91d461d489348373430c443948903711d3e82a93268e87193c782473da036117c771402187460082399c18b293d1cc62a894708c0b460c129423d8d5e4da46a78605057e066c1ec86cf04791ca62b587370e721d0481d87d510524cdc9cf858285f30be4392c23f005d128e1a984a28be30af42f841e58762066c1eb8353057e4c74458830303ca0be2377c57f07be1bbc92e40198476006470a4723a4d630a22f8c3c10be11c2e11f870a860b0e1c1bc83048be30d042f847218faa1ce46aa4719875e4baa1b3c0d506cd05be0688b2082cf15a4680413d87aa06641d98353044e0afc353816f229205c40b381df289204f40178303047e0be238ac56d004d1316262878a8e270e641cb8a1085030efc140470b87aa4542382c70512f21cda382d0270736245c0c1936e8dff1c5401746d98ad62eca250c56d0a3a1282364cae30d6f147467a426f84de295a050c4bf01411a0e25f8bd480bf0e8402f42f985f21a0a31fc53d0c7d1a861d886a086570cac87046b1877a1ada33fc0250179089e1ea82268bcb0ea465944e78752) (ReplayFast.packedGroup 6 0x1dc475092cd27f60c1a02ac2b10d8a080c15c83ab0b0201544a08e1524fe1eec03b8f5d0b4d015616583ef0572095c2fb899d01aa0a440f484190e1a3d7402a8179069a2f045368aa5116627520f4c2b90b02130c34181e90a560e92158c2cb07de080c15c83ab05621dc415c948700d6267407380d5052209b43864729a13e0aaa158c20305720eac16583ef0f021ca44a08e150f7a1eec072807905611eee0ea87ba8f7b160426186831f4e3e1474e822917e10ac6158841709090ac616583ef07b60eac9fb838705860ac415594330d991e062c086850e5225040f891910b4d1ca616583ef0572095c4ce80d505222704386c3a50e19080e2c0820305960fbc2c0915b0df11c96073888a874b2c14394878117850c463928e92834b0e942a981a483d30fd4156870d03d20c44966852a8f771f6c492470d8e1a29823dbc3ab07b60fda3d4c1d926d11dfe14f942d27811ca628c8a088e1b271c3c08a888daf08fc7eb459d897e295a12bc16504ae072ca2e8196892f16742cc86b887df00640588037092e1b5c37a87a90e1a1ca439b850b0efe0fbc6f181110aa2240c41c89c28e1b1ea42b4870d207e15443e98bc10b051ea64e28073150d1dfe4ea93d715cd1ca681f8dff27d2276a386d26b12b22732376cfe7060d188e31186368daf144c01b45918bde2dd224bc037016200642898acb0b22125c1dd85690bd3186c0de44978ad2297c2a88497073643e41f387950a2212dc822812114fd164696f850b15b9125e2858a8286df0dbc5524037806e02f213fc3a504660f1c0ca9075103a209441387870eda1cfc15d887f0b22069209bcb1b06e22d3a01bc0b1026e09fc24b90e30dea17a401b46a38aa220e44f48a5b142a190c1d4863112a100de2a886a30dae20e401b8a568daf20e452846a39072279a24bc49704fd163639481a4892f04dc05880190dea1604076864f0d46125c214868309863eac2c68f0101b653422c6c58d01f91a8e0a084978aa220e436b86a30f5109fe09b80b1003209fc24b465b8e1a17ba13fd0e30bd2009437a81bb0db22eb45b986ed13fe27741e4827e892f04dc05880190dea009432d87750ad6125c2148b730d0653d23bac9ff15fe4a545bd465b804a05043878497892e196ca4b470f950e14645dc46ed8db212fc9aa8af68b6b08cc2da85ee8ca70ea4329449794ea14645ba4137826e02f2142c581159e101c28e8496826f02c400c8137050a0eec2a888390cfe1544309d4d314250a162a8867f0509128e2f78aec850b0eeca698b72806f00dc99c41a18af61ab421484cb0eee019c28490df2202262209bc019173a00942b68366822b12e45d240d9897e27e206bc4bf14a102c662c803b8162006409b87bd16fe035c01d83ab0cfe03642858115094603d208ad44318d21a1c9ea851118c9036633f94430756142c06c877f16460afc33840d99c6e1dd463440d780762e1c871856d0aa219fc51484bf0b061f4c3db903f24d631ba01dc7c100760a142b685510e1e035c5078c13097e04ec2c183ef0bd2036405e40d78ada035c25b802706e2289418a8a20807700ec14240d78ada53d201dc7c90ada00dc38793371bb617b41e583a9034215444858a0f097e1ca431d85830dda53c46aa89030f6e18bc01d81150f76035c30947c994461f1e2b6811a8f832db45c3856b004e27c23dec6f5026d1eee6069295143904de695801901621eec5bf8c730cfe0ef41ce856d0aa2142c3de8d6b026e1f0436a8a1c8f830ef43dfc61b24d51ef636a8a248f7700645bf8c73077a1544a698c108eff2ca4a218b1c8eeb41a429a813303320d6c1d583cd057e1c9c12f858a8c03049c0c840b198b200643008ab10dea2dfc28c851d0a261dfc2b683ab0b0219fc058870f0f7a1dd407a84a30f7627823dec5190a3a339c3a28c7f0d0e158427393b5163d1ede3ea87d30756128c6ff8b288eff15b42c085130a3202c433f8141144a009c60946019562197c00c877f16fe1804289851d017a1ddc214811118e2303c58f81b1204d180630087050a322c8a3bfd2df0efd1c3e514802718311806557851918e904162688a1e81b31f4c3ea903b208a36ec83a8c0c8033036400c810518b231cc5118285050e05642a986f502b602f42b484bf0b061f4c81d850b191236ec6344285a1c62c820d8c741105217ba082c019020a286c25f8aab0c0231842b594f50cbe302a082c1050032180455885810f6e06c450780250e1d06c62a88a290bde0e9c40e882720761cfc14289e1034a144c0d881110eee294a142c3ab06d60a1405e8dbb14391ede3db865f0b02144c28e851901621eec3de842918f51ef694a8c128f772ca40528b0a8f6f0d7481787ba8c031bd408245ad89ce1f52142c16903a906c628c8a24820b006406c8c72812b190c0824019803228bc0d88095003203643db8c99075a05640a883df0afe424492e86cf03361bbc98683930bb616b2100c201050904260cd843d076a05440ac9091262218042ed81ad07264da48fb81088f6f00640398cac836300640d88a2e8f03154c3db41b18f0202540d8815b003202f42b48493097e06142a9935500ea309a3ddc2b30d651e0637a81b18032036464c4095803203640858094830b009c586410b8dea326204ac019012a19fc2898aba812b006406c8c99012a0d5c1598bd70d96)) (q (ReplayFast.packedGroup 6 0x90618182411a550c1643481c884830afc165802300aa00dc27d83ab0ce2142c120834b16290c0e14282cb00aa00ec1e3803700461bd4434850b09f607243df8c2c850b0b2c02a8037004621a427d828504810be601389dc8563485440e41a589722d2208ac56d05f2017405e87d30fba40fc3ce926b056202f4935856d022a069217cd2970d050156011886900a90b362a888428583438c01140558046438c02a42878fa640fc9358cbc850b142ca218c2c8483313c2858c52839330cc2858c3480ab072402a8a12834b1c8c61a40e981d227b202ac055039227e40d281c913cd06960e481a514a2194c34f8a56834b1bd4166802306be337c285851719b2069467041c9839215441208b130c3e0a1437a8c30850b15b425f85830fa61f5481f8739208a240c82f84dd0d3e313a120c71503910826245878a839301545b9802306be015494a81c9014a1dd20f1c6b107d1072657c850b0a2e02f457a81a58d4e1ab490d940503b1068e1818007024d068640991c50bfe121a0a7c7510fa9049e0ae80e5024d05062b686d881cb067c385405580aa0f6c011814106be0564101925d01c603940938307060a053c96686cd0d561ba44df82b90545053e0a0925d00460d7c07180e50c01050602a8d2a827b413411f900680ab008c0ac86f50046438c1ed83ab0336008c0ad805525760d6c2a88141027a008c143815b017a142c6644141804615440ad80bd0ad216742c187d5208a0e948228739004601541d5835b0b024e746e789031aaa417c31582c1022202dc33983071c5e12bc261819104ee038c7eb413d817a1a5c1e28d6f006612dc341913f0d7e1ae430481e31c5e09b202ac35b07560e1c11f8157024e068c0c8402380460b2c1f78581029e01540e48cc50a7e1be46a782930469015616583ef0046053c33f856901ea01548178551027a08240a08ac109c6273a0a0c5510ad213643df89cc827b29f44e28a7b0f0a297a07ac65f0045035e57f89ff26a62dea018c48d0ccd008e07a87b1004600c416583ef028204f42a880d7185615b408ac027146d035e450851901ad00c602a8a8100aa008c01892df0482015416583ef027a2dcc2f788290f3a2e748108b928063015454080230f62015437a814116e600c428c830e8063009c9c8402380461544018805515020454533884314c5045655182cd1595008e0188023022a06840d28b0f162e089e1de861b2979068602a81fb0e0a06842898c34834353d425b85130509045602a802303f60db2011c031004604540d081a5126e2c3a0d2c5ef10521e7446a8b40834301543828519034a30e40d08c32834b14642f788270e7e240c08881378eee337a08ac0230062045409b82d7161d04de2a883cb29a62d0208ac705034a14640888777083630ca011c055022a0d4c0d08af716e617bc4138bad0e7e008a08ac0550aa20452018c6f5006203d65518055150215b401389d280631ec417c803101ea14646278687276a310207ac35d075604dc15f83c301ea4fdc82286730d0e14642a88b1507521b6a09bc1370d0e4ed43bb8111034a147458841a58aa20ea42c641378aa204dc28c8b14826f14646168ce711421d243a2865529bd00c635382f90ada0b2c1f783cf0756106c09b82bf044e0f0c0b89149004e18c40188a0c826f15b42148687276a1ddc09b8111034a1cdc81f84a0885317bc40e903f19ce1464669441b929a03d21e1c6b5057e0d741d586852936446c2f042f980aa0be4a60836d86da144c5bb436da9ea0dc425b85190a262ed457d8315174d0be602a855106a604562b5811515da14645ba86870ac24ed4265875116e21f5425c8582822b15ac02a82f90d0e4ed408a94f486a701543ba42f98a322eb2168c75d0dc90ac646a8c2a853f2d6ca218b3a848314642898bb484130ef41e18ac083f715a41b641e9a2864fb20a1c56522ba07ea097c291041211b202ac2cb07de04bc0cd81c900aa1a1c0a1824103d21a940e541e98b0249740f4424185960fbc09780550d0e066c0e481430472074c2d581ca8287158420f8143218a25020b3c56b02cd04be02a92df025e0ae402a82cb07de0eac1ae94ab05a2072c92e82cb07de01542c0835d05a20be434383ab2956072c15883db285614ec70a817701a601dca2c9445070e1ca2097c0550d0e0b2c1f783db0b020a7c09783530b561f440e582f91c2a41340e980d30a7214ec120841b0c6e5162097c05505960fbc2c082d1025e058c214412f80aa0b442b0868705960fbc27e837903a6072c267812f0dd913f616583ef00aa160416894ab0853090c37c43a58bde2c6a17cc19b0afa10a4000871b1ae90b4634387d085630eac1ed819b057e05a4410830311620be214fc2cb07de0d743db42578a624c3a0e9c3db265104a6a4d93f680ab0b2c1f7858100aa05a40ea81290df215fc92e8d4f053e08d2094c353057e0f6c0cd83ab2292077c168882080ab0b2c1f780550d9e15fc37a925d03a61f2c06a825705621b2c3bf82b902521c32158c2cb07de0154101857f03a60b2c1f786cf0afe1f2c12b925d01aa1bd41ed877f05721c343808d3b11121914158872501350ac67ae866d24fe199c353894084af0f6c0cd802509f9080e34286810d761ea202ac2cb07de160410181e905720d7402a41e9855a1be202ac20305720eac15886c500aa) (q (ReplayFast.packedGroup 6 0x10542b68553060e09f42c143078ac206c63ea8739208a06c20a7c5830666053a047c2b1011e07ac2a9856101ae144405e86f5096a16b42c184bb1425029e05380d716e507ae06b808f056238dc58941b181f21d4206bc30701ae0ac40d8856d03d50c1e06b87150562023c71b89e68363035c0d887c701ae15b45ea94f48363023c1588e3716922c1425c830681af0ac406b81b103d615a438380bc83d709f4a7a41b1811e0ac471b81ea81af0d4c04782b11c6e029c1a581b106e2149c2b580d686970d6c4fb42f982ba00ba158c2b105f2310a158c2f9056215b42a7803b142612fc1a542b185620be61b380a705f2023c37a830f861e009a1b6c11b16a10d9e52882f985f2023c285836587a602f217cc2f90e2a00ec517940f13cd0be617c83538dea023a17cc03b014e023c1b38365281e0d4c17c436793ba503c4f9436595e2046c2b586f5172102960528baa86b72bd45d5856b02350d4e2b5856d0ee906160c289e28697160c11787d4865b16bc34e408f811e029c18dc3f106cd023e1ce831b011e15b4326408f811e0ac218dc08f142508be822822e859b12fc3b18c42845f307c7308c4283f733f433d8cac811f0b34053808f13f2066411781fb06361b3c2bd8bad224a35d420f848f0bb90c6e36c802683f7029c4fc81fb004d08be01d80a717163984414879d045d0c4624f84f0861b0f2c1e38c78861712dc18a87ae860f184432d43059cc22cea181c4c50ea1023e04783051862029c1f88302860b2d04047c08f060a187c1de85530c250c160538b73252a27e2047c08f03d50c0e08d8a40811f023c4f341a9833e06a216ccb890a222e32158c0a716e50aa61a18892847b0cdc23c422f91b22d9a0f5c0a715ed074e0ae8153005d072635d81d726d103be5958a2d26ae3072053c0910dea029c048857f07be03bc9a4816f20e5063e9ee90d281df03bc04881c900760edc1ef86cf03360cb456c40ef839203bc01d83b701220f7c2bf86cf014e16042b0819b02ae054419681a922920e4c2a0823f031e078420f84f50d7a07aca2c84ab008e52020e4c091014e00ec2c081c926d20edc1ef86cf03361cf48fb81d303df05648f341d387261eac8689458839302449b480a703ae071608a820e835315842a5848f084d0246048827e827b160c28884b704790246053844f012104e625f855306c902460ac81390aa6024405385610ad2160451b85b10faa1c848228751016e4e742a0822e8273024420840f1897e28ba048c0910aa60c342b480a7007616046958361027203c409e867305520acc99786c5121244fc866905e827b03c400c8d2b07a20e342c080a706c204e4048855309f6055c0f081c926060df40d48415252e04440c49359096e04f4a6241a98742154c2b0819b00761604261868303ea3d3c09e81a9038a02ac25686171f59072607882b28353413429c91fd29ba044420e81a9016e0ac209ec5530ad21cba078c581014e34ac1b0813907a20c3401d815702a207840e5823f0dae413405b85390a7a03c409e83f3062103c61e880a70122154c1868569033600ec8fe94dd0222105434180f126060e5439781a881e30fcc1c986eb27b1024605385810392074c590809107a20d841c68b57027236ec4178833208a1dcc07882d90ce607bc0f042d98aa21982078c0d501e107be2b08581209a14e427781ef083a0ac6a2c86231fad024618680911681074e2c080a71a560d8409c83db03920c3401d815103c2072c11f86d7209a14e40f7813d07e6074a0f7c03b29ba381c20a849f0d063d3c7d682d91f0904e600a80130272107c10381ef0986011c921413d87b6066c0a881e1039619a409e41158272107c27a40a7814e045414fc16f08c1045615880a7053e04542498cdf0aa20efc3c142b1822a33f214fc0a702df51cc0a884ed03c104ce1cb8c89026631a20b3c2e318cd029e0b3811502de056c05e8569022a0564053828502361e146164285804e2c52053d4d1142a029c51c416782b60a1408a829f02ce046c621429f822a2942142c11516a109fe0ad80bc848312fc520411582b60452102ccfd199207466dd90310079072601d8b2c82df1bd466f4133866e0c2a08ac50b017903c60788b1281230e5ca678b5702de20dc3ce83e506860cdc5814065863636ea02ac3a7012100ee2a880650596015401b801900760454099850b03a20b2c02a80370a2204cc01d811500ca0064011813b0d0e072494b8b9a83a32e7c0e4c3bb29a504ce08a80650596015401b80190076008c37a88690a162ee42c886310c860f241d38204822b01941658055006e006401188690a162dd2032c0230482503403281d10596008c120813300aa00dc27d8115059600dc01d83c729a6142c41c8a4280cb07441658055006e142c0118241026613ec01d8065022b1a1c6f1811480cb07240328a1483a30b2c01182410266015401d835f0dea53f405b81d10b6a0a12120c5510596015401d83c7004600dc120827f0a160a7c43494d316850a7e1658055006e00ec2b483c7056241d213fc6f5048209fc1658055006e142c166802310d2337a13fc2cb00aa00dc13f850b07560b2c01182bf0ce20154351803a84ff0b2c02a80370a160904011835f007621a41d5827f053d0906165805500760f1c01180370ad213ec12081bd207e1e4c37a87c30609) (ReplayFast.packedGroup 6 0x2eca01bc02d00a600dc2a880750a162e0201bc00b0a162ee2016c053005a27cc01180370a1627ec288889b082a27da016c00b297e014c4f889ff22b220bc822802d0cfe17bc4f7402d801652fc02989f113fe456441790450a1627ec2a883a3005a12dc25c812113ed01760058d2a80a7014c25f805d0ada1544253405d80ba03660058c8480bb260c029405580162d5a029ca230052190c3a4402994ae002e014800b0076008c02a800b007619fc2b480d900a6142c07284bf00b90396a688583096e1a0c4f3831514a1014e06c80290016008c02986cf00760f74a0a802b0cfe1f5407284bf11f2411439c802306be1b3c01d83dd282a00ac1d886e1115e230c57987311962373c813862b0c5e18b41c4811125d210ac0e185210066178c331832c81cb1f743ce87d3207e039493580e913b9039644b89f481b30b0400540538052002c01d802300a601561af8203041d014e3678029001600ec1ee9415004600ac37a867f0ad2154402a805317390156120858280a70a1c33f402b87620d4407281270b1605740f3400b801600ac029867f0a26002c55d802b001619fc078805521da0ee40ac8c9280ab01540058b8a80ab19fc2b4800b0aa200ac1c080f10b05014e0478367145e028460f4011a43619140cc86cf1aea123c008402b8016042a014c00b003200a407a802b171500a60058019005200ac0588215011e19fc2b483bb0aa20e7406c90ea8057002c05880290ada0eec2f440298dea002c00c8551173a002c05888390821002e014802b00aa002c37a802902fa014c92e83df033600ac16586cf021202f433f814d02da05941db829d05920e4c33481c50ac226820e2c3450aa214641fd8b148213144c0144053805600a402980558aa651b2029c02900560d1400585130cfe0fac3ca9045094615b418f402b8dea00a4015925d01aa154408485130cfe1ee2015c6f50052144c33f831a8053014c01580291782497406a8551038a08d440b80550ad219fc55142358056274a029c02b00a507161b5802b805200ac0e28553011e19fc2b4850b00aa29441a781c984fa1a0a0e2c1c902b2023c33f85510ad2002c4f384bf0b06071418241c9811e19fc2a883970ad2002c4f384bf0daa0f9c1dc8159163900ae37a802b021107160e481c480570e8c2a8812d011e19fc2b485810ac20c2c1bd802b0b0504b604782830cfd042637a800b1681014e0058a6a805300a4029867f011e0dbc1d340538052002c2b48053178204242a885690b061f743ce8397059610b43ab936e80a715a42a88397025a03642c187d50fba41143ce86db0dba00f4339862b046a0154047850b0016160457c805315e508d6047850b0b0227ec4fa8053822a014c0e9412d8ad215441cb83bd0daa15a42a8812d0016279a096c42d0b061a0c13e87ac8213297c4e280558aa212fc1a740298dea00a433f808f1542273c38a8a7c80531bd45ce83a30aa215a437a82e9148212fc2c1837b0fa61f54315903f24d62b2c1d18551208a1b6c33987390ac2002c37a8581011e045402981d300522cda029c1eb01564bda015c7d50c561ce4014c7510642150427c400ba05e00a42bf800b03321b3c096802b068a1464029851305b9014e0508c42805700a42bf81990d9e01542b1802b017a1ab42658d75029a18940298508805715a402a8029021240bc005812d0aa20e5c25f80270daa0f9c1dc8a9b00562a7a02ac029021240bc0968235017a053431c8aa30aa212fc02a42358ad2142c0138aa4825b40bc01481090afe002c0cc86cf13a60d14096823505bb02f42658d75091e0b7211ac0290212144c4e9412d8aa20fec121402b839216043578235081218e40ec841d025a18ac2e6865d0ffa1e7401586cc805300a40058397205e15441cf83a7068a0fac3ca90450db614742898673174a4ed405e439f811e002c2b6831f06df2f04457431f872e0d1423c4029805200940058551063e0e9c28c834507f62dd218fc551072e15b41de86d50aa2534c121c08f1392146450a4029817a002c285902f00520e9c4fd80a116e900a604786e3077a0dba005c1990d9e0f142bf83f10d5a05341218d75091e47ac005802884870f1437a8109063d04b60e4839f019a106c0968242883713dc94b854109864db2208c6f514810fc637a83c5017a04242898aca85d31bd4141410987be15fc16586cf011e0ba408443efa1b6023a1e9c4d114810f1637a902f06350f0e817808e8783142c52142dd833615ec3678d750f1a3f0c86981110ce60b720dcc239055a06e2002c3c100090eae0a8857f212249740cd86cf0dde4c341c985db09ae07ba1d3c08f1501083e99d820e874b008c4e5439f9f8651621cac06b02e506be8c792dd035d0d6e08b835a85cb0e7c0ee834705c90e1e2898a6a86d71bd4565436780762aea1adc11f15b90d4e1cb83fe869f0d3c2c142358afe08d210ac215003229e21a5c4b7062a4e12199c64319c90c8e1d087d527ea1f720d4c64318e5057e1cb932482ab1b3c2bd84cb02aa057c0d48426860b1f543ee90450f3a00f418240658d2e0192186c3a10ed5050e96f814284bf001c12f4307877a0c32158c3af06d508ee0588c5e81eb05f407a421585960fba01bc2cb006d07ae064823a83630ab410a40d789360c8a053c4b70362160a047c0a7011e07ac15880d71876))))) (q (q (q (ReplayFast.packedGroup 6 0x2b420a851d01dd01ce029802500aa002c058867e804b014c2b5800b005a00a40c2865f14c9002e02e8027005a00640478025075a0ab4005930300e60a2405282d880e700b402e808f075a0064156800b2606154401489e309be2bc2005c1210ad2017400c808f055a0eb42a8802d0052002c51a854d166901560168a2e804f00b400c80530ad6154404880731462015401384bf014e3082048c0530ad600b40148b2f030a142c33f4073805a146428581210cfe0e9408d8a9c80ab28c409c8c9a80a7002c656802d805a014c02a809100e602f433f85530ad603442b084e70faa07242c140d1a81e15ac01487a5262e1ce43ea80d080e7503c2b585130a222b740398ad48163144428985530ad600640588073027212fc0538ac880e715842a98072816313ec2a9856b0032160409c84bf080e029e2dc8582812301540168053281e15ac048867f017a503c2a980a7262e1ce43a087d51052160c9ce81c90c62090a053c9d513921c1c1b889d08123154c27d851313ae275418a8561082a029a02ac0530ad600b41d180e900aa19fc05e80290122146405880f10a3a009c58840f18aa24ed433984bf219a1b6a058c02905090246014802714c50156014838680a700b40058055281e014c04880bd02161c1c36440918aa6002c2b485130a221e843cb8adb0ac212dc20a814e80a700b402a802900161c5c4ed85130a3a02f43838a4e805b023c0168361016100b6016809100a604e42a981210a2215a409680a5097e160c3e9903b1bfe36ec5cd81591975014e0908511011e006407882ad075a4c0c14489f7014a014a078c2d701f2029451f4091805a0484288800b012233d4052c5610aa604842b4807281230484285810a80e710540538314805b023c00c802d0b8603a42a8809100e500b600c808f0b86002c0148b470aa204842b4802d0b061f743ce80a507d503a601489e681b3191c05e40b1887e0062052c34316110156014805480eb066c1ea8239075a343c1c980cf01920b140e58369005d01ce0148b40805b002c25f89ea805301cc0148467014900a603a8029005a03d4052856b0162144c33f80bd0562009c60d40b180ea00a401680f5024e28aa052c029005a03d40744075805200b407a807300ea144c33f8715183d01d601680f5005201cc03a856b004e40bc5b7407580162e4438a902f184d01ce014802d01ea28ba014c02907c20172014c05d005215ac005802d00e6154428c83a30a26147405e867f056201d405884bf0b061f5482286db0ce64ed40528b708163009c5ba4075805a144c33f83a30aa201cc014856b00ea37fc3e9881d0b061b6c36e84b701ee1a0a03ac56b004e01d2050c3471e9101d628c8c4280e700b428980bd0cfe00a428c8a51142615aca7a85ef0d06208ca2a93b50ef2044433982e5140d00a603a83a3005a14642a8800b02fa00a403982550cfe0ac405084bf0282160c3ea90450db619cc013800b276a2932050c00b061e313a039c00b0ad240bc084402d805a0f0c039856b205e009c5514073878602c2016c3c313a50066050856b01b201cc016801901e2154c98b87390faa14642c1834b18fd03c607880d900ba049c01640d980e6036455881218cfe023a072d29709850366090802d00ba0f442b480190b02036407284bf071a03c42a985830faa1ce48228321016e4beca2c40d980e60362090c07307862ac2078c073164103960398a2281b3142c63f40a180e60362048c56b077e2002039c0a100e60242068c36d0599024604880a1005a006409e80e501e215ac068882f106a41143c885510b0612dc0d283a302410396005864f012205f4050802d00320b2c0a480e5022e190c78e413d805a017404882b10a26294a048c0a100e600b400c83a30aa20284048813d038615ac0688a6b105e20d439c90450f220c84a6286db0dba160c05b81110875070e09e80a1005a0064068882f208a398456e413d812202841e4800b29a204f44f381c901fa3c0a09ec02d02b2023c33f802d027a4cbc00c83610a1628e49a78a08827b024409e80a10ad600b400c835306fe2d0209ec02d00320284520856b06a503e604783c10cfd0246050809107861ed2048c02d0122142c52883ef13a5024633f800b0122274a050c00b01f214640508513017a042c02a87070d6d028601680f90142049e15887b08213009c62440a1805203e400581090cfe33940508c488217002c67e41098a2603e6058802d0032154408482cb011e19fc2b4810b024e158402a83610392160c3ea8739208a17943a88ebb01f1049e016810b011e006433f850b0016300c1b0815919a64cbc9a7410b805a006408480750776042c1dd83a3011e19fc2b4845a8217023c33f85690aa20b2c005871713d60c8c09e410982120fbc0584109805a006400583c315ce142c7308ae910520ac43ce8ad305ce1eca078d3170baa1cda074c00b1959039628c8b508163002c571407580163392029c67f0a1627ea01bd0450e720ea46aa905f273a2fbc05c85c1091500b60168053006e19fc072856b00e6009c5b6403780a600dc2898a80806f03942b48037005a12fc029858107de154403a858301622bbc3ea831d0e72411431594c50642138482f40e580a6039201bc02d00a600dc33f808f01d201cc38e8b8081d300dc33f808f00a6002c38740e58016) (ReplayFast.packedGroup 6 0x3843798009017a0584358902f073a03bc0ca80e10de6002405e81610d6223543c98dff199e32b40fd8337049103be1f4822f0f2903868178009017a03bc0aa80e10016002405e815b176103c6070808e81df002405e815b205e002405e80ef014b04d405240ef801603845df8b8f187a2eda070c0f30183002ca3b8caa814b51cc92280c70bb9006600583d8801f002c6794009a1c6006437b800f003200240b786f319322e2c3998cac801f006437b800e80eb157c09a83112691003e00780190de6157c00484fb02de01d409a9349014a1b14363819100d602bc17584cf25aa13c424f82f51a6502968fe84f50a72127c2c44075803240bc004816f001e1bcc03a80a503a20efc6648c2b01631554a6940a580321bcc007800902de01d465e8dbb0be620ba03acce50d62333c19b80c100e9003e00c80b100320d640ac855f001213ec0cc902f28e6003c15c80a5228609ec0c8815d053642dc98c800101ed02961ac86f302ba03c4077837925ad003e00c9473205e003c1ac800902b2157c04684c1014a14ec0fa823f018e3f5c83b80d50572042407c810b14a2102c070410b93da0aa44f741098572290407cc189277103c61ac83d505420a9c84b90950e6a1a2c19886cc81071aa4163400f803202c41ac80190de6157c27d8199205e003c83b92d7026204941bc837d02ba00bc2478fd701aa03c40d782b904f6020c9dc80f78b0a08ac087866b0cde1352078c35902b20234260856703ea0ae4672948316d60aa45bd40efa8e602bc04f812503210296a3981d28107291c50c82a9141900660058cab0106006471b80ef0dea03c42b290b5249202dc08880a501ea18c416f40f58016334473086310c09029600583a317ca30040528c0881e3002c1d18c2f189a3154052c67b0aaa0292077c0090b860062041c019007b05740a985b2803303bc014800b00121be40b793c7205e00645cb8b79066e00f439680f10f262edc339877b026a13d48ca841d0a7213340ec80830d1a1f32077c029205e03d40a9835902ba02bc0ac924525ba03ba07ac571077a0344a1188d481e7002c414879d11aa311a078c3a307ca20f4294824881df002c5bc82b905522da205fc3bf0435006600583970ae208f46664009803200249a18c5900121bdc0049343003203bc2b780bf205e48d425b80f1089e15bc8ac8d6d105e18c411740f18792306c318882a817f02fc07780092686006407886df171503c69a18c9881df00243799343003232b205fc0092686006451740a59ece1b6a004c00b0032009c004805c812b002c0044027801632aa00cc027014a05641088019012a1bcc05f8135026631d204ac019014a009c10881590cf61bcc730881d104640ec3bc80bf0222059c6318dbb18f10066052802702b213ec04a801901de02fc09a820481df006427d8027014a02540ac8e6128f6207481d8bf3199d006681784fb004e029404a8211246a12dc07780bf026a33ac2b7801881df029401382110af214340468cd8817f157c2bc9077017e0fb2052c00b014a320a074c00b19f503460058c46814b009c05283e1053e1be2052c00b004e02b437c8e3702b2029401d8dbb105e4114a3b40a58016335c0528cd0815b002c37a8ce2814f002c666409582a20f7c92e86cf0abe15e40cc907327024d24079408f80162ec2013c08f004e0f8404a80a70de6436c15a80ad170e07440588b7c815b04d483b80b70de6436c87c8da91e221e4c3ca903b049e2fcc5bd40a7801604d41f083a305f62e1486d934916f20ad405b82330c6251340a282db1b06091a04ac08f16fe009c04780950de610bc1f083a3014e44d481782b50376193c713824716e5029e3c98795207641147308bf31771025600582fb176e19ec2aa947f1079023e01383a3011e1bcc1de83e90f2640fc6ff826f25f1023e0058c83011e009c05390db07c20ad409a9077016e0e8c04a86f3015902c609a800f20ed02b61de81951e220fa43c987951bfe093c50c40a78ae20e8c54b805c811f0e8c013808f012a0ef41f48795208a398463f408f9446023c0538a511cc2207481d8027077a15c4056872d032a45641708a18815b39844118779103a40ec33d855f0ae20ed40bf843d07da007400f811105c60be412c408f8016009c52c8a271cc2023c41440a780161bcc52a40758e5a2ee2039c00b00e9015600580db1905003e0a9800e804f01cc37b8c7300e61bdc01380730de601545d1402780e61bdc01380730de64f5c672402780e61bdc0398055004d01ce005807317422e1471b86f5176e2efc052ce610ade1d82039c00b00e631dc71b86f5190e323c730881d207636ec6368727205e0aca039c00b00e638dc6714073814a036c2b8902f00521bd403980a71cc101ce00580731a11029e1e3881d207e0702052c00b0746291451389fd1c6e15c437a8a5914ba19ec2aa92e122b102562b88a968123002c641408f8f3a057c50540758de230ba039c00b012a313202ec00b14a9015681782b50dc203b432781a907a63c2a029ca57097a33d201dc00b1a0500b667286f30053002c67140278de6291a011c077121d006661988fd18e9002e005803b00460064296805c804b24b403a400b80e6014c01280550ad6002c2a88027005a00a425f92950b060c7454e87d50c561ce482289031aaa417c08880b70ce6)) (q (ReplayFast.packedGroup 6 0x38402e80e30422086c37a836103f2088409081e70c864c247bd422183f2036c9eb8f0903a70ce40e9421b8dea086a09ac2890269086e02e821106aa03b402a829d0e8508460ac8961055a006407080e3265e084414e864f1ed207e4053421187a20eb41d541e784060ce41b08fda8203134c652943102023574331861d0d2a16da034c55f20ee0fb433a8069038d04e609c81d9073604d209cc397074204e202ac055011d017e39d805e83bb0a7c01340c5868e021406241dba1ce43ca0e5d0090caa402a0e2c095004d06ee19f8345047906cea0781c30b9e08fa011c24f0046086a0d6c4db054105fe0f1834302fd06a681f8d771501068e0d1846508c6112c77041a38ed211a4229901c830b099c1c941778aba49f20b4c16b231a2ada0b1c375284904f609e8f570b8e3d2a09ec5cb0b923e62098c3bd264504be0d4833318f104b6299923e824f15640c9879306061e5208dc39b077a11e40de83350e8a0c240c84101877e1d3a07dc6f3001d03d62ae91968143193c1798f7a807b18c40684035857e068c98e401981220ab402e80e101a2006404a803503c64a5409a800906c900d600c83f5012a046c0ee8f49067200d494a80f2806b00f401a81c8807b38dc01e80f5016e42d201ac01b07e60f3c0f1827d0c6242d43e78195016e094c37a87670eda071481f903b104a00d41e58573266e398431c822f024e45a40974035879608c49d082d3071500661e782ad02360fd41f986f50262025401a82030032028201ac17d02360fd4042812d014602541f982ad079e006c01a816d133a15f41468291059209b435f93b0806b05f47d980a3010a521c0b487a30136013401a826d0d7e1b1423f93a109ea12bc9c582ab01aa03ec1a3829f1e2503ee04a81f501f604d201ac19b05220a2c0808034825b05f41f98d191a2e3d74096829121fa26741fe4131810a06dc0988d17025904c60be8085036e04c409e809501463a847d981630d7e1b1423b847d276618fc49987a300d64e8401a84f501360a1c00a87490c7250020b1c17d014602540db826d05220a2c8f991a106560cc40b184751d060d1c0134163809a18fc1c9853f1af60fe209ec095036e05f42cf918b24ee05e2098c17d03321dc4096c17d1a323d7419590fc824f4d1c155411b87ea0ab407183f3291a046c95c8127249e4b7496d81db0c6204f40fa878f030a0c3433d8e8f023e08a47a141278c62057a08dc11b055a038c1f9812d265a372492792db000e057c0938220825b523492792db265a076c0968221206e04c2096d32d1b92001c093d44f051600d208dc2ad023618c40dd411b81c604b4156924f25b64cb40038221289e0a2c6e483f30069038e04a805c8197411c9ce40c59e263a5c039cea1257901c62cc86c280cb37ec69140238482173c11d401b8562084405e8009024a006c05e81630422008c053401b817a00240b18e1500360f4410893810afe00ea011c9070a1e03a496f80268037058c1e883af00ca10fc11c80730196031400d85a30396008a032c163017a002410883af00ca1dc41fa807101c60494053803b01c2241c34b8341010a009c76b8319092e1aec15d93f681c7084402e407182c602f4004925d00e2038c1468941003605da032c163017a00241e883af0d6601cc3b8806480e706cc0d6852f21210196359835d0d660cd40b180bd0012084437a86cb231e046c09280650226074c099808503ba3aa2032c073047a05bc03281f71f7501ce483814500e6428208dc12704b2079c483811a82c7058c0b485b2835b44440d6401b87a20ebc0cc82c12856043400d83930a6a4922160c3d1075e14bc29e8635249108061008095281e080a159c0a7024a0cec01342a988fa01342104183830609fa020c4dd0082442412442a78d7e00ca150c45d215e1e7a005c00b05f50a7e0058b58853b002c9f9428780160c9a081c00b02050a1600593c68507002c9dd427f80163c8a13ec00b150909660058a3a84ab002c60b424f80162aca124c00b0a3d091e00585228487002c2924241801631b211fc00b167d08f60058c96846b002c66b423380162eda117c00b15c9086e0058c86842b002c628420f80162bf2102c00b172d080e0058b8e8403002c4fe41fb80162b420fac00b1849079e0058a3283c7002c55f41d9801632720e9c00b197107260058ac6838b002c57541c3801629ba0ddc00b142d06960058b78830b002c626417f80162a620b7c00b17b9059e0058bce82bf002c5e3414f80162da20a2c00b17c905060058bea827b002c58c413980162d1209ac00b166504ce0058c088263002c583412d8016282a093c00b13b104960058ae08243002c5df411b80162972089c00b18a9043e1e5857308020e3a085c55f20d201d2084c575011903e62bc908b23b2093206ec6d10da605c2061c00b169902a62ac839d22663f242698d5d0f261e5433b86790c5a1dbc0e787391206044c08e82d50f0e02a4061871f0b521bf42ca80dd0c82080207bc00b17762efc5f98b8481e7002c5aa40e180162fea03ad02f00ea038461840ef801209fa070c009017a038403a8c99014a15d40468565232e12dc66f8cd90aaa19ec31892ff0c222fa2070c00b19c601d600480bd02b6002405e80e10abe465c03a8161073a1bcc0778b8b03c61e548228e61175901d6265807481df) (ReplayFast.packedGroup 6 0x4a5402e40cd84aa044c0b682150ade1be400d80f30ab24564071882f03ea1ce487f8159053501c6027815900e205fc37c40c78ade0efc819932680e3006c07980e900ba503c0e2404f809e038c03840af9d663d1c7dd82170d963afa038c01b009e01c481780af02820ae47b783630d8205b401980bd09fe3dcc03c81810df102be027824680e3006c03a404f81de15948b3902f009e04fc96f81d50aca01c43e792d7018e034c1568199092a130424f85790a96065c03c84d5034e1b2c094404fa05e006c2b2807107da1f3c96b80c704b60abc069804f0af206641b19235092a130424f916d0a9602bc0a584cb017a01e414481f9018101c681785790aca0dd48488071019a459a038c57906ea0ecc0e3837d205e15940cc9245020e03e491a84c102ca03ac8ae80b3053e35d40388efd057503ae1d9924506ea15e408380f92122071c075923509820de415685792122076c1294165803606e2078c0f102dd034e2af838506fa09341f640cd8abe15e406680af092a110c08381650f4e034a15dd2d5045d03e688a84e501f10ac6248805709d245aa156c06b0f461fcc83b4247803601741238124822f045c07942ab8aba487a154c0f52471094e129800f03b23e42150c31300650a7e05980ab09650116022841285133fbc0dd8ff084ef09dc76d81d9203109de00781bb1dbd081e2c3837683a745cc05041c98d7e01420d2c07922ee05e20c3d24f259a074c965415d83ae3a6a0a7c2771d3d030e014817f06b205740ac8153001603cc02e80e3017a4a541138203039206942b0814f0686030c1f5820705f21e542eb80b301560dcc2f2417f81c605fc079802900ba0fac3ca873912060a2408bc117038905160e28145010e045c0c341b38366071402e41b3836603a2061c05d0986030c7c2429b8dee049214cc49109d10a3657182898de60492119c1d903763b02117c233040a08ba143c37523d10a0e27f8f72828b0cec1a3814482530b0c340812884fb07e405e416f818205bc5ef833b17a505be8c6816e84ef081474c42678d96068a12cc04704f5094e74d81bb1d31093e0c68047283d034607080d0847b080c935823c8013002405e4247812a01d2121c4ff1d3507f611d805703f9086e10d8ec503b23ff210dc1cd03f63b0a108c211215a086a120c5751ae9026e04d805a80570f54015403b801600ea11fd3bf27cd018e031884f011d06760cf819d04ed08ee11d8f9f03763e5211dc1d7040a3e42119cffb03763ffa117c1d71ff108b600586f8845340440dd901484431104123421b88821032108c4410485003e22f800e841f1844007420588ba003a044c089001d080625e800e83f7119400741f98a2a003a0f6c50d001d0766229800e83af114400741cd8896003a0ddc445001d05ae212800e82d311a4007414388c6003a09fc01f028503e609f80f8806b0d4401a41558bfa07620a6c5d10551047e2ac875081e30d241a2833f17a103060b58169151d02b62af907700922062011c59f2315002e379800a8023115c007400b83f602b401184cb018203c42b08011134219cc0058023099615840fd80f1002226840eb921a8017002c0fc401181821bd4011857b00220802078c15500450306011857b0d5a132c2848067029a488c0cd9453099614243018067018207b4275862481834ed49114023815a03040a681fb0dea056c92e80f103f603040ad80ad02da06ec0a6925d1dea035435684fb0dc2052408f803307d63c3c7898f110f2607342fa86cb0d8e0a643b78f1b1e3e0a0c01185bb0cc618f42c740f182da06ec81786272915030605681fb0dea030481780f08403017407680551df240bc15a40c1827207241de80c107d107261078201046506ee0dd81c881831e5482280c083f71bcc07141f981e61564a1f4051899601420f3c51b001d078e0ce855d0a9615e48a14087810e003a0e5d0050396401432b8659201901ee305807b0aea433a0b9c06b210e43a40b940a181423dda02dc05b0912003a0eecf791eee19647ba41d988e60202069d04d05fa034c14d88a881a738544a080d28117022c007417f828205fc0fd41c983920cdc0f141d3892e4f820d1c4870346003a0d8c0791e55069e223800e81f715842ac83a90e7241143a881a7273a1504167402ba82a00aa050cf750cae3dea007c00f0dee336407d80a119e906be1a2857308f102861ce81d3001e15745f683e103622d24085902f0142265c0a181af057230eca3a8c9e83630efc1f4879320761e540e9819b000215640d881d9017a36ec5f98cc118f605648388ad528da327a0ecc739001e10046778dc502b62b520e9cba503a62d241f0800f02162fb42b98ad5073a0d2423c41d3974a070e1df839b07d237dc3c941b9856e103c15c41b1877e094461d40a1a05e1b841f082b50141040619f83bf073a25a4080416f868232420a0c14106920d1c0ec414182820d140b7411f83ba070c0f1811f045d04d681f81218f26233a04dc09b014601bc24040e180ba038c070821104361bd409a801907ea0ab4090820527ae08d2090c1b10406048419c934f0c8645c20d8c1f901b64f5c0e9938e826b1bd401d902f04361bd40f3821101c60f3c04780e104420d8409a822d0672385c0d88f0d0371088611f82890469079e10d86f5042201740f38205046a4f5c12041e78122))) (q (q (ReplayFast.packedGroup 6 0x290405f8a1280e701cc50341059d1a075c745402f891a123c0b88435005d036e031826f01b600a43998104822b0ae417882b6818b0bb450340ab83b205a480f40198156076400c40ab9d86075c763409f9d3e07647cf404980922d5a049cb530d2e2ce2007c14f02d2003c7ca407582d2057202bc0c504ed004601482b9056e17ec008805700ea02f40a0801d002a094a03ac0570d9600a42ff8075010a3d847c18217043a3d3474d806b1f8102165b3822717d101d627f82fe80af1b2c36280290572091415b82ff0b4a183c0cd815907b6057c0ad8115267602f402b81ef04be13fc0ad80bd02be0454129818903da2fdc01fccdf004208a40428fcb007e3ce2010c343067a3252008c6c50d9617fc07281650022015c279813b031200847ae80750402281a03acfad1f0a3a747ce80931e9d015e8b5814d00ae064200ac239093e17fc2fc849d22d64a9c00a801302c6500200ec039084603ec072808d003a132c13881410002027a00ec075003a062401c842304761b141a686bf00660584433818d02fa1774025813d199208340d98f8080eb0634000804d00ea027e07d85dd0a0a02aa03ac04d20b6053436640498c862c82022c12d02cd00e60358039031a05f403a80990092011404f8f391e6e46b41028f3c813f13ec04f81ad1f01027e7c391ad1f0501160c68075009202640b0804b007213ec0be80451026141c8d6809f024606dc13687090ea643dc26d8248836f048c7ca845503670a847af41239e36081478a409f813e3c941028f26813f3d2c0d68f50808b012c7a680491e2e00e40b0809f10ce3e442e58f61042e136c38487552156011204fc18d013207f203ac109013d00e601c8295024500e601c813301e900e63ad8f4d00721d6c0c68f82807305343ad8f9f029a03ec3ad804d031a13ec0be85bf044a0624a0f816108f608840b287c500721fbc03a8feb1e5e3efc88c91090441069e71780c9034d007600a801d013d067e7f88ec31fbe1d6480040ab81ca067c8424005815600120d3c2ab0009065e15480048303081c002417f8482001203dc07b000904260848004815b02b4002417382e600120bbc1e3000905be860800482cf495c002406980d2001207ac0f5000905960bb8004825b04b4002410f821e00120afc46b0009042e085800482970cbc0024145a60e0012046c08d0009050e6748004828321f4002413f952a001209ccbf5000904cea8080048253465c0024125a46a0012091d199000904768c48004822f46140024113a2ce0012083d0c7000903ee2ba800481f3156c00240f78aee0012079c579000903c6260800481df162400240eb8b0a0012074c55f000903962ae8004802300447ce81bb1f2500460e680111f21038e0e681d71f4d03462b98d0081871d7c16840c1a3520012059c0050aea0722053c9a70009025600285470722150c11540919c6a13fc723408f9cba13fc73840758bd6263a039c349148101c607880c080c71bcc002405d940627b43718a0080ab12140d3403d8d8e13ba01dc5bd000900a637b8005800a0172012c02504663fe2011cf47004624a2013c6cb29860096119800f1d85008e10b82231d65008675d82f700b5006e00a8013008e112200cc1691ffd001600c8125003603cc94a80d10009006e002807300361bd41b08905079e03b402a864f053a3c2a002c029012a009c1f086f900c6009405383e1045a006437c86e1051a002407980bd07360cdc1f18795208a1ce43c9877b0772064c82f939d252a240c6aa81cf0c5a02e408e86790cee0af41cd83b903261c0c3e680050d3208da00cc0190042018c37c4021809e00640be817f0df20066010803b00460064047809502fa045c78880250d35006637a801904f2008c01d81c501e6008405e81230e6e40ec3bd80f717e6009411a85f10265008e04a803b038a045c0798021017a05f40db802300321564453402380463c4201dc02102fa006c01d8174804308b4010802502fa006c0d984cb022e03cca04867327560512010c08f0042002c11683cd06ae00ec079811700e200641fb83ad007a2ff2038c1b704f2036c327829d20ad00ee0398718804300ec04a819502fa0f2c2b993d7014e01c404882b3004e0af43a28747207e1d243be87930c720c5c20181f7005200641e782a304620082039c6f7205e01ca031c0b300ba025403a8125001602f4014822704060e741a2800b00c502ce02e80950272030c079800b017a00a414283e90f261e5481f8739208a08f49728227175a240c82f81110ce6039407d40ab816602ac8634035876200ac01a86d303bd03868148d5481a705a40a18ec4819b3b1c0fd9002818b07ec0e680111db10216809814d201d01ce92a801880e3440c0534025804a1bd4012804f0185009637c835700e2006c079816d019a038409281e500ba02f40e2811702461cdc81d802500322fcc0628132804b1be4038801b019a0384092805d03ca071408b8357004a01cc09940258df20334038816d017a017400d80f301c204940f281c502461cdc81d811717fa18ac01283570ade456402e811702ce01ce04283471d7e01cc79940cd82b21be406680d300ba01c400d80f301c605b405e827900320d5c14d8117281219cc0fa805d02be07e40428347252e01cc75f40d38036034c07940cd8df2006c07980cd01a7) (ReplayFast.packedGroup 6 0x38bc12e85df24c6003475d800700564ca400185df24c60014078800b004202140d1402187ba0e0c00180071d7638bc015800d03d60b2c02c800502fa002c23e88e50bba0a9405e80df06be067c01181031fee08747f1400d800a000c07280f1022600340d3908080271854009400d800a03c40018e2f001a002c34481a2801b039400280f10226000c04b93eb216e12c46888084800b000c00580051f7a003402a85d324661864013801100a900160018005001b3aec09d92a6800b000c00580050042003402a85d32466186400882a48043002c00180c100aa0036025818d0312507a002c029056e021401240038016000c006801d031a062405e802100da17fc8908005248e186477e804728ae1afc0c7802903da00cc27f8ca719be0d0c7c14005801a000c010886702b201b489080290132001401782b902a6175a017c08500190086006802101090016002904280430034001800b005e03c401080111df9008607880c1006200a415b82b90472091400e80bd031206343078039210609ec12c8651031e1b14010803f1f0100861a681590052008466f403f82b206240c68029037607b401f403981e2030401482b9031204541278162806300a415c849f093a11340b18114805f014c01482b9008a09a4096816e80473b0c27f8eca801b000c00680230cce092c017800b0d7e03d40b280bc805f00a415b82b9052618a2011c0030016003402b85d10c3217fc36580a904310036001800b01e2094c36580f10ba218642ff80110045000e0058003001a068c24f8054801b000c01480e5008e06340c4806b049e03c40ce808d022614f49f58085056e0ae413285d7021a43f41364003801600340c6826d00160034042802f001603c42408417001a067404b86650052007405e818d056e0ae4145828f0522175c05f80030c1200e41128091006100e600e80bd011e00c60868185028500be005800d03120634071823a801b068c078820f02fa464474f8f9f0d82040c055400b80160034017803100721d6c02d860b1985016e014800b0072105c3ad802f0062003407880bf00ca03d49074039801600bc078812d020d00c62378031020d00be0058039001a00bc014805a80cb0ae47dd405b8572023403d912a807300a4005802f001a0ae401c807b011900e68d6801e805f002c01780390bfa192c0504039805e003400580f10846016c03787f3031a00e4907890904d210e4046405b805e002c078805a805f1d6c006800b08de039407880cf0192105c24c802f241e330a017c0fb28be10c406e86fe801b00bc03394e5001601943ad800d1d2902fe07281710c9653aa033c02f001601943ad800d01e2050c6888e94805f002c032802f01e2019c219805b031a039a050c0f10089019e00580f1008603940b885d9017d010e072804280cb03c407285fd08de174c0b88043891a408c135816e805f002c078842300ca01bc238804b01ce00e4867859903e200bc0214065801603c402d800d082e10647f092632666050a017c26304c2045a009c1710c5207c2005d2d50026002c0a2813d00b5004e0058437028e004a00fc6cb0045004e005914d0089002e6a9800b00f2488a005c00b0026007c96a874d0eb637ac753849f093a124407280fb0fca0fd4925837d0a06152a00fc0130922001c09985df00b207c431481710c0e4b5407d817f00ce477a009c0f525a9002e3ad800b093a0282005c00b03961d6c3a68fe1002604cc02c92a909524b1496a40138eb61d347dd400b8026166c91b860300161922009d2230026007c91b80fb0e9a1d6c4208421005e01946ba40a181a6033202bc48300ad02160a684b702ce053c04280130132028487a822e829f0134042c18d02ce06240aa818d0312507c00e814d096e02120a6c167031205340a7818d02ce06240a6817d02c105360a6847b1ee905360b3801d247205320b3c167003a02f20b3c4fb244e1afc0b2c2830065014e23e80528087016c240818d0846062401c80431e663cd410f920f1e59010e02d818d031205f40b0805b090205f40b28ffb0086136c1084165884600e40c1821f241e3f720b0cfef1fe609fc799415d81ca03ba0a7c14f1e2105567888f6f029f3ddc0c18f70827704ec07c835f1ad6226c82e847b01dd05367b981d71eed027e03a809e8277226c09d835f01c5031604380c480d34cf4034409da9d2027400f8172827b04f40a3c1450d96094c3a681551eb9051600e80a2827b08ec0078423024700e405140e383220134a0f40bf887203ba054c1cd03f63b3475b82171d59028602d823b084600e2042c189031a01ac0d580bd025a0594031847108fa039420b8415011a044c29e80a102f604340bb80851d76061c0548033017e0bbc327906f052e0a0a042c029017a018c04280330d9a02fc17790970c9e2c9c3458301028e0ae414340bf8cae13fc7cf4085805202f4109826d010902a60318ebb030e0ec434840a1811a105420b818d00d611f40a9853d0052013405480e50226018c01480ed22c20f540a180bf005618cc0da86cd0d1614dc84b919b014102fe15c81d28153175c15c80a122e60772029c04d01ca04a401480bd032e448c0298f9d01c613fc15340538012039408981450402014c4fc8a4113ce15bc0ca83cb0736510c1ff8a37144602fc1228035145e281c1a180a8817f)) (q (ReplayFast.packedGroup 6 0x33f2000c00301ca03bc000809f001e140c952400980c6295c0158001004e008c01281250012005c034802f801e4a6c1294025804a0f840158001077e009c0cd80231092279c1288a13005e274c4b78a2f006228dc83880a3056e031407e864f1d9100c613a81010f2a15bc06c402f804a05640ad813b146e294c0e88a2e8057000c08e8022804f008c012802714ae27e44f3810f044e294a013ca570046009401392df00560e644fc81af145d00ae817871313de06bc508402793a6002605280088047295c017902f0046295c013802b13f2279c2b9802514a2274c2ab801d023500be01283bf14a202c45094027804e00ae001808d03ce2942013c0610047008c52981ed14a100960148a408047000c046401b832600da009c01b002500862b880d0803f02546e040198052042a006c0f9024d000e014800301f6003400480f315ee000c07989f9000603cc5ce80fb017a159c1cd8019077e07fc06387930f2a1e6c349868f20761b9c31d8193000603ec05e80f30ace14bc29c8559006e047c3c484c71759006607b80f31766000e00f8019000603ec006800901e6159c9eb8c7316420e6c06d81be803f006407b800301fa1d2200cc0f701e6000c13780fb001a002432780ed0032012478240198006006407980f7060e159c13781350381006607b80f304de193c0768018800703dc001801f077a339200fc0f7000633940108567003d008607d800d001203dc5ab800381f6003400480bd0a7a0f2c0018a41288600843c9828100462c4c4f2802b13c610144ef40238006290409080218796159c90a400380060f2c2b39423293d007ea1188ce800703ec05e800d00122d040018cdf288632f494a940f186200d464c400381f602f4a218cbd08b2000c5f44019825e3c12006c01f001a008400c802301d6349c00a402381f614bc29c8d3f00790066010800d003e03ec2978539003248e469f847504e2026a00cc01f003203ec07981a48043007c07d85fd00f2433a006c021003e03ec079800d219604ac2f3400d8042006407d80f30b3e0ca4887800d02f10086010801f01f601e486785a50b321a2a010c0fb01e6008c01085c522ed008629786fb003e006407d80bd01e614e40ba81e925aa020c0788003001a0ae40104023803e01ec00c80fb017a03cc0a4859f02ea07a403c81b125aa433c00685990c2a05e40f98325198603ac08a8021997e017200fc01f01e6008407d859f0032443c075802304ce05e2011c0fb01e60032010c0fb01e6003407581a301f603cc0f481750a721afc81786c5058e0ae40018cbf140d007e07d801f04fa006200fc0f301f614e401d8e4928a5006607d80bd15960e7407b8ae3077e03cc0d4891c802f03cc0054015a3720054365809e802b4b5407a842302461b2c007874d0052124403c922301f6140c0c083831a8604546d54013802e011c056400b8332127c252924507660a6406b400782fa028a001c0070016005407881a300ae174401480e50c2a000c00980bf0d7e1b2c0948f5d006602f49e282828027068c02b82b91c5e007a001c0150006042405e4003801600a400a800701e2068c02b86cb0cce10641098077275e234400182b900463d1c1118f6e80070054078800700ee068400581a30c2a4f4400186670c52004c77a8cbe8007008400189d30032295a010c14b002900660148a41000e002c00a803b14a201cc11f89e7027227e40c5928a802b00a400180250032018c00a89d3148201cc52b89e7077e329452880b304f9005600c80070d7e183c01280290006002c044802f051a00c401380210016001c00c86bf000600a4012860f011200bc1468031014e1514013814101f613ec000813d0ba204cc158916b0c3217fc05782b7057208e412280150ca205b4345807106c63b5475580411d1100c610080bd0ebe3a6c0b58acb14d621dc1cd819301960384317862d0ab2031c0ff80b90d1e14041048792805f09f4044800700321afc00580270042002c00380190d7e029c2a1814101f600a40018d17027a1744158813322d618642ff80af056e0ae411c80150ca205b41b18178804f0394094849d0279008601080568033001c0058075005e02240058003000e00a401281a300aa127424f8019004e124469b8d351dc205fc05e81f909fe2b2c7e7828c805f000c4e980290002002c0018007004a068c02a849d093e006401384910116345c0bf827c80330ae400c402780aa068c099924b0762009c044820f1d3d009e0a48549041e04140ec8f40804b001c0058025005200c400c4025805e013c01480070006002c0728027016600c401c85ff004a05d42cf849f0922378c1b9801e804f00a40188007005e002c01380398c32174412940278bfe009c2ff8133003d00be014802f006340bc15c402f800e002c10d40218282029ca528256802703c4003800b0526082c3148171082e015a003c003000e039408980030026001c07a4013800600367508394800f03c405140038016000c00280f1000e12040218666800f001407880030016177c02c8ebb1c5e0ec400681eb002602fc01081a30312025c0ce87db0d2238bc75d83b1005e001c8378085052e43f4306402f80520adc04240218006177c7178005002603c430a80be802700140a58021000a03c400580030bbe498c04281a300b2193c00940218006) (q (ReplayFast.packedGroup 5 0x448a000c029001a00b400680170006003c006808d07360054000828d000e03940018009010a01f400a815b25aa0564010802900c603bc002823b03fa127c248815f03c20ad4a6780b507d2035438840058312005400886c501c6188477e824f069a09cc0028c02800f000c0ad92d50336008400f8191013e094c07282b101dd00060048003002a066c010801f02fa021c0138063000e3a5c0fc81e7067e02f40b6800100a2334a006c009000600740078021003e00a400692951862023400d80251596009c019802b004602f4051824280470504011402b800600a4046801525aa05b465e802b0ce64a6c366402b8ab200a4a04805f0222046409b8c98804f000c04686bf23fe000c07280ef011a066c04f823b092201342a585050139009600180090052023400a801b004205640ad8cbd02ae054405e92d51b761a5c41980330e561afc07f81fd01aa175a00dc00900fa021c565815902b632f405e92d50d2e0a9c04f400d80120e6c0ff8795077e064c3c9903b00421564013802502b602f42b78fcf1b761a3c37385ed0c76006c0068765098e3322013c00300120e6c0ff8795208a4e7482f85c10e72355405c80bb0ab21e6439583bf03261e4c0e7903b02da0f5c05e904d0ade3f3c34780d50dce17b407f863b0036165c03f87650992164a012c009000641149ce862b20be19cc39c890302224a8c1df802501862a8c0468647002a0d6c56e8abb069a50a49d28420804b000c0468903022200540518178803b002400186e1001e008400e839d293e02343cc80150e560094535808701fe0354826813f07ae193c0248b39067e3e2a012c15902b6024c06380bc8043000c25b815c803b00a45a0400f8052003c5a08021001e1ccc57b400f8012000c010800f005200945ce855907524a545b981ff293202343c987950ce6005481d8739120604440c8801d017a3f3c5f98dbb0d1a2dfc5c986cd006a23142f28b8a804b000c0048573032600a434f87490e8a40fc3a58739208a1e4c41a8ddb0d1a17b404680150c76233c4b985591aaa240c82f939d0172044433985c10cc6064436685a10916007491c8085002202044028765017a1794263867c8043018c00b800f1766000c0148ce5077a233c0988793011a044481f8015032206f400e8020802f018c5ab400f8052003c00b8a810e662b2a00bc003001202341008015001e00a40438017004a2e742ac83a9252a25bc1df89b116e62e2c0ff80e10c560ec43ca80b71b9e028c3508178804b00a413e81c3021e008e0f38cde802f003c0148af70e662d02007c003051a00a4046806317662d5c672827d119e04c43ca81190c8e) (ReplayFast.packedGroup 0 0x400180e901de0064010801f011a002c01780190026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32208 : (runProg 6 (evenMask 217) (s32208,get4 s32208 0) p32208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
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
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  intro h16 h24 h39 h44 h56 h62 h72 h75 h80 h84 h102 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s32208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R Z7658 u24 24),(R u1 Z3 1)⟩,⟨Z955,(R (R Z4786 u72 72) u84 84),Z955,Z955⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5398 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),Z6408,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z147,Z4095,Z147,Z147⟩,⟨(R Z1169 u24 24),(R (R Z4929 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z5560 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2976 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4294 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1354,(R Z5074 u84 84),Z1354,Z1354⟩,⟨Z2203,(R (R Z5827 u39 39) u103 103),Z2203,Z2203⟩,⟨Z3320,(R (R Z7074 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u44 Z580 44),Z4551,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1490 93),Z5228,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6184,Z2435,Z2435⟩,⟨Z3582,(R (R Z7434 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R Z4816 u72 72),Z999,Z999⟩,⟨Z1762,Z5436,Z1762,Z1762⟩,⟨(R u113 Z2708 113),(R Z6470 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4152,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1195,Z4955,Z1195,Z1195⟩,⟨(R u102 Z1964 102),Z5610,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z3023 u60 60),(R (R Z6788 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z481,Z4348,Z481,Z481⟩,⟨Z1388,(R (R Z5107 u39 39) u103 103),Z1388,Z1388⟩,⟨(R (R u44 Z2266 44) u60 60),Z5980,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3373,(R (R Z7200 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z671,(R (R Z4632 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1506 29),Z5263,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,(R (R Z7456 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3984 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4851 u39 39) u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z5472,Z1818,Z1818⟩,⟨(R u56 Z2794 56),Z6522,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z269 u38 38),Z4203,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1286 93),Z4991,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2067 102),(R (R Z5664 u39 39) u103 103),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6819 u24 24),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z504,(R (R Z4438 u39 39) u103 103),Z504,Z504⟩,⟨Z1421,(R (R Z5140 u39 39) u103 103),Z1421,Z1421⟩,⟨(R u109 Z2322 109),Z6020,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,Z7259,Z3458,Z3458⟩⟩,⟨⟨(R Z750 u11 11),Z4708,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u29 Z1564 29),(R Z5314 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3726,Z7495,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,(R Z4905 u84 84),Z1133,Z1133⟩,⟨Z1834,Z5520,Z1834,Z1834⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6586,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4256 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1329,(R (R Z5031 u39 39) u103 103),Z1329,Z1329⟩,⟨Z2161,(R (R Z5726 u39 39) u103 103),Z2161,Z2161⟩,⟨Z3211,Z6850,Z3211,Z3211⟩⟩,⟨⟨(R u75 Z548 75),Z4488,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u124 Z1458 124),Z5186,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6102,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3512,(R (R Z7414 u16 16) u80 80),Z3512,Z3512⟩⟩,⟨⟨Z906,(R Z4754 u72 72),Z906,Z906⟩,⟨Z1606,(R Z5353 u84 84),Z1606,Z1606⟩,⟨Z2574,Z6360,Z2574,Z2574⟩,⟨Z3767,(R Z7572 u24 24),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3849,(R Z7673 u24 24),(R u1 Z10 1)⟩,⟨Z979,(R (R Z4792 u72 72) u84 84),Z979,Z979⟩,⟨Z1712,(R Z5411 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2616 113),Z6428,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z160,Z4103,Z160,Z160⟩,⟨(R Z1173 u24 24),(R Z4937 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1870 u108 108),Z5571,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2992,Z6753,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),(R Z4312 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R Z5087 u84 84),Z1358,Z1358⟩,⟨(R Z2236 u108 108),Z5846,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3326,(R Z7107 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u75 Z593 75),Z4561,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u93 Z1494 93),Z5237,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6192,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3591,(R (R Z7439 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1009,(R Z4825 u72 72),Z1009,Z1009⟩,⟨(R Z1787 u39 39),Z5443,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2731,(R Z6480 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),Z4162,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1199,Z4965,Z1199,Z1199⟩,⟨(R u102 Z1969 102),(R (R Z5626 u39 39) u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z3029 124),(R Z6794 u24 24),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z489,(R (R Z4390 u39 39) u103 103),Z489,Z489⟩,⟨(R u75 Z1396 75),Z5114,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u45 Z2301 45),Z5988,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3393,Z7212,Z3393,Z3393⟩⟩,⟨⟨Z696,Z4650,Z696,Z696⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5272,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2514 113),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,(R (R Z7463 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4017 u39 39) u72 72) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1102,Z1102⟩,⟨Z1822,(R (R Z5487 u39 39) u103 103),Z1822,Z1822⟩,⟨(R (R Z2834 u103 103) u120 120),Z6534,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z283 102),Z4215,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1304,Z5002,Z1304,Z1304⟩,⟨(R u45 Z2096 45),(R (R Z5680 u39 39) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3093 124),(R Z6825 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z508,Z4446,Z508,Z508⟩,⟨Z1430,(R (R Z5149 u39 39) u103 103),Z1430,Z1430⟩,⟨(R u109 Z2326 109),Z6036,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,(R (R Z7400 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z830,(R Z4736 u72 72),Z830,Z830⟩,⟨(R u29 Z1568 29),(R Z5330 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3733,Z7512,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,Z4911,Z1137,Z1137⟩,⟨(R u44 Z1838 44),Z5525,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2928 113),Z6624,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4270 u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1336,Z5046,Z1336,Z1336⟩,⟨Z2180,Z5733,Z2180,Z2180⟩,⟨(R u128 Z3242 128),(R (R Z6932 u16 16) u80 80),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u75 Z555 75),Z4496,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u29 Z1471 29),(R Z5203 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),Z6116,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3528,(R (R Z7419 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z927,(R Z4761 u72 72),Z927,Z927⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5365 u39 39) u84 84) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2578 49),Z6368,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3793,Z7583,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3855,Z7694,(R u1 Z18 1)⟩,⟨(R Z985 u84 84),(R Z4800 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1736,(R (R Z5423 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u56 Z2647 56),Z6440,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z165,Z4124,Z165,Z165⟩,⟨Z1180,(R Z4942 u84 84),Z1180,Z1180⟩,⟨(R u102 Z1951 102),Z5587,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3012,(R (R Z6779 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨Z1365,Z5092,Z1365,Z1365⟩,⟨(R u44 Z2247 44),Z5962,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3337,(R (R (R Z7190 u16 16) u24 24) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4587,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),Z5246,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),Z6210,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3613,(R (R Z7444 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨Z1042,(R Z4831 u72 72),Z1042,Z1042⟩,⟨Z1800,(R (R Z5456 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6496,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4170,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4971 u39 39) u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u102 Z1974 102),Z5633,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u124 Z3033 124),Z6801,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z496,Z4402,Z496,Z496⟩,⟨(R u75 Z1406 75),Z5121,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u109 Z2314 109),Z5996,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3408,Z7224,Z3408,Z3408⟩⟩,⟨⟨(R Z720 u80 80),Z4656,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,(R (R Z7477 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z4876 u39 39) u72 72) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1826 44),Z5494,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6552,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z293 102),Z4226,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1315,Z5007,Z1315,Z1315⟩,⟨(R u109 Z2121 109),Z5688,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6833,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u75 Z539 75),Z4452,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨Z1442,(R (R Z5165 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6058,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3489,(R (R Z7405 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4741 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5340 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3756,Z7522,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4076,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1144,Z4920,Z1144,Z1144⟩,⟨Z1848,Z5532,Z1848,Z1848⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1345,Z5060,Z1345,Z1345⟩,⟨(R Z2184 u108 108),(R (R Z5762 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3263,(R (R Z6944 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u75 Z559 75),Z4515,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u29 Z1477 29),Z5212,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z6146,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3538,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3538,Z3538⟩⟩,⟨⟨(R Z932 u84 84),(R Z4770 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u128 Z1641 128),(R Z5376 u84 84),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2588 49),Z6388,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3800,(R Z7634 u24 24),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7733,(R u65 Z22 65)⟩,⟨Z992,(R Z4812 u72 72),Z992,Z992⟩,⟨(R u102 Z1751 102),Z5430,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6452 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z182,Z4134,Z182,Z182⟩,⟨Z1184,(R Z4947 u84 84),Z1184,Z1184⟩,⟨(R u102 Z1957 102),(R (R Z5600 u39 39) u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3019,(R (R Z6783 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z472,Z4343,Z472,Z472⟩,⟨(R Z1383 u11 11),Z5097,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u44 Z2255 44),(R (R Z5972 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3355,(R (R Z7194 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4625 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z5257,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z6220,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3617,(R (R Z7450 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R Z4842 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),Z5463,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2787,Z6512,Z2787,Z2787⟩⟩,⟨⟨Z249,Z4194,Z249,Z249⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4981,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2047 56),Z5646,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3051,Z6810,Z3051,Z3051⟩⟩,⟨⟨Z500,Z4426,Z500,Z500⟩,⟨Z1415,(R (R Z5130 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u109 Z2318 109),Z6012,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,Z7239,Z3452,Z3452⟩⟩,⟨⟨(R (R Z745 u11 11) u16 16),Z4690,(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,⟨(R u29 Z1554 29),Z5297,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3656,(R (R Z7486 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4032 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1122,(R Z4884 u72 72),Z1122,Z1122⟩,⟨Z1830,(R (R Z5513 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u56 Z2852 56),Z6564,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z305,Z4236,Z305,Z305⟩,⟨Z1322,Z5016,Z1322,Z1322⟩,⟨(R u44 Z2150 44),(R (R Z5709 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6839,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u75 Z544 75),(R (R Z4482 u39 39) u103 103),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u124 Z1449 124),Z5173,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6078,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3498,(R (R Z7409 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4746 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5345 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3762,Z7555,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R (R Z4090 u39 39) u103 103),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1148,Z4924,Z1148,Z1148⟩,⟨Z1856,Z5541,Z1856,Z1856⟩,⟨(R u62 Z2964 62),Z6692,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z366,(R Z4288 u84 84),Z366,Z366⟩,⟨Z1350,Z5066,Z1350,Z1350⟩,⟨(R Z2188 u108 108),(R (R Z5817 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨(R u75 Z563 75),(R (R Z4524 u39 39) u103 103),(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u93 Z1486 93),Z5217,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3566,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z941,(R (R (R Z4776 u39 39) u72 72) u103 103),Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6396,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3829,(R Z7643 u24 24),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3845,(R Z7661 u24 24),(R u1 Z4 1)⟩,⟨Z958,(R (R Z4788 u72 72) u84 84),Z958,Z958⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5402 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z6412,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z148,Z4099,Z148,Z148⟩,⟨(R Z1170 u24 24),Z4930,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z5561 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2986 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z406,(R Z4295 u84 84),Z406,Z406⟩,⟨Z1355,(R Z5076 u84 84),Z1355,Z1355⟩,⟨(R u75 Z2230 75),(R (R Z5831 u39 39) u103 103),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3321,(R (R Z7076 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u44 Z581 44),Z4552,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1491 93),Z5229,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6185 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3585,(R (R Z7435 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1003,Z1003⟩,⟨Z1765,Z5437,Z1765,Z1765⟩,⟨(R u113 Z2714 113),(R Z6472 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4158 u39 39) u103 103),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1196,(R (R Z4958 u39 39) u103 103),Z1196,Z1196⟩,⟨(R u102 Z1966 102),Z5611,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z3024 u60 60),(R (R Z6789 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z483,Z4350,Z483,Z483⟩,⟨Z1391,Z5108,Z1391,Z1391⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z5982 u24 24),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3375,Z7204,Z3375,Z3375⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4646 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5267,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2511 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,(R (R Z7457 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4002 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R Z4852 u72 72),Z1091,Z1091⟩,⟨Z1819,(R (R Z5481 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u56 Z2796 56),Z6524,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z270 u38 38),Z4205,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1287 93),Z4992,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5666,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3087 124),(R Z6820 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z505,(R (R Z4439 u39 39) u103 103),Z505,Z505⟩,⟨Z1424,Z5141,Z1424,Z1424⟩,⟨(R u109 Z2323 109),Z6022,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,Z7280,Z3460,Z3460⟩⟩,⟨⟨(R u75 Z767 75),(R Z4733 u72 72),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u29 Z1565 29),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),(R (R Z6325 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3729,Z7496,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1134,Z4906,Z1134,Z1134⟩,⟨(R u44 Z1835 44),Z5521,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2895 49),Z6588,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,(R Z4258 u84 84),Z340,Z340⟩,⟨Z1330,(R (R Z5035 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2170,(R (R Z5727 u39 39) u103 103),Z2170,Z2170⟩,⟨(R (R Z3233 u61 61) u64 64),Z6857,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u75 Z550 75),Z4490,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R Z1460 u84 84),(R Z5194 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2362 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3517,(R (R Z7415 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z907,(R Z4755 u72 72),Z907,Z907⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5355 u39 39) u84 84) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2575,Z6362,Z2575,Z2575⟩,⟨Z3769,(R Z7576 u24 24),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3850,(R Z7674 u24 24),(R u1 Z11 1)⟩,⟨Z980,(R (R Z4794 u72 72) u84 84),Z980,Z980⟩,⟨(R Z1733 u38 38),Z5418,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z161,Z4104,Z161,Z161⟩,⟨Z1175,(R Z4938 u84 84),Z1175,Z1175⟩,⟨(R (R Z1894 u38 38) u39 39),Z5572,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2997 u126 126),Z6755,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4313,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z5088,Z1359,Z1359⟩,⟨(R u44 Z2243 44),Z5856,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3328,(R Z7114 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u75 Z594 75),Z4563,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u93 Z1495 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),Z6196,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3594,(R (R Z7440 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1010 u24 24),(R Z4827 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1788 u39 39),(R (R Z5446 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2734,(R Z6484 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z4164,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,Z4966,Z1200,Z1200⟩,⟨(R u102 Z1971 102),(R (R Z5627 u39 39) u103 103),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u124 Z3030 124),Z6795,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z491,(R (R Z4391 u39 39) u103 103),Z491,Z491⟩,⟨(R u75 Z1400 75),Z5117,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u45 Z2305 45),Z5990,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3395,Z7213,Z3395,Z3395⟩⟩,⟨⟨Z714,Z4651,Z714,Z714⟩,⟨(R u93 Z1527 93),Z5276,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,(R (R Z7464 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4018 u39 39) u72 72) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z4861 u72 72),Z1105,Z1105⟩,⟨(R u44 Z1823 44),Z5488,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2835 u120 120),Z6536,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z290,(R (R Z4222 u39 39) u103 103),Z290,Z290⟩,⟨Z1307,(R (R Z5004 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z6827 u24 24),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z509,Z4447,Z509,Z509⟩,⟨(R Z1437 u60 60),Z5150,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2328 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,(R (R Z7401 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4738 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2532 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3735,Z7513,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4071,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1140,(R (R Z4913 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1841,Z5526,Z1841,Z1841⟩,⟨(R u113 Z2933 113),Z6656,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4274 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1341,Z5050,Z1341,Z1341⟩,⟨Z2181,Z5737,Z2181,Z2181⟩,⟨(R u128 Z3243 128),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u75 Z556 75),Z4510,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u29 Z1473 29),(R Z5207 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),Z6126,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3530,(R (R Z7420 u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z929,(R Z4767 u72 72),Z929,Z929⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5368 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),Z6378,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3794,Z7599,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3856,Z7699,(R u65 Z19 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4805 u39 39) u72 72) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1737 u38 38),Z5424,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2652 u60 60),Z6444,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z166,(R Z4128 u84 84),Z166,Z166⟩,⟨Z1181,(R (R (R Z4944 u39 39) u84 84) u103 103),Z1181,Z1181⟩,⟨(R u102 Z1953 102),(R (R Z5590 u39 39) u103 103),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z3016,(R (R Z6780 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z465,Z4327,Z465,Z465⟩,⟨Z1369,(R (R Z5094 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u44 Z2249 44),Z5964,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3339,(R (R Z7191 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4622 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2497 49),Z6212,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3614,(R (R Z7445 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),(R Z4833 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1801,Z5457,Z1801,Z1801⟩,⟨(R u102 Z2770 102),Z6498,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z233 65),Z4172,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4974,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u102 Z1975 102),Z5637,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z3034 124),(R Z6806 u24 24),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z497,Z4404,Z497,Z497⟩,⟨Z1408,Z5122,Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z6000,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,(R Z7227 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R Z721 u80 80),Z4670,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2519 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3647,(R (R Z7479 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4026 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z4877 u39 39) u72 72) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1827 44),Z5498,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2841 56),Z6554,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4227,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1316,Z5011,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z5692,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6834,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u75 Z541 75),Z4466,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u124 Z1443 124),(R (R Z5166 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2333 45),Z6062,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3493,(R (R Z7406 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4743 u39 39) u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5341 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3758,Z7525,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1145,(R Z4921 u84 84),Z1145,Z1145⟩,⟨Z1850,(R (R Z5534 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2946,Z6676,Z2946,Z2946⟩⟩,⟨⟨Z354,(R (R (R Z4283 u39 39) u84 84) u103 103),Z354,Z354⟩,⟨Z1347,Z5061,Z1347,Z1347⟩,⟨(R Z2185 u108 108),(R (R Z5763 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6955,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u75 Z560 75),(R (R Z4521 u39 39) u103 103),(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5214 u39 39) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2398 45),Z6154,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3540,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R Z933 u84 84),(R Z4771 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u128 Z1647 128),(R Z5377 u84 84),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u49 Z2589 49),Z6390,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3823,(R Z7637 u24 24),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7742,(R u65 Z23 65)⟩,⟨Z993,(R Z4813 u72 72),Z993,Z993⟩,⟨Z1753,Z5432,Z1753,Z1753⟩,⟨Z2681,(R Z6456 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4140,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1186,Z4952,Z1186,Z1186⟩,⟨(R u102 Z1961 102),Z5601,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z3020 u60 60),(R (R Z6784 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z475,Z4344,Z475,Z475⟩,⟨(R Z1384 u11 11),Z5101,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R u44 Z2257 44),Z5974,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3357,(R (R Z7196 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4627 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5258,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),Z6224,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3618,(R (R Z7451 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3975 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R Z4844 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),(R (R Z5465 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2789 56),Z6516,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z258,Z4196,Z258,Z258⟩,⟨Z1254,(R (R Z4983 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2048,Z5653,Z2048,Z2048⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6812,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z501,Z4427,Z501,Z501⟩,⟨Z1416,Z5131,Z1416,Z1416⟩,⟨(R u109 Z2319 109),Z6014,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,Z7240,Z3454,Z3454⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4691,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u29 Z1555 29),Z5298,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3668,(R Z7489 u24 24),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,(R Z4046 u72 72),Z88,Z88⟩,⟨Z1124,(R Z4888 u72 72),Z1124,Z1124⟩,⟨Z1831,Z5514,Z1831,Z1831⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6572,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z308,Z4250,Z308,Z308⟩,⟨Z1323,Z5020,Z1323,Z1323⟩,⟨(R u44 Z2151 44),Z5710,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6840,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u75 Z545 75),(R (R Z4483 u39 39) u103 103),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1451,Z5177,Z1451,Z1451⟩,⟨(R u109 Z2356 109),Z6080,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,(R (R (R Z7411 u16 16) u24 24) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z883,(R Z4750 u72 72),Z883,Z883⟩,⟨(R u93 Z1593 93),(R Z5346 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),Z6350,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3763,(R Z7567 u24 24),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4091 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z4925,Z1161,Z1161⟩,⟨Z1857,(R (R Z5543 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u62 Z2965 62),Z6694,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4291 u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1351,Z5067,Z1351,Z1351⟩,⟨Z2189,(R (R Z5818 u39 39) u103 103),Z2189,Z2189⟩,⟨Z3317,(R (R Z7071 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u75 Z564 75),Z4526,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u93 Z1487 93),Z5221,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3572,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z944,(R Z4777 u72 72),Z944,Z944⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6402 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3830,(R Z7646 u24 24),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3847,(R Z7662 u24 24),(R u1 Z7 1)⟩,⟨Z959,(R (R Z4789 u72 72) u84 84),Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5403 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z6416,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z158,Z4101,Z158,Z158⟩,⟨(R Z1171 u24 24),Z4932,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1868 u108 108),(R (R Z5565 u39 39) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2987 124),(R (R Z6749 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z429 u11 11),(R Z4296 u84 84),(R Z429 u11 11),(R Z429 u11 11)⟩,⟨Z1356,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1356,Z1356⟩,⟨(R u75 Z2231 75),Z5838,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3324,(R (R Z7078 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4559 u39 39) u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1492 93),Z5230,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u128 Z2469 128),(R Z6188 u24 24),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3586,(R (R Z7436 u16 16) u80 80),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R Z4819 u72 72),Z1004,Z1004⟩,⟨Z1773,Z5438,Z1773,Z1773⟩,⟨(R u113 Z2719 113),(R Z6476 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,(R (R Z4159 u39 39) u103 103),Z194,Z194⟩,⟨Z1197,Z4959,Z1197,Z1197⟩,⟨(R u102 Z1967 102),Z5616,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u124 Z3026 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z486,Z4352,Z486,Z486⟩,⟨(R u75 Z1392 75),Z5109,(R u75 Z1392 75),(R u75 Z1392 75)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z5984 u24 24),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3382,Z7205,Z3382,Z3382⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4647 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5269 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3635,(R (R Z7459 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4007 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z4854 u72 72),Z1095,Z1095⟩,⟨(R u44 Z1820 44),(R (R Z5482 u39 39) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2828,Z6526,Z2828,Z2828⟩⟩,⟨⟨Z281,Z4206,Z281,Z281⟩,⟨(R u93 Z1292 93),(R (R Z4994 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6821 u24 24),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z506,Z4442,Z506,Z506⟩,⟨Z1425,Z5143,Z1425,Z1425⟩,⟨(R u109 Z2324 109),Z6024,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,(R (R Z7398 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u75 Z768 75),(R Z4734 u72 72),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u29 Z1566 29),(R Z5321 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3730,(R Z7501 u24 24),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4063,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1135,Z4908,Z1135,Z1135⟩,⟨(R u44 Z1836 44),Z5522,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2921 113),Z6592,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z343,(R Z4262 u84 84),Z343,Z343⟩,⟨Z1333,Z5037,Z1333,Z1333⟩,⟨Z2171,(R (R Z5731 u39 39) u103 103),Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),Z6869,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u75 Z551 75),Z4492,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u29 Z1468 29),(R Z5198 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6112 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3521,(R (R Z7417 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z908,(R Z4756 u72 72),Z908,Z908⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5358 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2576 49),Z6364,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3771,Z7580,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3852,(R Z7678 u24 24),(R u1 Z14 1)⟩,⟨(R Z983 u84 84),(R (R Z4798 u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1734 u38 38),Z5419,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2626,Z6434,Z2626,Z2626⟩⟩,⟨⟨Z163,Z4118,Z163,Z163⟩,⟨Z1177,(R Z4939 u84 84),Z1177,Z1177⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5576,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2999,Z6758,Z2999,Z2999⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4314,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1360,Z5089,Z1360,Z1360⟩,⟨(R u44 Z2244 44),Z5956,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3331,(R (R Z7188 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u75 Z599 75),Z4567,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u93 Z1496 93),Z5241,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2493 49),Z6198,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3595,(R (R Z7441 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1014 u24 24),(R Z4828 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1789,Z5447,Z1789,Z1789⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6488 u24 24),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4165,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1229,Z4967,Z1229,Z1229⟩,⟨(R u102 Z1972 102),(R (R Z5631 u39 39) u103 103),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z3031 124),Z6797,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z492,(R (R Z4392 u39 39) u103 103),Z492,Z492⟩,⟨(R u75 Z1402 75),(R (R Z5119 u39 39) u103 103),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5992,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3397,(R Z7215 u24 24),Z3397,Z3397⟩⟩,⟨⟨(R Z718 u80 80),Z4652,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R (R Z7465 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4019 u39 39) u72 72) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z4862 u72 72),Z1114,Z1114⟩,⟨Z1824,Z5489,Z1824,Z1824⟩,⟨(R (R Z2836 u103 103) u120 120),Z6546,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4223 u39 39) u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1309,Z5005,Z1309,Z1309⟩,⟨(R u109 Z2115 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6830,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z510,Z4448,Z510,Z510⟩,⟨(R Z1439 u60 60),Z5152,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2329,Z6046,Z2329,Z2329⟩,⟨Z3467,(R (R Z7402 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4739 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5334 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),(R (R Z6333 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3739,Z7516,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,Z4914,Z1142,Z1142⟩,⟨Z1845,Z5527,Z1845,Z1845⟩,⟨(R u113 Z2934 113),Z6660,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4275 u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1342,Z5058,Z1342,Z1342⟩,⟨Z2182,Z5738,Z2182,Z2182⟩,⟨(R u128 Z3244 128),(R (R Z6935 u16 16) u80 80),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u75 Z557 75),Z4511,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u29 Z1474 29),Z5208,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),Z6130,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3531,(R (R Z7421 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4768 u72 72) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5374 u39 39) u84 84) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2586 49),Z6384,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3797,Z7618,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3857,Z7702,(R u65 Z20 65)⟩,⟨Z988,(R Z4806 u72 72),Z988,Z988⟩,⟨(R u102 Z1749 102),Z5425,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u124 Z2662 124),(R Z6449 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z167,Z4130,Z167,Z167⟩,⟨Z1182,(R Z4945 u84 84),Z1182,Z1182⟩,⟨(R u102 Z1954 102),Z5591,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3017,(R (R (R Z6781 u16 16) u24 24) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z466,(R (R Z4339 u39 39) u103 103),Z466,Z466⟩,⟨Z1375,Z5095,Z1375,Z1375⟩,⟨(R u44 Z2251 44),(R (R Z5969 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3351,(R (R Z7192 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4623 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5252,Z1500,Z1500⟩,⟨(R u49 Z2502 49),Z6216,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3615,(R (R Z7447 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1057 29),(R Z4837 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1811,Z5458,Z1811,Z1811⟩,⟨(R u102 Z2779 102),Z6500,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z244,Z4188,Z244,Z244⟩,⟨(R (R Z1251 u72 72) u120 120),Z4978,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u102 Z1976 102),Z5638,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u124 Z3035 124),Z6807,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z498,Z4420,Z498,Z498⟩,⟨Z1413,Z5126,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6006,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,(R Z7232 u24 24),Z3433,Z3433⟩⟩,⟨⟨Z722,Z4671,Z722,Z722⟩,⟨(R u93 Z1534 93),Z5292,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3649,(R (R Z7481 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4027 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z4878 u39 39) u72 72) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1828,Z5502,Z1828,Z1828⟩,⟨(R u56 Z2843 56),Z6556,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z300,Z4228,Z300,Z300⟩,⟨Z1317,(R (R Z5013 u39 39) u103 103),Z1317,Z1317⟩,⟨Z2133,Z5697,Z2133,Z2133⟩,⟨(R u62 Z3175 62),Z6836,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u75 Z542 75),Z4467,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1445,(R (R Z5167 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6066,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3495,(R (R Z7407 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4744 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5342 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3759,Z7529,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z4922,Z1146,Z1146⟩,⟨Z1851,Z5535,Z1851,Z1851⟩,⟨(R u62 Z2952 62),Z6680,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z357,(R (R (R Z4284 u39 39) u84 84) u103 103),Z357,Z357⟩,⟨Z1348,Z5063,Z1348,Z1348⟩,⟨(R Z2186 u108 108),(R (R Z5767 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7068 u16 16) u80 80),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u75 Z561 75),(R (R Z4522 u39 39) u103 103),(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u93 Z1484 93),Z5215,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3542,(R (R (R Z7426 u16 16) u24 24) u80 80),Z3542,Z3542⟩⟩,⟨⟨Z934,(R Z4772 u72 72),Z934,Z934⟩,⟨(R u128 Z1650 128),(R Z5381 u84 84),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2590 49),Z6392,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3826,(R Z7639 u24 24),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,Z7770,(R u65 Z24 65)⟩,⟨Z997,(R Z4814 u72 72),Z997,Z997⟩,⟨(R u102 Z1755 102),Z5433,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2682 49),(R Z6460 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u72 72),Z4144,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1190,Z4953,Z1190,Z1190⟩,⟨(R u102 Z1962 102),Z5603,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z3021 u60 60),(R (R Z6785 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z476,Z4346,Z476,Z476⟩,⟨(R Z1385 u11 11),Z5103,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u44 Z2260 44),Z5976,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3359,(R (R Z7198 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4628 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5260 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2508 113),Z6228,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,(R (R Z7453 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3980 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R Z4848 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,Z5466,Z1815,Z1815⟩,⟨(R u56 Z2791 56),Z6518,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z259,Z4198,Z259,Z259⟩,⟨(R u29 Z1255 29),Z4984,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2049 56),(R (R Z5655 u39 39) u103 103),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3080 124),Z6813,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z502,Z4430,Z502,Z502⟩,⟨Z1418,Z5132,Z1418,Z1418⟩,⟨(R u109 Z2320 109),Z6016,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3455,Z7242,Z3455,Z3455⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4692,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u29 Z1556 29),Z5302,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,Z7490,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4048 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,(R Z4897 u72 72),Z1127,Z1127⟩,⟨(R u44 Z1832 44),Z5515,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6580,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z317,Z4251,Z317,Z317⟩,⟨Z1327,(R (R Z5029 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u44 Z2152 44),Z5711,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6842,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u75 Z546 75),Z4486,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u124 Z1452 124),Z5178,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6092,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3505,(R (R Z7412 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z894,(R Z4751 u72 72),Z894,Z894⟩,⟨(R u93 Z1594 93),(R Z5347 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),(R Z6356 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3764,(R Z7568 u24 24),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4092 u39 39) u103 103),Z141,Z141⟩,⟨Z1164,Z4926,Z1164,Z1164⟩,⟨Z1860,Z5546,Z1860,Z1860⟩,⟨(R Z2970 u60 60),Z6696,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4292 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1352,Z5068,Z1352,Z1352⟩,⟨(R u44 Z2191 44),(R (R Z5822 u39 39) u103 103),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3318,(R (R Z7072 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z565,Z4527,Z565,Z565⟩,⟨(R u93 Z1488 93),Z5223,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3575,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z953,(R Z4779 u72 72),Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6404 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3832,(R Z7652 u24 24),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R Z7663 u24 24),(R u1 Z9 1)⟩,⟨Z960,(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5407 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),Z6426,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z159,Z4102,Z159,Z159⟩,⟨(R Z1172 u24 24),Z4936,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1869 u108 108),Z5567,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2988 124),(R Z6752 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z4310 u84 84),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1357,(R Z5083 u84 84),Z1357,Z1357⟩,⟨(R u75 Z2235 75),Z5842,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3325,(R (R Z7080 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z586 u11 11) u16 16),(R (R Z4560 u39 39) u103 103),(R (R Z586 u11 11) u16 16),(R (R Z586 u11 11) u16 16)⟩,⟨(R u93 Z1493 93),Z5234,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u128 Z2475 128),Z6190,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3589,(R (R Z7438 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,(R Z4821 u72 72),Z1005,Z1005⟩,⟨(R Z1786 u39 39),Z5442,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2720 113),(R Z6477 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4160 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1198,Z4961,Z1198,Z1198⟩,⟨(R u102 Z1968 102),(R (R Z5625 u39 39) u103 103),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u124 Z3028 124),Z6793,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z488,Z4366,Z488,Z488⟩,⟨(R u75 Z1394 75),Z5110,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u45 Z2297 45),Z5986,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3385,Z7209,Z3385,Z3385⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4648 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5271,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2513 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3637,(R (R Z7462 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4011 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,(R Z4858 u72 72),Z1101,Z1101⟩,⟨Z1821,(R (R Z5483 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2831,Z6528,Z2831,Z2831⟩⟩,⟨⟨(R u102 Z282 102),Z4211,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1293 93),Z4997,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z5671,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z6823 u24 24),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z507,Z4443,Z507,Z507⟩,⟨Z1427,Z5147,Z1427,Z1427⟩,⟨(R u109 Z2325 109),Z6034,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4735 u72 72) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5322 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3732,(R Z7506 u24 24),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4064,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1136,Z4910,Z1136,Z1136⟩,⟨Z1837,(R (R Z5524 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2927 113),Z6596,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4263 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1335,Z5041,Z1335,Z1335⟩,⟨Z2179,Z5732,Z2179,Z2179⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u75 Z554 75),Z4494,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u29 Z1470 29),(R (R (R Z5200 u39 39) u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z6114,Z2382,Z2382⟩,⟨Z3527,(R (R Z7418 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z926,(R (R (R Z4760 u39 39) u72 72) u103 103),Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5363 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),Z6366,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3773,Z7582,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,Z7688,(R u1 Z16 1)⟩,⟨(R Z984 u84 84),(R Z4799 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1735 u38 38),Z5421,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2628,Z6436,Z2628,Z2628⟩⟩,⟨⟨Z164,Z4119,Z164,Z164⟩,⟨Z1179,(R Z4941 u84 84),Z1179,Z1179⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5580,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z3011,Z6761,Z3011,Z3011⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4320,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1362,Z5091,Z1362,Z1362⟩,⟨(R u44 Z2246 44),Z5958,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3335,(R (R Z7189 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z605,Z4572,Z605,Z605⟩,⟨(R u93 Z1497 93),Z5242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),Z6200,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3596,(R (R Z7442 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1015 u24 24),(R (R (R Z4830 u39 39) u72 72) u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1799,Z5449,Z1799,Z1799⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6494,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4168,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4968,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u102 Z1973 102),Z5632,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u124 Z3032 124),Z6800,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z495,Z4396,Z495,Z495⟩,⟨(R u75 Z1403 75),Z5120,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u109 Z2313 109),Z5994,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3399,Z7218,Z3399,Z3399⟩⟩,⟨⟨(R Z719 u80 80),Z4654,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R (R Z7466 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1116 u24 24),(R Z4867 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1825,Z5493,Z1825,Z1825⟩,⟨(R (R Z2837 u103 103) u120 120),Z6548,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4224 u39 39) u103 103),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1311,Z5006,Z1311,Z1311⟩,⟨(R u109 Z2116 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6831,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z511,Z4450,Z511,Z511⟩,⟨Z1440,Z5156,Z1440,Z1440⟩,⟨(R u45 Z2330 45),(R Z6056 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3488,(R (R Z7403 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4740 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5335 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3741,Z7517,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4075,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1143,Z4916,Z1143,Z1143⟩,⟨Z1847,Z5531,Z1847,Z1847⟩,⟨(R u113 Z2939 113),Z6664,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4276 u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1344,Z5059,Z1344,Z1344⟩,⟨(R Z2183 u108 108),(R (R Z5761 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 Z3246 128),(R (R Z6938 u16 16) u80 80),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u75 Z558 75),Z4512,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u29 Z1475 29),Z5209,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2394 45),Z6134,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3536,(R (R (R Z7423 u16 16) u24 24) u80 80),Z3536,Z3536⟩⟩,⟨⟨(R Z931 u84 84),(R Z4769 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1637,(R Z5375 u84 84),Z1637,Z1637⟩,⟨(R u49 Z2587 49),Z6386,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3799,(R Z7633 u24 24),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7718,(R u65 Z21 65)⟩,⟨Z991,(R Z4808 u72 72),Z991,Z991⟩,⟨(R u102 Z1750 102),Z5426,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2668 124),(R Z6450 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z176,Z4132,Z176,Z176⟩,⟨Z1183,(R Z4946 u84 84),Z1183,Z1183⟩,⟨(R u102 Z1956 102),Z5593,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3018,(R (R Z6782 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z471,Z4342,Z471,Z471⟩,⟨(R Z1381 u11 11),Z5096,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u44 Z2253 44),(R (R Z5970 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3352,(R (R Z7193 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4624 u39 39) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),Z6218,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3616,(R (R Z7449 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1065,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1065,Z1065⟩,⟨(R Z1812 u103 103),Z5459,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6510,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z247,(R Z4190 u84 84),Z247,Z247⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4980,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2030,Z5642,Z2030,Z2030⟩,⟨Z3044,Z6809,Z3044,Z3044⟩⟩,⟨⟨Z499,Z4422,Z499,Z499⟩,⟨Z1414,Z5127,Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z6008,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,Z7238,Z3451,Z3451⟩⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨(R Z1552 u126 126),Z5293,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2522,(R (R Z6312 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3651,(R (R Z7484 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4028 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1121 u24 24),(R (R (R Z4882 u39 39) u72 72) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z1829 44),Z5509,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2846 56),Z6560,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z302,Z4231,Z302,Z302⟩,⟨Z1321,Z5014,Z1321,Z1321⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6837,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u75 Z543 75),Z4475,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u124 Z1446 124),(R (R Z5171 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2336 45),Z6068,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3496,(R (R Z7408 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4745 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3761,Z7533,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z4089 u39 39) u103 103),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1147,Z4923,Z1147,Z1147⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨(R u62 Z2953 62),Z6690,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z360,(R Z4286 u84 84),Z360,Z360⟩,⟨Z1349,(R (R Z5065 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2187,Z5768,Z2187,Z2187⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7069 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u75 Z562 75),(R (R Z4523 u39 39) u103 103),(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u93 Z1485 93),Z5216,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z6162,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3564,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z936,(R Z4774 u72 72),Z936,Z936⟩,⟨(R Z1653 u80 80),(R (R (R Z5390 u39 39) u84 84) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2591 49),Z6394,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3827,(R Z7641 u24 24),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,Z7785,(R u65 Z25 65)⟩,⟨Z998,(R Z4815 u72 72),Z998,Z998⟩,⟨(R u102 Z1756 102),(R (R Z5435 u39 39) u103 103),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2688 49),(R Z6464 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4146,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1193,Z4954,Z1193,Z1193⟩,⟨(R u102 Z1963 102),(R (R Z5609 u39 39) u103 103),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z3022 u60 60),(R (R Z6787 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z478,Z4347,Z478,Z478⟩,⟨(R Z1386 u11 11),Z5105,(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨(R (R u44 Z2265 44) u60 60),Z5978,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3372,(R (R Z7199 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4631 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5261,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,(R (R Z7455 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3983 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R Z4849 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),Z5468,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2792 56),Z6520,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z261,Z4202,Z261,Z261⟩,⟨(R u93 Z1281 93),Z4986,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2050 56),Z5658,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6818 u24 24),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z503,Z4431,Z503,Z503⟩,⟨Z1419,Z5133,Z1419,Z1419⟩,⟨(R u109 Z2321 109),Z6018,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,Z7245,Z3456,Z3456⟩⟩,⟨⟨(R Z748 u16 16),Z4706,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),Z5306,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3725,Z7492,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,Z4904,Z1132,Z1132⟩,⟨(R u44 Z1833 44),Z5516,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6584,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4254 u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1328,(R (R Z5030 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2156,(R (R Z5725 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6848,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u75 Z547 75),Z4487,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u124 Z1455 124),Z5182,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2359 109),Z6094,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3506,(R (R Z7413 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z905,(R (R Z4752 u72 72) u84 84),Z905,Z905⟩,⟨(R u93 Z1595 93),(R Z5352 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2558 113),Z6358,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3765,(R Z7569 u24 24),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z146,Z4094,Z146,Z146⟩,⟨Z1167,Z4927,Z1167,Z1167⟩,⟨Z1863,(R (R Z5559 u39 39) u103 103),Z1863,Z1863⟩,⟨(R u124 Z2975 124),Z6704,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4293 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,Z5072,Z1353,Z1353⟩,⟨(R u44 Z2197 44),(R (R Z5823 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3319,(R (R Z7073 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z579,Z4531,Z579,Z579⟩,⟨(R u93 Z1489 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),Z6180,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3581,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3581,Z3581⟩⟩,⟨⟨Z954,(R Z4783 u72 72),Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5397 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z6406,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3842,(R Z7654 u24 24),Z3842,Z3842⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32208 ok32208)
