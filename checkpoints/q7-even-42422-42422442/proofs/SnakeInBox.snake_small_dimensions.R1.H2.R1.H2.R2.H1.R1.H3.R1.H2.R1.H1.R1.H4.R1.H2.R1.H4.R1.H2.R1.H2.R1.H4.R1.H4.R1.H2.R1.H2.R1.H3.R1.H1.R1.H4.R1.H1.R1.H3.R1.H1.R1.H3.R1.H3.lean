import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s28385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135012667535679552) (lf 57349) (lf 57349)) (node (lf 130304812884133) (lf 7527082325669036064814) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206733) (lf 1130533259848810532) (lf 15101206733) (lf 15101206733)) (node (lf 140204310192311) (lf 1153035867104346182) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1155085) (lf 9371702679952213475356) (lf 1155085) (lf 1155085)) (node (lf 1396180759362289686) (lf 9298077846437966217268) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1826911) (lf 666607516205088776) (lf 1826911) (lf 1826911)) (lf 1157564759124410592)) (node (node (lf 3691241495) (lf 92369580261406) (lf 3691241495) (lf 3691241495)) (node (lf 12684992669) (lf 9298276011418640646208) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 9076734911060837531662) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 125905692598437) (lf 95668786282536) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 1062934733338279944) (lf 5436416071) (lf 5436416071)) (node (lf 69826438094895) (lf 140749837729828) (lf 69826438094895) (lf 69826438094895)) (lf 3441021))) (node (node (node (lf 873778601320824964) (lf 963882483530252364) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16040452239) (lf 864786791201767470) (lf 16040452239) (lf 16040452239)) (node (lf 16376365204) (lf 114361558589520) (lf 16376365204) (lf 16376365204)) (lf 141303956283577)) (node (node (lf 13758734477) (lf 810733700068573212) (lf 13758734477) (lf 13758734477)) (node (lf 136901614297257) (lf 138550545711156) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 936849886690279432) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 963870385950048390) (lf 7527082316872943042590) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 139651399532616) (lf 17114341567) (lf 17114341567)) (node (lf 13282196222757368004680) (lf 1062950677062189076) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293511)) (node (node (lf 15503646889) (lf 8265105207707556298792) (lf 15503646889) (lf 15503646889)) (node (lf 128107132035271) (lf 1044920335097200652) (lf 128107132035271) (lf 128107132035271)) (node (lf 16309182643) (lf 1153035864822644772) (lf 16309182643) (lf 16309182643)) (lf 1116999920441557020))) (node (node (node (lf 738671712145571973) (lf 139651063988302) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 16308936883) (lf 1135002771931119662) (lf 16308936883) (lf 16308936883)) (node (lf 8120885321) (lf 135250333057092) (lf 8120885321) (lf 8120885321)) (lf 1711436586065756220)) (node (node (lf 96217938911371) (lf 9371810766343270563868) (lf 96217938911371) (lf 96217938911371)) (node (lf 94905178124558540946620442) (lf 1135007169977630774) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942147) (lf 9076861008551869251592) (lf 942147) (lf 942147)) (lf 3522845)) (node (node (lf 1279055281468424204) (lf 7896107270340352737310) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 17248559289) (lf 16643981390) (lf 17248559289) (lf 17248559289)) (node (lf 1117020815994978472) (lf 8560027923010472411158) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375457)) (node (node (lf 12416524453) (lf 100067101294636) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162629) (lf 1130534357884059662) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905641205941) (lf 1044949469739221040) (lf 136905641205941) (lf 136905641205941)) (lf 783718697226534947))) (node (node (node (lf 13355901063) (lf 1135043458626453624) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 7379517383576880857140) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 140751448268880) (lf 2056415) (lf 2056415)) (lf 141304358887615)) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 9371846814931498893376) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 1153035863212032012) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 1581213) (lf 9150593953745941037086) (lf 1581213) (lf 1581213)) (node (lf 98530627489893313900199942) (lf 139654889193596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429720636300764741676) (lf 8560181045397803286550) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3309933)) (node (node (lf 15772000427) (lf 963864884029276204) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 936833944711200790) (lf 61028331806735) (lf 61028331806735)) (node (lf 113038991888536552793096246) (lf 140753059119208) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 963865983540813870)))) (node (node (node (node (lf 548875) (lf 109956397858851) (lf 548875) (lf 548875)) (node (lf 1062944631225090188) (lf 9150395804158429397038) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12470512451469747699730) (lf 12349300784) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9150697582724241866934) (lf 9076861048134287851600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 42334217805837) (lf 7895981168451274506268) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639127) (lf 1116991671688085556) (lf 12416639127) (lf 12416639127)) (node (lf 6510338079) (lf 675614714117668872) (lf 6510338079) (lf 6510338079)) (lf 1157563659344150720)) (node (node (lf 47832447049751) (lf 8264916051025648255006) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 112163608428616) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 828744804740546580) (lf 7449927751) (lf 7449927751)) (lf 3522881)) (node (node (lf 125906229502117) (lf 900812289685913640) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528713) (lf 140747891343368) (lf 4899528713) (lf 4899528713)) (node (lf 139654017663206) (lf 1071946878650187812) (lf 139654017663206) (lf 139654017663206)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 1117004870861127756) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622121) (lf 7896107279136445759534) (lf 35737416622121) (lf 35737416622121)) (node (lf 7986667543) (lf 130854233006190) (lf 7986667543) (lf 7986667543)) (lf 9445854497302812360888)) (node (node (lf 7527046286980775231620) (lf 9297969746852769595420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136902151184553) (lf 7527136373262611120182) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101321425) (lf 140749837500424) (lf 15101321425) (lf 15101321425)) (lf 3244301)) (node (node (lf 188425) (lf 7379517371482252951582) (lf 188425) (lf 188425)) (node (lf 12819226783) (lf 1135019264605536332) (lf 12819226783) (lf 12819226783)) (node (lf 13282196222757233557544) (lf 936830091722784788) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3457359)) (node (node (lf 15503581319) (lf 9371954888128416448552) (lf 15503581319) (lf 15503581319)) (node (lf 127557309112518) (lf 1107970729880502284) (lf 127557309112518) (lf 127557309112518)) (node (lf 13724936103172250681444) (lf 108863999754288) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878307491057238046))) (node (node (node (lf 4764803079) (lf 1117010368419266646) (lf 4764803079) (lf 4764803079)) (node (lf 1089971177462849682) (lf 9298122879135705120814) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 991329) (lf 1130517868967493702) (lf 991329) (lf 991329)) (lf 141304224653501)) (node (node (lf 14026924173) (lf 109961632350236) (lf 14026924173) (lf 14026924173)) (node (lf 1548443) (lf 9298122883533751631926) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 6051207673089068548108) (lf 1925349) (lf 1925349)) (lf 3473695)) (node (node (lf 1302559) (lf 112160789856286) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 9150593984532266614870) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 936831191234248726) (lf 15906726059) (lf 15906726059)) (lf 3539297)) (node (node (lf 15637881001) (lf 105564659515436) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386380) (lf 138001058529300) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980549813) (lf 1108015258624950320) (lf 16980549813) (lf 16980549813)) (lf 783720896249823267))) (node (node (node (lf 11342520455) (lf 6198817663272125448220) (lf 11342520455) (lf 11342520455)) (node (lf 134702322458773) (lf 9371765743541136310324) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 1099005862830047336) (lf 1728667) (lf 1728667)) (lf 9445881521099197104318)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 9150503900445091135552) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1153003977508569102) (lf 7315693637) (lf 7315693637)) (lf 3309875)) (node (node (lf 303139) (lf 139648580960286) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 698139315229851656) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127590605) (lf 1153035863883120662) (lf 139104127590605) (lf 139104127590605)) (lf 3178869)) (node (node (lf 1417261) (lf 8265105209906579554348) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 140747891458070) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905775538359) (lf 140753461772398) (lf 136905775538359) (lf 136905775538359)) (lf 900827139937992756)))) (node (node (node (node (lf 1204357) (lf 963880284506996808) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 7896026214343152943150) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 129752774836272) (lf 16309215443) (lf 16309215443)) (node (lf 8121147497) (lf 9076870070726705397868) (lf 8121147497) (lf 8121147497))) (node (node (lf 13758472331) (lf 6715398554930970476572) (lf 13758472331) (lf 13758472331)) (node (lf 12819292311) (lf 117659824472116) (lf 12819292311) (lf 12819292311)) (node (lf 8523604047) (lf 7674584199774221926408) (lf 8523604047) (lf 8523604047)) (lf 3219847)) (node (node (lf 118209782145171) (lf 7379481342685233922078) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 117661166649416) (lf 4228309039) (lf 4228309039)) (node (lf 15638257863) (lf 738671707312914452) (lf 15638257863) (lf 15638257863)) (lf 3227973)) (node (node (lf 1026919682631073957) (lf 918826688195428392) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120437257) (lf 738675560435449868) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990771) (lf 8707755005684329529380) (lf 1990771) (lf 1990771)) (lf 3539327))) (node (node (node (lf 4630683653) (lf 1144026468625399884) (lf 4630683653) (lf 4630683653)) (node (lf 1369129474381430824) (lf 918829986730311726) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 135804116066455) (lf 108862053597252) (lf 135804116066455) (lf 135804116066455)) (lf 1024123)) (node (node (lf 9961593097067773902854) (lf 7896026204447548293148) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1116998273120780456) (lf 9150449851752004452406) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 17248821457) (lf 140746615717896) (lf 17248821457) (lf 17248821457)) (lf 3277079)) (node (node (lf 253979) (lf 8264961087021922041886) (lf 253979) (lf 253979)) (node (lf 1441187619047702576) (lf 136353133035596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904835899561) (lf 1153030366190682132) (lf 136904835899561) (lf 136904835899561)) (lf 3162451)) (node (node (lf 126456052383878) (lf 95669054717996) (lf 126456052383878) (lf 126456052383878)) (node (lf 1044949476249747592) (lf 85221681004558) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905641320629) (lf 135252279214128) (lf 136905641320629) (lf 136905641320629)) (lf 107212987547678))) (node (node (node (lf 9597689991) (lf 15033983072) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950764785684) (lf 9371954891426951331886) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12765696389844098957338) (lf 1098987171132375110) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 9445872513899808129212)) (node (node (lf 1155209) (lf 9298077833243826683932) (lf 1155209) (lf 1155209)) (node (lf 1564827) (lf 136351656640566) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 738667309266403340) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 86441664369572064459407374) (lf 1116979577060179998) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 139652339056726) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 1062950677196406806) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178857)) (node (node (lf 128104447385737) (lf 7896107278036934131756) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989769868) (lf 1044920335634071572) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69827109511255) (lf 129754720993348) (lf 69827109511255) (lf 69827109511255)) (lf 918841537910636588))) (node (node (node (lf 13490266249) (lf 8264852999531353325596) (lf 13490266249) (lf 13490266249)) (node (lf 9002839869819446395028) (lf 9371810779537410097204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305037) (lf 1108015261108060268) (lf 15101305037) (lf 15101305037)) (lf 141304359002305)) (node (node (lf 12147925139) (lf 138548935098396) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 117660629778496) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 7674584203072756809742) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 29140078370853) (lf 7527046293573482151976) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035937878814244998) (lf 101165472743432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1135037413930598604) (lf 891802890870849572) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3252619)) (node (node (lf 59926672416805) (lf 9150593961442522431532) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412365) (lf 138001058660388) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905775440087) (lf 1044943972181000260) (lf 136905775440087) (lf 136905775440087)) (lf 1144021519816441908)))) (node (node (node (node (lf 1597575) (lf 1117002671837872200) (lf 1597575) (lf 1597575)) (node (lf 11142328850567662002218) (lf 9297978763947629002798) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 14765670548) (lf 12349300804) (lf 14765670548) (lf 14765670548)) (lf 141303956300009)) (node (node (lf 11610988677) (lf 8264925057125391384604) (lf 11610988677) (lf 11610988677)) (node (lf 101717107974313) (lf 9150593965840568942644) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114603743) (lf 891787497708060680) (lf 17114603743) (lf 17114603743)) (lf 3547567)) (node (node (lf 118209782145159) (lf 9150368773764572102686) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341871) (lf 9298167929425630068808) (lf 8523341871) (lf 8523341871)) (node (lf 1958119) (lf 1062930883168043028) (lf 1958119) (lf 1958119)) (lf 3162439)) (node (node (lf 12282355881) (lf 963862685006020648) (lf 12282355881) (lf 12282355881)) (node (lf 7047094345) (lf 101165472776204) (lf 7047094345) (lf 7047094345)) (node (lf 16577896691) (lf 8560226089090658467876) (lf 16577896691) (lf 16577896691)) (lf 85767142006812))) (node (node (node (lf 11074084997) (lf 1597518) (lf 11074084997) (lf 11074084997)) (node (lf 7717953587) (lf 9371864819434403758126) (lf 7717953587) (lf 7717953587)) (node (lf 1108003719927611542) (lf 127553751547972) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056435)) (node (node (lf 11745222795) (lf 9371765730346996776988) (lf 11745222795) (lf 11745222795)) (node (lf 516147) (lf 112162400469046) (lf 516147) (lf 516147)) (node (lf 827459) (lf 8560226073697495678984) (lf 827459) (lf 827459)) (lf 3391773)) (node (node (lf 1269899) (lf 864777995108745246) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 1008923970718318670) (lf 175926223028272) (lf 175926223028272)) (node (lf 1117020816129425576) (lf 828752501456273430) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391835)) (node (node (lf 57727649128485) (lf 7527082324569524437036) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 936833944174329870) (lf 13758980235) (lf 13758980235)) (node (lf 139104933028069) (lf 127550328700976) (lf 139104933028069) (lf 139104933028069)) (lf 1116979577060089886))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (node (lf 99517816152213) (lf 9298276001523035996206) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 1044949473161969744) (lf 2056413) (lf 2056413)) (lf 14093884496544902398014)) (node (node (lf 114358739894408) (lf 1116978477548552220) (lf 114358739894408) (lf 114358739894408)) (node (lf 1400987) (lf 9372062982216054931510) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 9076536751577721241612) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 1302685) (lf 117658348077086) (lf 1302685) (lf 1302685)) (node (lf 11953940559313576148996) (lf 139653010145376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68726792429613) (lf 936831191234412566) (lf 68726792429613) (lf 68726792429613)) (lf 3342697)) (node (node (lf 3154485291) (lf 8265060173910305767468) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472298815628) (lf 85222217875478) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 69826975031351) (lf 140750777417798) (lf 69826975031351) (lf 69826975031351)) (lf 13087637548))) (node (node (node (lf 9597722763) (lf 7895963154052764991516) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258007) (lf 9298059832039456702516) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810589) (lf 9076437670186895654920) (lf 1810589) (lf 1810589)) (lf 141304224751841)) (node (node (lf 12147925125) (lf 9372080982320913285148) (lf 12147925125) (lf 12147925125)) (node (lf 16980123837) (lf 123158187999296) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 101164599607310) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 88255274414891845003001860) (lf 94569274638376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 891797947497889800) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135037413527748780) (lf 891813892295540772) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3219847)) (node (node (lf 90673421238059478307651596) (lf 138550008840236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513262256791076936) (lf 936838892849070116) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140204310421687) (lf 140751447654468) (lf 140204310421687) (lf 140204310421687)) (lf 963875879145463872))))) (node (node (node (node (node (lf 90117) (lf 1144019866924638272) (lf 90117) (lf 90117)) (node (lf 130303739076749) (lf 7896017207143898185774) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 1071946881670430756) (lf 15101206729) (lf 15101206729)) (node (lf 135805189939383) (lf 9076861042636729712710) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 24740957888523) (lf 6420241642551826022428) (lf 24740957888523) (lf 24740957888523)) (node (lf 1396180759832092694) (lf 9371864822732938641460) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 6510338135) (lf 7305577260705321746440) (lf 6510338135) (lf 6510338135)) (lf 1157564759124410560)) (node (node (lf 5838725143) (lf 9297915704756752678942) (lf 5838725143) (lf 5838725143)) (node (lf 16980091053) (lf 9372062987713613070400) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 1153035863346249742) (lf 7986815079) (lf 7986815079)) (lf 3440961)) (node (node (lf 99517145063557) (lf 98967321215016) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 1071941932593037320) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503516619794991923246) (lf 891802890871013412) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506557))) (node (node (node (lf 1089541) (lf 13690830883) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 7896071250339426730030) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 127555698122856) (lf 1761367) (lf 1761367)) (lf 136905641238713)) (node (node (lf 95118293049477) (lf 7896017197248293535772) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288703145) (lf 139650057355316) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338129) (lf 1044936277747367944) (lf 6510338129) (lf 6510338129)) (lf 3326217)) (node (node (lf 963870386419851398) (lf 810734799580200990) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292335) (lf 9372062992111659581512) (lf 12819292335) (lf 12819292335)) (node (lf 13282128667113555558440) (lf 1107986673335975956) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457357)) (node (node (lf 15503532167) (lf 117659019165736) (lf 15503532167) (lf 15503532167)) (node (lf 114912455614601) (lf 1062934733606715404) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224480056519836713138) (lf 1153049058962374692) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144000075715338268))) (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 1144009971320078382) (lf 12282388627) (lf 12282388627)) (node (lf 712777) (lf 17181139012) (lf 712777) (lf 712777)) (lf 1711436586065690684)) (node (node (lf 96217938911367) (lf 7527172387765978988572) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564861) (lf 1144014369366589494) (lf 1564861) (lf 1564861)) (node (lf 942115) (lf 6051171644292049518604) (lf 942115) (lf 942115)) (lf 3359007)) (node (node (lf 10537312397) (lf 8265042151815214858270) (lf 10537312397) (lf 10537312397)) (node (lf 1153027620231151800) (lf 16912449614) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 8781388851895389683734) (lf 7449976939) (lf 7449976939)) (lf 3408225)) (node (node (lf 11342749833) (lf 9150404810258172526636) (lf 11342749833) (lf 11342749833)) (node (lf 44535388872717) (lf 1107970730014720014) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712114357) (lf 1098992666072973360) (lf 16712114357) (lf 16712114357)) (lf 819747494782369827))) (node (node (node (lf 1630343) (lf 1144050653250650179) (lf 1630343) (lf 1630343)) (node (lf 134702591025317) (lf 8264961099116549947444) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 140754334384208) (lf 1826971) (lf 1826971)) (lf 9445881521099734106334)) (node (node (lf 14161191059) (lf 9150548916650155622428) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 918839882334961728) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 9076861010750892507148) (lf 7047258181) (lf 7047258181)) (lf 3211569)) (node (node (lf 1843357) (lf 9371954882630858309662) (lf 1843357) (lf 1843357)) (node (lf 98531217785703672605851654) (lf 9372081032898448162936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127639757) (lf 1153030366324899862) (lf 139104127639757) (lf 139104127639757)) (lf 3162479)) (node (node (lf 11745452171) (lf 11543363628) (lf 11745452171) (lf 11745452171)) (node (lf 43435743043599) (lf 1044920335768289302) (lf 43435743043599) (lf 43435743043599)) (node (lf 113039213253971785714155574) (lf 1099008063799459948) (lf 113039213253971785714155574) (lf 113039213253971785714155574)) (lf 11677491246)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109956397858883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 9297969756748374245422) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761491) (lf 10402431024) (lf 1761491) (lf 1761491)) (node (lf 9372058511608756486326) (lf 1153051260938453072) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9887797121270128132100) (lf 94568469331996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16577405111) (lf 1135006070466002996) (lf 16577405111) (lf 16577405111)) (node (lf 6376054863) (lf 828744803935240200) (lf 6376054863) (lf 6376054863)) (lf 3162371)) (node (node (lf 84023517546408279781031942) (lf 94568603549726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592303) (lf 963880277192065096) (lf 4362592303) (lf 4362592303)) (node (lf 7986798663) (lf 1153003977911222292) (lf 7986798663) (lf 7986798663)) (lf 3547567)) (node (node (lf 125905692565637) (lf 7896107275837910876200) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 698136016963354636) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407344877742) (lf 1107975676206022692) (lf 131407344877742) (lf 131407344877742)) (lf 3408255))) (node (node (node (lf 4630585349) (lf 1135019264605519939) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 109962840309806) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426781003847) (lf 138005085356148) (lf 65426781003847) (lf 65426781003847)) (lf 1153058410315284664)) (node (node (lf 1171471) (lf 9371756723147742019612) (lf 1171471) (lf 1171471)) (node (lf 864792845495992488) (lf 7896071254737473241142) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17248821471) (lf 891787497708224520) (lf 17248821471) (lf 17248821471)) (lf 3162383)) (node (node (lf 172041) (lf 7527091324072197799966) (lf 172041) (lf 172041)) (node (lf 17114325167) (lf 1144026463994495052) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 1044916484390289428) (lf 136904835915977) (lf 136904835915977)) (lf 3178833)) (node (node (lf 100067236446342) (lf 138549740404776) (lf 100067236446342) (lf 100067236446342)) (node (lf 114362699792520) (lf 698140415144149006) (lf 114362699792520) (lf 114362699792520)) (node (lf 13724918087124272316468) (lf 127555697705008) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 900827138461597726))) (node (node (node (lf 1543626759) (lf 1135024762163740739) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 9371909855430677545006) (lf 1482805) (lf 1482805)) (node (lf 991305) (lf 1044943975603830854) (lf 991305) (lf 991305)) (lf 9445872513900345131228)) (node (node (lf 1171593) (lf 9298059818845317169180) (lf 1171593) (lf 1171593)) (node (lf 2056381) (lf 123157516910646) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 8707538819708075819020) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 10551816850382935736334) (lf 9371864810638310735902) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 9371954913417183887446) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 140747555078166) (lf 16040943819) (lf 16040943819)) (lf 3162467)) (node (node (lf 15637749897) (lf 9371810775139363586092) (lf 15637749897) (lf 15637749897)) (node (lf 130306155323595) (lf 85222083821588) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547829) (lf 108863999754308) (lf 16443547829) (lf 16443547829)) (lf 878297596391964716))) (node (node (node (lf 13490004103) (lf 6420178592157042720796) (lf 13490004103) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 7527136372163099492404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 1108013062084804712) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054)) (node (node (lf 1946329107) (lf 9150593952646429409308) (lf 1946329107) (lf 1946329107)) (node (lf 4094074909) (lf 9371864829330008408128) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 828752500919402510) (lf 7315693605) (lf 7315693605)) (lf 3375413)) (node (node (lf 352291) (lf 9298275992726942973982) (lf 352291) (lf 352291)) (node (lf 127008023044231) (lf 698140414741495816) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 1153049058022850582) (lf 139104127590573) (lf 139104127590573)) (lf 3228021)) (node (node (lf 26941055131661) (lf 117659287601196) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 90170355744804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204444672231) (lf 140753864425588) (lf 140204444672231) (lf 140204444672231)) (lf 963869282075697204)))) (node (node (node (node (lf 1597573) (lf 1008916280780783688) (lf 1597573) (lf 1597573)) (node (lf 26941189349391) (lf 8264961095818015064110) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134419) (lf 138004547862576) (lf 14430134419) (lf 14430134419)) (node (lf 8121131113) (lf 9076897092324469669996) (lf 8121131113) (lf 8121131113))) (node (node (lf 112710479093899) (lf 7527055294175667142684) (lf 112710479093899) (lf 112710479093899)) (node (lf 16577388695) (lf 9150548929844295155764) (lf 16577388695) (lf 16577388695)) (node (lf 6375989279) (lf 1153011673687425032) (lf 6375989279) (lf 6375989279)) (lf 3350935)) (node (node (lf 100615985488007) (lf 7895990176750040891422) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 9150548940839411433544) (lf 4228309023) (lf 4228309023)) (node (lf 1908967) (lf 7305649324896429572116) (lf 1908967) (lf 1908967)) (lf 3260741)) (node (node (lf 1026915284316102788) (lf 7896125290236420390952) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047028805) (lf 1130493675819008012) (lf 7047028805) (lf 7047028805)) (node (lf 7986913395) (lf 8781541981979301953572) (lf 7986913395) (lf 7986913395)) (lf 878296495806578716))) (node (node (node (lf 4630814725) (lf 117653516173379) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474381414440) (lf 112161863598126) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1108007568553951430) (lf 138001997414468) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1040507)) (node (node (lf 9961593105863866925062) (lf 8264961085922410414108) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1116998273120764072) (lf 900819986267308086) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1153045214564942032) (lf 7674737322161552801800) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408153)) (node (node (lf 1286299) (lf 100066161770526) (lf 1286299) (lf 1286299)) (node (lf 1441187619047702576) (lf 138552156323916) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 128108474212521) (lf 8560226080294565445652) (lf 128108474212521) (lf 128108474212521)) (lf 3293523)) (node (node (lf 126456052433030) (lf 9297942734051098345516) (lf 126456052433030) (lf 126456052433030)) (node (lf 127557309112456) (lf 101165472792590) (lf 127557309112456) (lf 127557309112456)) (node (lf 16980549875) (lf 17181376560) (lf 16980549875) (lf 16980549875)) (lf 963857187447791646))) (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (node (lf 11363716799950764670996) (lf 136351119769646) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827037) (lf 1107994370387132486) (lf 1827037) (lf 1827037)) (lf 9335178535360133824700)) (node (node (lf 14026907785) (lf 9371864809538799108124) (lf 14026907785) (lf 14026907785)) (node (lf 1466539) (lf 138550679928886) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 7305649320498383061004) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 10671546511) (lf 1134993975838097438) (lf 10671546511) (lf 10671546511)) (node (lf 11953940561512800755778) (lf 9298276023513268551766) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1941613) (lf 1107986673470193686) (lf 1941613) (lf 1941613)) (lf 3211625)) (node (node (lf 128105521160329) (lf 109962706092076) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062963875027697804) (lf 1062934734143586324) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69827109511223) (lf 17181376580) (lf 69827109511223) (lf 69827109511223)) (lf 107213927071788))) (node (node (node (lf 900812293645844612) (lf 86871887822876) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857884217955877012) (lf 7527172400960118521908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980386013) (lf 1130538762238869612) (lf 16980386013) (lf 16980386013)) (lf 141304358969569)) (node (node (lf 99516339626117) (lf 139648446742556) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107741) (lf 9150548936441364922432) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 8560027918612425900046) (lf 15906709733) (lf 15906709733)) (lf 3408183)) (node (node (lf 29139809902597) (lf 774711500119310376) (lf 29139809902597) (lf 29139809902597)) (node (lf 8486466154191170060422) (lf 138001058430984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930598572) (lf 936838887815643172) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277175)) (node (node (lf 59926672416781) (lf 9298167914032467279916) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412361) (lf 90170355908644) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905775440055) (lf 140750776483908) (lf 136905775440055) (lf 136905775440055)) (lf 963870381587324982)))) (node (node (node (node (lf 1204363) (lf 1144024269602144328) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 9371765740242601426990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134155184259220) (lf 16845832260) (lf 134155184259220) (lf 134155184259220)) (lf 141303956299961)) (node (node (lf 13758472325) (lf 95667980976156) (lf 13758472325) (lf 13758472325)) (node (lf 136901614297269) (lf 9298167918430513791028) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114587351) (lf 1044909887320358920) (lf 17114587351) (lf 17114587351)) (lf 3178761)) (node (node (lf 819742003734659206) (lf 9297942726354516951070) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341855) (lf 9371954905720602493000) (lf 8523341855) (lf 8523341855)) (node (lf 16577781959) (lf 140747420860436) (lf 16577781959) (lf 16577781959)) (lf 3211591)) (node (node (lf 11745435783) (lf 1008898681950814248) (lf 11745435783) (lf 11745435783)) (node (lf 5436416009) (lf 85221546950668) (lf 5436416009) (lf 5436416009)) (node (lf 16443662547) (lf 8781587017975575740452) (lf 16443662547) (lf 16443662547)) (lf 963856087936163868))) (node (node (node (lf 10000375941) (lf 136352529055822) (lf 10000375941) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 963865983540903982) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553853078) (lf 129752774836292) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056427)) (node (node (lf 10671480967) (lf 7896071240443822080028) (lf 10671480967) (lf 10671480967)) (node (lf 516123) (lf 9371864823832450269238) (lf 516123) (lf 516123)) (node (lf 942183) (lf 8781587002582412951560) (lf 942183) (lf 942183)) (lf 3440925)) (node (node (lf 1286173) (lf 7896071241543333707806) (lf 1286173) (lf 1286173)) (node (lf 175926223011888) (lf 14362001486) (lf 175926223011888) (lf 175926223011888)) (node (lf 1049465172316979368) (lf 738672806824542230) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490139)) (node (node (lf 57727112224777) (lf 8264952087519248678956) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 1044920335231418382) (lf 15772246155) (lf 15772246155)) (node (lf 16980582645) (lf 936857579513495600) (lf 16980582645) (lf 16980582645)) (lf 1144001175226966046))) (node (node (node (lf 1171591) (lf 17046683715) (lf 1171591) (lf 1171591)) (node (lf 134702322573477) (lf 9372062977818008420398) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 1062963871671484496) (lf 1810587) (lf 1810587)) (lf 14093884496544365527102)) (node (node (lf 1204243) (lf 1134992876326469660) (lf 1204243) (lf 1204243)) (node (lf 2056363) (lf 900825483825446976) (lf 2056363) (lf 2056363)) (node (lf 1089999768121016514) (lf 1062950676525318156) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3391789)) (node (node (lf 15100797085) (lf 9150548917749667250206) (lf 15100797085) (lf 15100797085)) (node (lf 11953940561512599404548) (lf 9372063005305799114848) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68726792233005) (lf 1044917583901917206) (lf 68726792233005) (lf 68726792233005)) (lf 3178861)) (node (node (lf 90068884478223274941366282) (lf 112161729380396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806795) (lf 101165472858134) (lf 61028331806795) (lf 61028331806795)) (node (lf 113039213253971786519593046) (lf 1062963873617641552) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 1135014320024813612))) (node (node (node (lf 11476770955) (lf 8264898035527627112476) (lf 11476770955) (lf 11476770955)) (node (lf 1396149973036711958) (lf 918833285265195060) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 16980353229) (lf 1152999579059339272) (lf 16980353229) (lf 16980353229)) (lf 141304224751809)) (node (node (lf 810733704834072708) (lf 6346436652957855711262) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058221) (lf 136352327729216) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 140747018207246) (lf 15906676901) (lf 15906676901)) (lf 3391803)) (node (node (lf 88255274414894044026257412) (lf 7379481348182792060968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 1130512367248523272) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 936849888569327652) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 90673421238057828838834188) (lf 139649520484396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513262256791060552) (lf 1130517866685792292) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 135805995245751) (lf 1108015258624950340) (lf 135805995245751) (lf 135805995245751)) (lf 12885450816))))) (node (node (node (node (node (lf 90119) (lf 1144021520621748288) (lf 90119) (lf 90119)) (node (lf 846771849111306380) (lf 8264952088618760306734) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123159329734856) (lf 1107975678689460260) (lf 123159329734856) (lf 123159329734856)) (node (lf 9372063017957968363734) (lf 1153052359779008582) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 42333143932939) (lf 7527046286976412385308) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416639155) (lf 963869282075787316) (lf 12416639155) (lf 12416639155)) (node (lf 6510338127) (lf 7674512142180183867400) (lf 6510338127) (lf 6510338127)) (lf 1157564759124213952)) (node (node (lf 5838921751) (lf 774706002561171486) (lf 5838921751) (lf 5838921751)) (node (lf 16980091037) (lf 9372081002112122585152) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 9076861011850404134926) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 125906229469349) (lf 8264961092519480180776) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 1098963530357309448) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485231) (lf 936838887815807012) (lf 140203773485231) (lf 140203773485231)) (lf 3539325))) (node (node (node (lf 872488965) (lf 13690830915) (lf 872488965) (lf 872488965)) (node (lf 26941189365801) (lf 105564793733166) (lf 26941189365801) (lf 26941189365801)) (node (lf 7986667591) (lf 138004280049768) (lf 7986667591) (lf 7986667591)) (lf 141303956185273)) (node (node (lf 112710479093893) (lf 8264952078723155656732) (lf 112710479093893) (lf 112710479093893)) (node (lf 136902151184565) (lf 9372062981116543303732) (lf 136902151184565) (lf 136902151184565)) (node (lf 193520556818512) (lf 1062950676256882696) (lf 193520556818512) (lf 193520556818512)) (lf 3178765)) (node (node (lf 1543675913) (lf 8264952079822667284510) (lf 1543675913) (lf 1543675913)) (node (lf 12819292319) (lf 13690847308) (lf 12819292319) (lf 12819292319)) (node (lf 108807751456828358694338600) (lf 140749837598740) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359055)) (node (node (lf 12282355847) (lf 123156577386536) (lf 12282355847) (lf 12282355847)) (node (lf 128106595147913) (lf 1130533258238197772) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007157) (lf 9076861023945032040484) (lf 2007157) (lf 2007157)) (lf 878296495940796446))) (node (node (node (lf 1006706695) (lf 14362894422) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 117659421818926) (lf 16308953267) (lf 16308953267)) (node (lf 991319) (lf 17181925444) (lf 991319) (lf 991319)) (lf 141304224719085)) (node (node (lf 783713206178758790) (lf 900805692616146972) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548467) (lf 8265105215404137693238) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 6051198665889813790732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 12684861589) (lf 109961766567966) (lf 12684861589) (lf 12684861589)) (node (lf 565315) (lf 17046683726) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 1153011674626949142) (lf 16040960235) (lf 16040960235)) (lf 3490145)) (node (node (lf 15637749925) (lf 9371765739143089799212) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162573) (lf 85222083657748) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980549861) (lf 140751447654448) (lf 16980549861) (lf 16980549861)) (lf 900812289282998307))) (node (node (node (lf 1122313) (lf 1144052852273938499) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 100067638165556) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 1062977065811017832) (lf 1728715) (lf 1728715)) (lf 9445881521099734106302)) (node (node (lf 12013723795) (lf 9298122869240100470812) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 7896125303430559924288) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 6051198666989325418510) (lf 7047258149) (lf 7047258149)) (lf 3244337)) (node (node (lf 1843393) (lf 136350046027806) (lf 1843393) (lf 1843393)) (node (lf 98531217821732469624815622) (lf 698134917183275016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 8560226081394077073430) (lf 139104127639725) (lf 139104127639725)) (lf 3285391)) (node (node (lf 15772016811) (lf 1116987273641574444) (lf 15772016811) (lf 15772016811)) (node (lf 61028197523471) (lf 1062934734277804054) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204444672243) (lf 1108015263054217324) (lf 140204444672243) (lf 140204444672243)) (lf 13087653934)))) (node (node (node (node (lf 1106053) (lf 109964249645128) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 9371756733043346669614) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 108862053597232) (lf 1990867) (lf 1990867)) (node (lf 2039929) (lf 1153052360450097232) (lf 2039929) (lf 2039929))) (node (node (lf 10537246859) (lf 9150359765465805717532) (lf 10537246859) (lf 10537246859)) (node (lf 135802102669463) (lf 1144013269854961716) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604055) (lf 1153003977105915912) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 100615985488019) (lf 6641611579735509680158) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592287) (lf 13422411848) (lf 4362592287) (lf 4362592287)) (node (lf 16040927463) (lf 738671705970737172) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 125906229436549) (lf 109962437656616) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436416069) (lf 698139315498287116) (lf 5436416069) (lf 5436416069)) (node (lf 139654017663150) (lf 7674737337554715590692) (lf 139654017663150) (lf 139654017663150)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 1135019269370642508) (lf 2483134469) (lf 2483134469)) (node (lf 11215908654132681343016) (lf 9150485876150976970798) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 65426780905495) (lf 135252279517302) (lf 65426780905495) (lf 65426780905495)) (lf 1121531563521933496)) (node (node (lf 43433863667727) (lf 7084369465202851627036) (lf 43433863667727) (lf 43433863667727)) (node (lf 1116998273120780468) (lf 8265006136212335362102) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305041) (lf 936823494653018120) (lf 15101305041) (lf 15101305041)) (lf 3211535)) (node (node (lf 153933104447496) (lf 819741998834958366) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325151) (lf 117661435084876) (lf 17114325151) (lf 17114325151)) (node (lf 128108608430249) (lf 7674737328758622568468) (lf 128108608430249) (lf 128108608430249)) (lf 3211601)) (node (node (lf 126456052433064) (lf 7527055302971760164908) (lf 126456052433064) (lf 126456052433064)) (node (lf 1044949476249747592) (lf 738675560569667598) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104933028083) (lf 129754720993328) (lf 139104933028083) (lf 139104933028083)) (lf 918841536971112478))) (node (node (node (lf 4764852231) (lf 1144031961552699459) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 123156980039726) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248956272712) (lf 1062958374113345606) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 9445872513900345131196)) (node (node (lf 14026924169) (lf 918820091125661724) (lf 14026924169) (lf 14026924169)) (node (lf 1564851) (lf 9150593966940080570422) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 1153003977374351372) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 10551960982613777399830) (lf 963857187447881758) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 136353804124246) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 891813891356016662) (lf 16040943787) (lf 16040943787)) (lf 3260771)) (node (node (lf 101716168319113) (lf 7527172396562072010796) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323533) (lf 891797948303196180) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298276040563618513076) (lf 114361557975108) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 900827139401121836))) (node (node (node (lf 11342520453) (lf 711654508266242076) (lf 11342520453) (lf 11342520453)) (node (lf 9002857885867424759972) (lf 7896071253637961613364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 140753058881640) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304359002361)) (node (node (lf 3557007381) (lf 9371954881531346681884) (lf 3557007381) (lf 3557007381)) (node (lf 8389107765) (lf 963875879145553984) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 738668408778031118) (lf 7852564549) (lf 7852564549)) (lf 3391797)) (node (node (lf 417827) (lf 6420241649148895789096) (lf 417827) (lf 417827)) (node (lf 1035945575462789314) (lf 738675560167014408) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307497500845) (lf 9076861016248450646038) (lf 130307497500845) (lf 130307497500845)) (lf 3162487)) (node (node (lf 59926403964941) (lf 9150548925446248644652) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 137999715532836) (lf 1712209) (lf 1712209)) (node (lf 140204444672215) (lf 140753998643318) (lf 140204444672215) (lf 140204444672215)) (lf 12080144436)))) (node (node (node (node (lf 1138823) (lf 13422362691) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 130852286480432) (lf 16309182611) (lf 16309182611)) (lf 141303956300021)) (node (node (lf 112711552835723) (lf 783712102304301084) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651925142) (lf 9371909858729212428340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523603999) (lf 101164196954120) (lf 8523603999) (lf 8523603999)) (lf 3482023)) (node (node (lf 118208171532423) (lf 8264925058224903012382) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341879) (lf 9371909869724328706120) (lf 8523341879) (lf 8523341879)) (node (lf 16577847527) (lf 7674584206371291693076) (lf 16577847527) (lf 16577847527)) (lf 3293509)) (node (node (lf 1026919682362613892) (lf 8265060171711282511912) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4899512329) (lf 85221546786828) (lf 4899512329) (lf 4899512329)) (node (lf 7852679251) (lf 9076689887159191650340) (lf 7852679251) (lf 7852679251)) (lf 819740898585133084))) (node (node (node (lf 9463472261) (lf 117660831105102) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 9150503890549486485550) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 114359611818052) (lf 999917328870719638) (lf 999917328870719638)) (lf 2072827)) (node (node (lf 9961593105864873598982) (lf 100066027552796) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 516157) (lf 7896107283534492270646) (lf 516157) (lf 516157)) (node (lf 843877) (lf 8560181037701221892104) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 1302683) (lf 9150404802561591132190) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 139651667968076) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904835670185) (lf 1153035863748902932) (lf 136904835670185) (lf 136904835670185)) (lf 3277145)) (node (node (lf 1384489) (lf 9371729710346070769708) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 85221681168398) (lf 5302231115) (lf 5302231115)) (node (lf 139104664576181) (lf 108856349327408) (lf 139104664576181) (lf 139104664576181)) (lf 10603749406))) (node (node (node (lf 1122439) (lf 16644595832) (lf 1122439) (lf 1122439)) (node (lf 101716973740197) (lf 138550143057966) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 140750777180230) (lf 1810643) (lf 1810643)) (lf 2089087)) (node (node (lf 1712269) (lf 1008892084881047580) (lf 1712269) (lf 1712269)) (node (lf 1466523) (lf 139650191573046) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 7674584201973245181964) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 12819095703) (lf 1144001175227056158) (lf 12819095703) (lf 12819095703)) (node (lf 11953832472922519257092) (lf 136354475212896) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68726792478797) (lf 140749837615126) (lf 68726792478797) (lf 68726792478797)) (lf 3228009)) (node (node (lf 1044936279962452104) (lf 918828887218683948) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854109071898132620) (lf 1071941933398343700) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528440148023) (lf 936857586492899398) (lf 66528440148023) (lf 66528440148023)) (lf 963864884029186092))) (node (node (node (lf 1138699) (lf 6420223628153316507676) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424645268) (lf 7896107282434980642868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810637) (lf 1108016360619688046) (lf 1810637) (lf 1810637)) (lf 141304358969537)) (node (node (lf 10537312389) (lf 9298275991627431346204) (lf 10537312389) (lf 10537312389)) (node (lf 12953559221) (lf 9298122889031309770816) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 8781388847497343172622) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 88255274414894044227608610) (lf 7895981175048344272936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575395639430) (lf 85221278515208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1067481769849749676) (lf 140748494602276) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3449251)) (node (node (lf 59926403915789) (lf 9371954890327439704108) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 891802896575283236) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775308983) (lf 1044949469739221060) (lf 136905775308983) (lf 136905775308983)) (lf 12214362166)))) (node (node (node (node (lf 1597579) (lf 112163272900684) (lf 1597579) (lf 1597579)) (node (lf 16040452267) (lf 7379562416274619760686) (lf 16040452267) (lf 16040452267)) (node (lf 16376283284) (lf 108864000450630) (lf 16376283284) (lf 16376283284)) (lf 136905775456441)) (node (node (lf 11611119757) (lf 9297942725255005323292) (lf 11611119757) (lf 11611119757)) (node (lf 106115288719529) (lf 9371954894725486215220) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038111) (lf 140746615554056) (lf 14967038111) (lf 14967038111)) (lf 3211529)) (node (node (lf 963857191810515078) (lf 9371729702649489375262) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575607) (lf 136352864600136) (lf 12953575607) (lf 12953575607)) (node (lf 2023655) (lf 891813891221798932) (lf 2023655) (lf 2023655)) (lf 3227975)) (node (node (lf 15503581353) (lf 11274928168) (lf 15503581353) (lf 15503581353)) (node (lf 57729796874249) (lf 891797947766325260) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662515) (lf 9002947946860493013028) (lf 16443662515) (lf 16443662515)) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 138546787237955) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 11677581358) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 130852286480452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 11745222791) (lf 105563585773596) (lf 11745222791) (lf 11745222791)) (node (lf 1007679) (lf 1008906378532208694) (lf 1007679) (lf 1007679)) (node (lf 843843) (lf 1153035862943596552) (lf 843843) (lf 843843)) (lf 3473693)) (node (node (lf 10478020865789331144716) (lf 105563719991326) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559225) (lf 1117010363385823310) (lf 12953559225) (lf 12953559225)) (node (lf 9150634525732254580904) (lf 7305649325995941199894) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539291)) (node (node (lf 57727649128457) (lf 98967589650476) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053954476615417994) (lf 1062934733740933134) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104933028021) (lf 1044943972181000240) (lf 139104933028021) (lf 139104933028021)) (lf 1144021518340046878))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 9372080992216517935150) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 1071971070926241872) (lf 1827027) (lf 1827027)) (lf 141304358953199)) (node (node (lf 1543675923) (lf 1144000075715428380) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150015983770) (lf 7896107289032050409536) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 140749837533196) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 1581215) (lf 9298122870339612098590) (lf 1581215) (lf 1581215)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590604) (lf 140747555242006) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195245)) (node (node (lf 11745468587) (lf 9298077842039919706156) (lf 11745468587) (lf 11745468587)) (node (lf 61028331806791) (lf 85222218039318) (lf 61028331806791) (lf 61028331806791)) (node (lf 113039213253971786519593014) (lf 140751448506448) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 1144008871808360492))) (node (node (node (lf 13624500363) (lf 92369446043676) (lf 13624500363) (lf 13624500363)) (node (lf 1396180759832092722) (lf 8265060178308352278580) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 14832738461) (lf 666607514862911496) (lf 14832738461) (lf 14832738461)) (lf 141304224555201)) (node (node (lf 1237015) (lf 7527028273677414498334) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 138551351017536) (lf 12685058205) (lf 12685058205)) (node (lf 16443547813) (lf 1071957875914293262) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 99517413531813) (lf 7527055300772736909352) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 936833943771676680) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324303) (lf 1044936279626416164) (lf 69826438324303) (lf 69826438324303)) (lf 3391869)) (node (node (lf 95119232770189) (lf 9372062976718496792620) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 1044925283906158628) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310323415) (lf 8560226107782356140102) (lf 140204310323415) (lf 140204310323415)) (lf 13087801408))))) (node (node (node (node (node (lf 548871) (lf 918844288233209928) (lf 548871) (lf 548871)) (node (lf 1062952877763674276) (lf 98967723868206) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728595) (lf 140748495478820) (lf 1728595) (lf 1728595)) (node (lf 9372063017957968363702) (lf 8707908152260916215888) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 42333143932933) (lf 774704903049543708) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819308727) (lf 12080234548) (lf 12819308727) (lf 12819308727)) (node (lf 8523620447) (lf 1153002877594271752) (lf 8523620447) (lf 8523620447)) (lf 1157564758855778496)) (node (node (lf 47830836371475) (lf 7895981169550786134046) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 918844280381472840) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 675621311187435540) (lf 7986864231) (lf 7986864231)) (lf 3506497)) (node (node (lf 99517413499013) (lf 100066832859176) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028807) (lf 1107970729612066824) (lf 7047028807) (lf 7047028807)) (node (lf 140203773452463) (lf 1044925280483311652) (lf 140203773452463) (lf 140203773452463)) (lf 3359103))) (node (node (node (lf 1409359877) (lf 13691805772) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622125) (lf 9371810776238875213870) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839052823) (lf 129754721378412) (lf 5839052823) (lf 5839052823)) (lf 1153058410315284712)) (node (node (lf 112711552835717) (lf 98966515908636) (lf 112711552835717) (lf 112711552835717)) (node (lf 136901614280873) (lf 9372080995515052818484) (lf 136901614280873) (lf 136901614280873)) (node (lf 141302345490641) (lf 1071957875511640072) (lf 141302345490641) (lf 141302345490641)) (lf 3195149)) (node (node (lf 188437) (lf 98966650126366) (lf 188437) (lf 188437)) (node (lf 17114325175) (lf 1117004865827618892) (lf 17114325175) (lf 17114325175)) (node (lf 13282196222757367775272) (lf 891794094777991188) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408207)) (node (node (lf 15503646895) (lf 9298167911833444024360) (lf 15503646895) (lf 15503646895)) (node (lf 128107132035209) (lf 1071941932861472780) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727597867061) (lf 12348588080) (lf 68727597867061) (lf 68727597867061)) (lf 878300893987373086))) (node (node (node (lf 1543577607) (lf 1117010363385823299) (lf 1543577607) (lf 1543577607)) (node (lf 16308920467) (lf 9150548926545760272430) (lf 16308920467) (lf 16308920467)) (node (lf 794697) (lf 936857584546742342) (lf 794697) (lf 794697)) (lf 141304224653533)) (node (node (lf 1171597) (lf 8265042150715703230492) (lf 1171597) (lf 1171597)) (node (lf 1548459) (lf 117659958689846) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 666609713886167052) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 8117414155484147122316) (lf 9371846796239801221150) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 101165136478230) (lf 15906726091) (lf 15906726091)) (lf 3514795)) (node (node (lf 12416524425) (lf 7896071249239915102252) (lf 12416524425) (lf 12416524425)) (node (lf 59928551661581) (lf 101165472841748) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461493) (lf 140753058463792) (lf 139104664461493) (lf 139104664461493)) (lf 107213658636328))) (node (node (node (lf 9740205152082650513412) (lf 1144052856904466556) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915996881045) (lf 9150404814656219037748) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056403) (lf 1071984265065775208) (lf 2056403) (lf 2056403)) (lf 9445881521099733975230)) (node (node (lf 7748434236364146507923) (lf 9371909845535072895004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 112163071557696) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 6051207674188580175886) (lf 7852630117) (lf 7852630117)) (lf 3309873)) (node (node (lf 123158188507292) (lf 138549069316126) (lf 123158188507292) (lf 123158188507292)) (node (lf 127008023060679) (lf 698136016694919176) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307900154029) (lf 8781587010278994346006) (lf 130307900154029) (lf 130307900154029)) (lf 3482023)) (node (node (lf 15771984011) (lf 1144008871808450604) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929465414) (lf 1071941933532561430) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905775538391) (lf 140753327554668) (lf 136905775538391) (lf 136905775538391)) (lf 1144009971319988270)))) (node (node (node (node (lf 1138821) (lf 963880277192015907) (lf 1138821) (lf 1138821)) (node (lf 1062952877763625100) (lf 7527091332868290822190) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728659) (lf 127553751547952) (lf 1728659) (lf 1728659)) (node (lf 8121147509) (lf 9076861061328427384936) (lf 8121147509) (lf 8121147509))) (node (node (lf 11610988683) (lf 9297933718055750565916) (lf 11610988683) (lf 11610988683)) (node (lf 12282388631) (lf 8265105214304626065460) (lf 12282388631) (lf 12282388631)) (node (lf 6376054815) (lf 828752500516749320) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 118208171532435) (lf 7084333437505344225310) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523358271) (lf 1144024264971239496) (lf 8523358271) (lf 8523358271)) (node (lf 16577798375) (lf 828752501322055700) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 810742502202318980) (lf 9150485872852442087464) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729796874309) (lf 698140415009931276) (lf 57729796874309) (lf 57729796874309)) (node (lf 139654017630382) (lf 8560181053094384680996) (lf 139654017630382) (lf 139654017630382)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 1144026463994478659) (lf 4630618117) (lf 4630618117)) (node (lf 1369121227842879528) (lf 9371846805035894243374) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 135804116164759) (lf 17181376667) (lf 135804116164759) (lf 135804116164759)) (lf 1153058410180968632)) (node (node (lf 9961448981879698046982) (lf 819740899323330588) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1116994424628740264) (lf 105565330604086) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 17248821469) (lf 1044909887320522760) (lf 17248821469) (lf 17248821469)) (lf 3244303)) (node (node (lf 237595) (lf 7896026205547059920926) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 123158993305676) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 8560181044298291658772) (lf 136904835899593) (lf 136904835899593)) (lf 3244369)) (node (node (lf 126455515512966) (lf 783720898397323308) (lf 126455515512966) (lf 126455515512966)) (node (lf 127556839325832) (lf 1130493675953225742) (lf 127556839325832) (lf 127556839325832)) (node (lf 16712114419) (lf 130854232637488) (lf 16712114419) (lf 16712114419)) (lf 86866653634590))) (node (node (node (lf 4764917767) (lf 15033172035) (lf 4764917767) (lf 4764917767)) (node (lf 11363464594523139899412) (lf 9150593962542034059310) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 778267) (lf 1071965573368102982) (lf 778267) (lf 778267)) (lf 9445872513900345000124)) (node (node (lf 1712271) (lf 112160655638556) (lf 1712271) (lf 1712271)) (node (lf 1564843) (lf 9371954895824997842998) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 828752500785184780) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 10551960982613777399822) (lf 10603839518) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 138552827412566) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 936849887629803542) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 128105521160357) (lf 900814488709169196) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472298815690) (lf 936833944576983060) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 2023543) (lf 127555697705028) (lf 2023543) (lf 2023543)) (lf 918828887084204067))) (node (node (node (lf 13490004101) (lf 7895918118056491204636) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 105565196386356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843421) (lf 1071986464089030764) (lf 1843421) (lf 1843421)) (lf 141304359002337)) (node (node (lf 10537312403) (lf 136349911810076) (lf 10537312403) (lf 10537312403)) (node (lf 4094009373) (lf 12885540928) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 7305649321597894688782) (lf 7852564517) (lf 7852564517)) (lf 3424565)) (node (node (lf 1351717) (lf 7379472340983537303592) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 85221278351368) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127393965) (lf 101166076002340) (lf 139104127393965) (lf 139104127393965)) (lf 3211639)) (node (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523156041) (lf 101166076878884) (lf 44535523156041) (lf 44535523156041)) (node (lf 140204444672183) (lf 936857579513495620) (lf 140204444672183) (lf 140204444672183)) (lf 1144013269854871604)))) (node (node (node (node (lf 1204359) (lf 13423370312) (lf 1204359) (lf 1204359)) (node (lf 61026049810447) (lf 9150404811357684154414) (lf 61026049810447) (lf 61026049810447)) (node (lf 16376365266) (lf 17181138992) (lf 16376365266) (lf 16376365266)) (lf 136905775554793)) (node (node (lf 10537246853) (lf 7895990175650529263644) (lf 10537246853) (lf 10537246853)) (node (lf 106115288719541) (lf 123157382692916) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 74771354484744) (lf 15101321431) (lf 15101321431)) (lf 3514795)) (node (node (lf 118209782210711) (lf 95668115193886) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 123158724870216) (lf 4228243487) (lf 4228243487)) (node (lf 16040911047) (lf 8560027921910960783380) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 1026919682631049348) (lf 9371864816135868874792) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 137998104920076) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986896979) (lf 1153030367264423972) (lf 7986896979) (lf 7986896979)) (lf 864776894858919964))) (node (node (node (lf 10000343173) (lf 639043) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 9298077843139431333934) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 138002668585028) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089211)) (node (node (lf 10671480971) (lf 9150404801462079504412) (lf 10671480971) (lf 10671480971)) (node (lf 499763) (lf 109963377180726) (lf 499763) (lf 499763)) (node (lf 876645) (lf 1153030365385375752) (lf 876645) (lf 876645)) (lf 3375389)) (node (node (lf 1269907) (lf 9371765731446508404766) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702576) (lf 9372081008709192351820) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1117020816129425608) (lf 9076861015148939018260) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359067)) (node (node (lf 26940786647049) (lf 7379508371979579588652) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 891797947900542990) (lf 15772262603) (lf 15772262603)) (node (lf 16443662517) (lf 114354578554928) (lf 16443662517) (lf 16443662517)) (lf 13087522846))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740181) (lf 139649654702126) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810635) (lf 140754334302278) (lf 1810635) (lf 1810635)) (lf 14093884496544902529118)) (node (node (lf 1712265) (lf 10469621788) (lf 1712265) (lf 1712265)) (node (lf 2056371) (lf 9298276005921082507318) (lf 2056371) (lf 2056371)) (node (lf 1925315) (lf 9002749775282748817420) (lf 1925315) (lf 1925315)) (lf 3457321)) (node (node (lf 8191210140077751713934) (lf 8265105202209998159902) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 138553498501216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792429645) (lf 891795194289618966) (lf 68726792429645) (lf 68726792429645)) (lf 3309929)) (node (node (lf 1400875) (lf 7896125292435443646508) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 738675561106538518) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826975260727) (lf 1044943977549987910) (lf 69826975260727) (lf 69826975260727)) (lf 963877534184423468))) (node (node (node (lf 1006739467) (lf 756690504540028956) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (node (lf 2072797) (lf 140754334629998) (lf 2072797) (lf 2072797)) (lf 141304358772929)) (node (node (lf 12147990677) (lf 9372062967922403770396) (lf 12147990677) (lf 12147990677)) (node (lf 12953559213) (lf 9371909865326282195008) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 9076536752677232869390) (lf 15638241445) (lf 15638241445)) (lf 3506487)) (node (node (lf 88255274378863047984037892) (lf 8264916056523206393896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 137997836648456) (lf 1646665) (lf 1646665)) (node (lf 1135037413930401964) (lf 101166076166180) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3187075)) (node (node (lf 90673421238059478307651620) (lf 136350985551916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513254010252525640) (lf 1130512369127571492) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 140204310421719) (lf 1062963868517138500) (lf 140204310421719) (lf 140204310421719)) (lf 1144014369366499382)))) (node (node (node (node (lf 1597587) (lf 963882476215304259) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 7527136368864564609070) (lf 16040583343) (lf 16040583343)) (node (lf 134155184259220) (lf 138001998348358) (lf 134155184259220) (lf 134155184259220)) (lf 141303956283625)) (node (node (lf 13758603405) (lf 9371729701549977747484) (lf 13758603405) (lf 13758603405)) (node (lf 136902151184567) (lf 136351522422836) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587295) (lf 891813890416492552) (lf 17114587295) (lf 17114587295)) (lf 3227913)) (node (node (lf 963870386419851410) (lf 7379508364282998194206) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575599) (lf 138551887888456) (lf 12953575599) (lf 12953575599)) (node (lf 1892551) (lf 936849887495585812) (lf 1892551) (lf 1892551)) (lf 3260743)) (node (node (lf 12282306695) (lf 1134999473396236328) (lf 12282306695) (lf 12282306695)) (node (lf 7047028745) (lf 936833944040112140) (lf 7047028745) (lf 7047028745)) (node (lf 16577880243) (lf 9076734923155465437220) (lf 16577880243) (lf 16577880243)) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 139646433083459) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 1116988373153202222) (lf 12148170899) (lf 12148170899)) (node (lf 794711) (lf 134150821412932) (lf 794711) (lf 794711)) (lf 14020088513050675347516)) (node (node (lf 11745353871) (lf 9150449837458353291292) (lf 11745353871) (lf 11745353871)) (node (lf 417835) (lf 12214452278) (lf 417835) (lf 417835)) (node (lf 843811) (lf 1153049057083326472) (lf 843811) (lf 843811)) (lf 3490077)) (node (node (lf 1279055281468424212) (lf 9150449838557864919070) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 17248559293) (lf 15033172046) (lf 17248559293) (lf 17248559293)) (node (lf 1117020816129196200) (lf 7674584207470803320854) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3318163)) (node (node (lf 1333091880732491784) (lf 7896026213243641315372) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1679437) (lf 1071941932995690510) (lf 1679437) (lf 1679437)) (node (lf 16712114405) (lf 140750776483888) (lf 16712114405) (lf 16712114405)) (lf 878296496611885096))) (node (node (node (lf 1237127) (lf 1135043453861691459) (lf 1237127) (lf 1237127)) (node (lf 103916265447573) (lf 7084369478396991160372) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827019) (lf 1107999867945271376) (lf 1827019) (lf 1827019)) (lf 141304358887647)) (node (node (lf 10134659219) (lf 8265105201110486532124) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 1153030365653811212) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 1843359) (lf 123155906297886) (lf 1843359) (lf 1843359)) (node (lf 47834058006599) (lf 139654620758136) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788191944845590572) (lf 7674737329858134196246) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244397)) (node (node (lf 11611234443) (lf 9371864818334892130348) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 891797948437413910) (lf 44535523106831) (lf 44535523106831)) (node (lf 113039213253971786519461942) (lf 1062977067757174888) (lf 113039213253971786519461942) (lf 113039213253971786519461942)) (lf 810743593928343587))) (node (node (node (lf 7453250302387237781643) (lf 9297915703657241051164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 112162266251316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980353181) (lf 828743704423596040) (lf 16980353181) (lf 16980353181)) (lf 141303956119745)) (node (node (lf 2080563219) (lf 8264898036627138740254) (lf 2080563219) (lf 2080563219)) (node (lf 16980091061) (lf 139650862661696) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 140749837549582) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 95119098552453) (lf 8264925063722461151272) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 1044920334828765192) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 1062950678135930916) (lf 69826438291535) (lf 69826438291535)) (lf 3416479)) (node (node (lf 130303739125925) (lf 9372080991117006307372) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432137) (lf 1062939682415673380) (lf 14027432137) (lf 14027432137)) (node (lf 140204310323383) (lf 8707800060372300988486) (lf 140204310323383) (lf 140204310323383)) (lf 1116998268757762112))))))
set_option maxRecDepth 524288 in
private def p28385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138c28085229e6314747984f618a8a19742c44f5f80c639ca783c6a31e0e148a7adcf070d453d5e2888371869a0dc26ccc34d00c210c41b944219b323d5c288834d08420ddc7ad4f5d88ea106a1b8c37706e13d6e03183709d57121c755475d8ef21d727abcd8d1eae10827acc1cb00e53d5e1bd8d848d571ddc3554f4583e613a41e38f449eab00dc0394f2782a6047237cc7890df20b02210c42100aa1084648805f1e4d3d4e2798f329ea314241f283629e5313542c546af869a1aba210cf29192236642108da1869a1444357c3a506e110866cc8da10d5d107620e845508411c3e2fa84388d5f36347948c911b3235ec3578ea51a7d1abe0e98d85024e34540688cd5005e032c6788077009e0d1c5fd8bf90a2606c40d7828b050e0a141088d9f04ae1c6c38e87790ee21c3c357843b016636741f282651b360acc10e833d05b93d3e1b18f4d81663d2e787871c9e93119422f84329e8f032c6784f458a8615827a1c4d300413d063bc870f06b13cfe28985389e7b179426d4f3b80923c922cec59d05b93ce603381290256008c78a8d7b1a7e34540a182650aed3cde3b48f358eee1db26d0cda11af53cce2a285749e630a2c0d84f2f8a8a162a796c34500560d626d0c6251b41178e35c86c48bbf079416e44bb8bc612ec2ef4f2b805610ea794cf291b313a962898ea49e53144c6bd8ea51e4f04a469f4f25868e142c21283649e4704ac68a4f219cce1c6a78fc45f079d3c7676c875088770d142768358887310e422e843a9e37018c7424f19881610da78bc4e31b093c56014802519a9095e285842d06c901ee01d801b00f6095c16e46a18e7e1a82789c05300e53c4627a86230a793c3e3b886ae9e1b0044006811a9ccb003408e436d869a0db2358c7650d6109d602e837084e309d416282708247018c732411f8246005c08f4579807a063a2bbc0df01f513262bc84c90aed1b763b386dc9e1714142924f0981be0472783c6fd0eb105de0b4802d03ea05da77ec5991df93c1607b826e9e0714740d94f01863e39e26e1cdc31dff184c6e0478d84fe1e3437ac7750de93bf628a865d0c0d3bee3038605052610d277cc40d0b45095e12b80fa9def077c0104ee780923b9a1b1c34706c53bd611e82dc9de70b2416c82049de3146426d4eef838e146402a81ae9ddb019c367c6cf0ef21a72775c7550dcb1dc43724ee99db21caa773c34706c63b9603387190eee1a6a771c50d0a713b860b48e5f02f53b7e18583329dbb0c2c19a4edb85ca0cd21abc34506ad3b663bb87189daf116c23583d09dab05a40bb463f8c6218fa769c34509c60e3c1ab4ed18b16077416e4ecf89c60e4c2924ecd8b92193a765c49f065a19a2764c47507a13b1e31b849b0c02199a762c131062604040a64ec382620c5c056814e9d370c2c74d4ec18b8a16cc26d4ebf85e2156c3214ebd894a0cdc75dc7450e8e1c1a328c6370642126433b86670a2a0be423986510a8a3ac275bc4991d6d3ae631a84770b76194a75bc6370cee3ad619086689d6711ec3284eb18c6a193c328859909f2136a757c03909fa098c0e681948d23002c348868e86eb01841ba4ead8c6e1794333845d0b453aae252865b0f0e1d0235ac7750d690dd61a684310a360dd2754c32b0cd53a9e27b81c50a753a9614481c903613a8e27281769d4313d429c4e9f848a0b7274ec5c30c593a6e17383368cd718dc3354e99881611b23b1c7770ec52f065e08bbf08d91c5639f87149d2f1de43674e9584960ab2749c3a11d23144474746d581c20b72349c6930da901fe09c807e8e6b1d9439a436f869a0dba747c34d06e13a161a68e849cfb06c4289851f075d1b0e73e86c29d1b15ec11143e987d23a2e34a86c89d1315142c44e878c6e06cc28c851d0cd53a1628f83709d0714740d84e8181ca046a73fc0df023539f63c487409cf703d407780209cf307741114e7788ea106273ac34d06e939ce1a6851f06e939c628f81b29cdf11c41fe83d09cdb1c44354c7710d5139ae597866f16651c963c487248ebf1dc43af4e698c6a1942733c7790e1d399628f81b09cc7001c00084e90ac20d5c3af87710e211ca635c87428d2b1a5439446db8efe1b6a730c77d0e85397e38a873f0da5397623d83d69cb70bdc7224e598dde1dd435d46658c6e199272bc70f0ef21d4a320c5a705da190272ac5450ae51e0637787750f0115b628785368a8307742b68181040d14fe29f84c70a81394e26884d50b11394626384c90b11393e19c87829c9b02042a98e449c9714543034e4981f21082723c7870ef538fe1758e3e9c8b07741054e438c6a0c0c2b786529c8318c43204e3f8c62169c3204e3d8612163a71dc709066938e638086b98efe1ae271bc709066538d60be82fb040938ce38086ed8efe1bb2718c34f06a211b2717c0e90b4a106a716c23d0e95232e17382e511951d2e0ee82fb05b904fe097813e8e131df4380458f846e09fa2c6c58d099e163a34cc6990e111a36346874b09891b7e3c486de9c57102c20d477d8efe1df2714c6ff1c4f1e243614e258f1e1b2e3a386ca8f0f1e243c34e238102082a710c2fb040d1afe19b86978f0e1e2437f433b890a12244a843398d2e1afa15ac33b056a0ce270fc12f05ca04fa70ec13109120c340a64e1b876e0f3a70ccb3107e22d0270bc309067138562a882d908d9) (ReplayFast.packedGroup 6 0xdc3bc83df0f8a34440938d169a2314141b1871b101f399c1ac47c5824e34423bcc04b1b1e360c6698d13068a1dcc1e1807701ba1c3438886ab00161aa440787c50116040c05782251ae11d5610780b50a522504025805506de06d40e38d7907be03446be850506c61d5438e84490ef12ad607880e68ee700bc3b9494180aa0dbc4a08073006a35024a0c1c71a7124a6494894102022ad2494c105020624a23b8c771041d14a6294820e9d8f12d41ab4ec3805e14143b98ebf9e420d9275bc4191b0f11941e84d419992350469e8d3b0a0a0f7c026802f1dde1dca214c427085236523a6c72f0e2114a63a6805706e6361a293c529096a149a751c427199123161f083df1b25202602b836e8eff127c0ab4777877201fa356cbf517ee11b205ac20f00a61ddc0088023006a1dfc404811d02923a8c46280b50d59336673383548d5b35ec67540b587be01346c68513035e084405a86ad1e1e399c38e8363096a142c6c58cd91d6b0f0c1ab4e498d5a3c3c733871d1aef0d5c25a8362918b3a8c3bb805310121dfc1b980350046083c6778cd31b0601dc1e18d710a260d5438886a9011607cc6c884f30a752026029877f06e61d34107477f8eee0044029820f1c9204843bf828919d60f7c6bc477f841e1ddc01a877f004620246798cc319da0f0c3b9871110171cbc1fb480980a61ddc0088121023a392410780350efe00dc01188091016056446282891af2333c6bb8d0f1afa013403b877301d6002c386477f80a61dfa751c06d0eed3926029836e9c2b395c261477f86de1dc63b8877e9b0f0e641c68d868eef014c7ac805300e6014c1b7820f036a1ddc06881c719d635f46bc83df0eaa11145854d9b8986138c0188cf58ea61e2673387188eef014c1b7820f038e1dda3bfcd8f071e360a3bcc72f07f11dde6be83831af11dd628283631dd20fe23b9c3c31da51dc61c183791b0d1d5628285270ea21d5476c872f06c60fdc0268cc3078633b2046c08d00411d9e72984308ecb0f7c1ee8cf48e9f14640d7474d871a0e046c143738a220dca3a3c51d1df501460288e8e8e8b18ec70a473f80be366a12bc34704ad1cf60b48ea28e7718c475f47398c6a3b32328c6511d6d1cde23a8e48829704c40a5414f8262053a0bac16902e905ee0b4817a82f305a40bc4141825e050209ec12f02790d4e1a2835286ab0d141aa435b868a0d6a0a8c13102a10536098814c86cb0d1c1b246598c66196232bc6330cad1906318864086c30d1c1b046438c62190a32dc6330cb51c2e1c98f228d9b1c2c36646c18e161b02374c7470dd11bf63a387448d471bf4351468b8e7e1a2a391c7670e451b5e3b386d68ddf1dd437746d98efe1b62160c77f05811bee3c486fa8de31e2437847338eca1dca397c7710e5d1a9e3bc86a688131ddc204400b8eee002a262c74f09891cc63a684c488a31cf422846fb8e6e1142374c73b08a11b6639c845088131cc4204468b8e661022160c6fb058108ee374823a83b71b640ed400b8d16002a759c04d1ea13a9e1c48f3a84eb0d3413a4ea58c723be20bbc4eb02ed39c631a8eb29c87124c7614d9f8c6e3ad26cec5131d4d039e09b80e68b4718e42d146638c6e198a333c6370ccd19a631b8668877b0d3c1de41478266051a2a8c63b0aa1193e31a864e8c9b18d4326464b8c6a192a1b9c34d06e5055e09a81568ca718d43294d9985e639026c6c05f1b39361628d8d989af7017c7524d3f864e3b1a68ac6371d951db60318e708e4311ec721420f841e3634390804d0ed933c62058432841f01ec10784211af53356355870c8edb3c74678468f896e160a210c1c71ec9083e2108d7a84130824163820e884301ec69f842100963d1a210c07b038e015469f81271a2a3d541bb84208987138c29144218842361427183450e4201ec6bd81c7024609dc69f8f691b3e10a4308850301a23354065802f19e201dc7a080ff0a421d4c3a887790eee1a3c3b6800b098617827a0c07b0e42015c6bd81c701a233540658cf100ee00bc21084e3068a147c0d78211015e3d043564f6b80ae3a3a79cc07701653c8e01883589e2f145c74747218e4201ec2108d7b0c223da46cf4f158a8a15c2777cf2106c538b61918e2c8e4310846c6872106fa361210fc1c700aa3bbc28c821d043e3c8a6cdc0df1e711c862108d8d0a0a35ec6cd87210e7e1d5c2108f170a41366e03d8f691b3e071c02a84211b1a14141a3836504ae108c69f8289036206ac28c8f151b353c5e78b84209ed301540e38f309e730a4c0904f2383620a1614282dc9e3b032c03d44318a2a10c278ac211023e052405f8cf11ea20f9438e8f0f01693a0e24d8ea89b3b0a4c7414d739e3a148a648c28b17f714740d64359868a138c1ac4bf99c720cc23acc3471ed101ee03d8d728e330d141ac44318cba18120aac05f05263c0a03dcd7b19223c8c21187191b1a0d34210839f037a2fec5fc8063025234fc21882891b3e140c308812b1a2a037c73f815502a633c4022875900ce008c78a8021028601ec12f85768eb3108435186fd0eb23daa38cc421073e06f41a3850500920d9439087190e7e1ddc3ab869b1eda3ce46ce4f6f828603ea7b6c4e10c263c2a7b5cecf1b093c8e6488f231af53d9e23784b29e473c8c0948d3f00be3d9a7b4c42706c93d9e06f828902413d9614481229ec7)) (q (ReplayFast.packedGroup 6 0x1d470781cd0eaa3302143c0751c1e073466082870eab0e5c6fd4287850e330c0e68cc1018e341402280671c2201d4707850119861a843ab871d898637ea143c1cd050e3302358c26101f502ce28083dd0ea901d603a81cd198202cc701871d070a1ac238ecdfb1c2202cc7018509039a330403a8cc300563b9c1ee86b1819e3822059c1cd198202cc023871d1ad902ce669807519ae38240e68cc119b202cc143c02b1bf502ce03a8cd71c12017466181cd1982019c34e8e67050e02cc6714287850e00fc6d28ceb1bf50a1e6398c711bf633ac6d28143838a1ac2059c0c700eb37246618e11039a33046828045042a379469e8d711db21aac28981c91ae602cc03a807719c633147018063024606bc143822303ba34dc0a1803b01520efc06a8e0919b2019c1fb872f0d3d34de6f281cd1a6e33026b9c3e107ca382470180631d2535c66f28d3d039a33040228cc30d3635c40334d379a6e04946bd8d6c9ae3073466083951bf5350e6fd81cd19820e4406a8e089a7b073466080230052009c6d28d371a77073c27b8cf784c20652662ccc51d6533be0308e9099db13c41ab4cd78a22335a675c4f11d693346284802519a115461db855099cf08f414a4ce58e321c5c351806699b3073466083911bf5334e6698d3699a30f747734cc39986334470781cd198237240db8de51b4a35ec01f8bf71ad9335e1d0827499a707340958cc099a3073466081bd1b91332628f81ae998707346608cc31b4a06dc6e44cc5839a33041bf8dfa998737940da81cd198237240de8e0f09ee35ec0ca8d6d04c22fde0928d368eab35cc1b1471f805a07bc76a464989fa0652210c23d06460a520e6cde50eaa1c7c6d281cd04c210843244baf845e3bac29341cd9bca1d5402b871f1b4a073401c8195098e39d427e84210816231620b8453086d1de617d8e448edf02841e941cd8e3e36940e68de48ecf015403947658a1a14ea3aace030196035c0688d051c12338c026838107be1d523acc4f703251d564a08dfa8e9f3a5c3a985228e3f37ec01984f11b92032c06b80d11a0a3824671838d03de0f0c03b8e6c8e3b35ec6f2471b89e23b5472f87188c9319246b646b18a2613dc0d881af032a38b40c94649824e34da25dc0571b410f6601c818e87a70f4c22b83d8896f19743b3403180620d52214c2210a3206ca19ec2210e9d042e70a877281b70c9414a40b5809e1d62025c5ad09b5000e00180b506ee083c7778cef0096339c0278071084e10a47b48cf704ae1c7c358873501b61d940688cc3128233b206dcbaf175a015428c821f036209dc0938ce5006e097c19e8145056603ec306844d01b61284085814902cd10a60018cea8097000c3aa8d8d19ee3bbc677820f084a015402587651675012e28c81b1051233aa001cf21016a0e941bb820f009612dc21480550396144c0d7821101a20f7c25d804d0c923a8c6648b9117260d8438d871d1cce3c3c05981270006331421d8cd7199e188c132821f067a0aca324c04d07be01dc01780b30ef23c3c213871d06c112ee0268d3b1e223d2c1b04429896e012c1078f21039601540688513035e084405a837707be10a40268d430e361c747338f0f0e5e02cc001807708763a8c66b8ccf0c462cf422483f8896f012c1078f21039601540688513035e084405a83771af636341ef84b7199e01341ef8e48896f01346688d8b00ee3d347924429809a36246688eb300ee3d32025cf21039601540688513036209dc0d780b5074a0ddc1078d8319a601dc1e1802f0096231410e8d711d9636442a28d410b12183432a85ef1b2a12dc69e8429097633643b744b789e6072c02a80d119a62fdc5fa8513035e06c4191864880970e946c181cb00aa0344669802f041e0f0c03b8513035e08441bb84b7043a35c47658d910a8a363c69e804b0b05363e27981cb00aa03441d28cd31b062fdc5fa8513035e06c41918377041e192614782dd005e0f0c1aa87111b2e1aa4324808b03d215ca25bc1cb00aa0344669820f078601dc28981af0422364c25b8d3d0096363a25bc1cb01a2334c01783c31b1a36542838d7107ee1cb43958e670ec612dc1ab4d3b884e34ea2c1c0770b0535de18e8342928300bc1e183f70e5a1cac7338ed91aed160e1e18940896f12dc2c14f39809a3acc10a8f4c9e4708f41354f21816a3bbc1d44f1d848a3a92788cd3b19a2012c79c4efb83ca136a72bce570a4d231673988c49a8701347598361084e350a294ced90a51160e10a85829df3133c2b84eef80aa39ca290ce570a413b0e2248ec29da7170c20b40ff81fe1a42766c74d0ee53b2e2748077005e07cc736c08b1cda0d5a761c43f1699392603b83c31b1f02cc355872b07ed35e625081669a83143469cc4f30a71345e27a850f0c2e14e2689c32705b93446729860a9a1f014c7844cf38a2e39d266ac265082d1f1637d86b68eab01c405a475188de1062294c751098502d610780b50a5201541b7875519ce33bc66a8073006a00dc6768cc31a1e1f146794d0f809e3b0c2168cf71e6233aa66ac1c719d51d5610780b50a5201541b78755039601cc01180350a2606bc1088779006e1f124a0c0b319aa0d523e2c51303961f14788841c8f8b049c68747799a7a34ec66483df009a01dc1e18e4901651d5602a836f0a5202d4107894100961d540398023006a) (ReplayFast.packedGroup 6 0x4cc22d8039007e0f5c3c98c3d174e2e0c5ea83c703e622147f2818301da26e27f2c971037a3f866338fdb8a2606ba3c9c45b08d60f5c016803905920b6410587931fc22d940d784ff0a262e840de8fda9fc307cc7f08fe3878e26b64d6846305a206bc28e866b13be16044ea4fe183e62dd40d78513187206f44bc479380461e4c3e68f5b838230623e6c3c70f9713a47a287610f4b1c541ad4793836a07145d085011fb500b616482d9041604dc09c8fe3005a05bc7ee8fe700423f841a68ba318de30ec6268509005e06d40e181c5170231941bf804900ce3d6c2614087819e088a016cfe305920b64105813705a204e47f88ff71fbe3fa4016822300423fbc7ef81330f262e8c5ff8c3b010e0f0c3e68c5b18ca03347f281b7170100b67ef813702723fe43d28bff005a008426987cd035e31940da8fe48f4b1f2c09c8135018a04dc09c87a500413fe63e58139026a2e9c7fac215018a2e2a7efcff51fbe2e8a7fbc46b08b60f5a7fac1ef03e62ffa7f9c139026a03127f8c2c905b2082c235845b18223fc45ca4fe385920b64105846b08b63f8c6088b951fce3fc61eb8beb03ea3fa41e38c0a9fcf2e5460882c905b2082c235813708b604e47ee802107ae302c0da834d078e13a40178c0d1fe2201c1ab80710e2e2dbc3518fe69fe30df41bf8c0f03a22dba7eec13702723f727f7c0cf0fa53fb618683349fd304dc09c87d100411f4e3e983c507822e6a3e9cb9f078e30d23d2c1350fa61f443d280ad176a0f1c5c54fe385920b64105846b026e116c09c8021099a0f5c7f18ba31fd22ffc0c98feb8382309a7f4cc3b005e133428c81ef0fa20f0c62d87cd18ca3f940da81b70a760e9c5c04fe5987613c40f7802f069a31343df81cb17020dfc7f247cd869a313461d837d03721cf43e687bf0da601c43508b811fcf01240334fe39fc63f827f2c0491b1d3f8e0f887d89fc313347f081f30fb13f865c8819303822e623e5c13702721f2c0104fdf83e22e427eec021099a064a7edcb9b007200fc5b28b8d072e366a39cc47705fe1ce27ecc26303213f5e04481409fab0fc40448e1502813f4e27c84169fa338ec3214fcf893a17d408b84369f9b0c2413d83351f971bd43814fc98c763f1e2a5846c9f8b03e47e1c5c308393f06087811500413efe2438633025e1b627dec40b08793eee20584189f5309a47d44fb983c6088a7dbc5b50b8e136a7dac3b30756144473a4fb38e521292052c0a5028d3ec6232845f086d3ebe6fa8cb906fe37f27d6c4790cf216ec7d5c3050c9d3e2e23f8f8a83f30b8c11381f89f5313f40cb4fa786563e962f68fa38936199a0fcc1d903f138561da8e149f431a642284f9f893219cc7cec32b0cd1039e20980e69f370be47344f9988aa10da7cbc31b092a196a174c2e902e2094a7cac4fb03253d060748f409d1b09942e64e7f8512017c73f46e181563a3210dc6e104353e4e27d81909f2317bc3334f8f85821bcc13d46e18d961b827c6c4fd09f6194a7c5c3051cd13e2633c8f878b7a193a2e8c48d0ba13e1618786589edb11cc18184990cde0c9c73486670cd215947b64f7f81323dfa7c1c1dd0656088a7c0c5130a6d3dfe04780209efb08f41374f758b763dd271bce371c813dee24a8e909ef30ccc38486429eef106c23283d49eeb0c0c33c84730c9d1e0617687811c813dce37a86c69ee3016c1114f6d8a2a3ac22e8c5d10cb1054624980ad02a13d561028f5189f606527a6c2f30aa6190a7a5c17d04d93d1e20584349e83169413743eb876a0faa79dc05b00413ca6050820a9d173a2c1f54d118a2a3442793ce25029d3c962c0865a9e4303b409f47818f0209422a7c20b00fa153c1de4f1185a6081a787c40b082d3bbe16782069dd703a420c4eb58ab623c2751c5d90cb13a4618a85d30cb139b605f82229c9339443b246b38d6604b270ac3c90e461af2709c4fd032138461de846c8d671ae43594e0f840a07842b84d71807e35c2704c03f031d380e07e85cf052926c64d8858113f537ee27b81909bcb278c592808911ad37264ce8da5815a26026d0c06106dd3656278871e9b2713dc01c81929a7b13d469e4d8f9dda1c7a214c05b0851016602c8f269ae3038c07d4d6d80523bb46b94d438852088408b80c49a7b143430f85389a7712643334d0580ba3c5a660c02b06b10cf602d833c97ef134479441cd804e0e5438c4075839a33046b88e0f1bca35ec6b68bf71ae2383c6f28dc9039a33046718da5036e01d46fd4ce3807e34ea03acd711c1e379469e81cd1982341402280750da61a841ca806680eb01d46b88e0f1bca363c70984ef1a7a07346608d051b92011438f8ce31a8633926c8c03d01b1363e27a81c90c463b8a6c5c1c50329362602f82890361360e01f84fd04d206526b8c1cd198237ec01580750a3235c4701806306e2138c68280451b9206f46724d719bf60734660838b1b9206f468280451ae135ce272871e9ae300ac69bc4e319c91e263c4869c99b31c0419a4cd38dca08ba662c505071600a42728c7299871394280874f0e3d1d56012871d808a019a03ac71d00e90a1e0e08f6480eb1d541438ce31c2201d47078501198607346608cc5008a34140678e09021637ea662c755039a33041438ce3004a330c033471d8d421d5c3aa8e1100ea383c2808cc30e3931ce78380668eab))) (q (q (ReplayFast.packedGroup 6 0xb461d8023174607345ff83d5807e0d6e0958bd2839b06dc6ca86d30d420d6c63281cd189a01241bf806686b706dc6ca86d30d420e5c3aa8cc3177a1d6c63741cd836e365436987150d423d5c3aa8ceb177a335c62d4005805a07340024177806e1062002c02d000a0d6c0bb83c716e905de0028177005a0b2416c820b06b60f5478b8b7903e6137c5ba44eb80ee022a26fc46b08b60dec1eb89cc87ab0ddc016800506b60f540678b670b222dd21eac1f305920b64105846b08b60f545be83c513b50d6e5b281cd806e116c2348418800b05dc0168023000a07345ce851706b62e840de84df1fbe2e4474783770e362e6a26fc03f02562e321adc177000a07345ce8517005a116c749835b007e3eec73a435b800a019401680231fbe2e4427581b70abe0d6a0e6c00502ee00b401184df1742143434681cd06fe2e6a0e6c0230092019c34e8e671d2e07345c884eb06b5073601f81cc8d1b2e8416482d9041606d40db8b91173206c427b8191053614e21adcfdf1daa2e42002c177005a008c16482d9041600141ad868d0dce137c3e9c75b17751f3e1bf8c3889bf012426f81bd0716141463946e78dce30e41bf85908dcf137c0de838b0a0a3c1c3aa468d80461b9c0f9846b08b60f5c3468c308dcf11ac22d85171d1e0ddc1eb86e7019e1f4a373c1f30b221f3c61c8211037a08bc3aa86a10dcd1f4e0f9868d17691f3e2c880451872137c0de81af1b1e3d6c5f9435b8fa60d6a2afc6d10dca08bc1088ff301b10d6e235845b07aa0b2416c820b03e6276a002c177005a008c2af84eb036e1f3c00280491b1e0dfc1c28c34800b0194011800506ee0364682835a800b06dc275871f0da21aa40f98d8f000a1f4c04547cf8abe06dc275871f0da61a840bb802d004604e409a8e930f9e363c3aa80490e8a2eda3e7c38906b706dc275871f0da61c54011835b18611f3609980ed11091f2e22d8469083d1d6e09c81350e8b0884062455f8abe07147f2455f82ee143416482d904160cf40d8855f09ee37ec29c8d9d05360ddc5d98c190b230f1c765455f97de35ec0948bd684670b542348f3112e105de016801305920b64105846b08c6116c16a84690e8a05dc0da855f036e06f43ad82331806319c2c88c288eb70b542348b9117422e642c8c4f70a263cc44d6423388b611ac016846308d21d1416c82d1046605dc0da855f036e06f41eb82230046004c164820b03e616443ad87cb078e1f4c66b8c308f97118c23487cb17e6306461882871e621d8621b8e728eb730e4346c3c713b516462c88c3909d23d141e3837f0ec21c541ab45918a120d1c0f985430a261f345f78c1909ee13a47a283c709b61d6c3e785910d191f3628982d508d235ec79887cd09ee26b626d89719fb2168a3e6c46306ba11a421e8bf317ae30141e3842d13ad157e4b88b6505b200b416882330446157c01187cd16e925c616c82d10466158606582228abf032c5c1417785b208cc108802d0592082c2af80230ac205dc5b2803917363f7c5c884e912e11d7674b86e282ef07cc11786e30eba3a5c7a2817716ea00e45f9456188d6116c5d38b8303e60f5c7f18c3c8abf08cc108802d004615847ef855f09d625c676a879399a61b422b0c2d905a208cc111802d0592082c235845b07ae00fc1088023026a15844b889ad0f2607cc11786e30eba3d145c7cbcb024a2f7460c89b185123c323c9cb9b06fe1e4a4d6c0670d3a1a7c73386e5045e07cc0e6cb9b171a13a40e64971974e30f40f983c712e2070461445618ac2011c0248137026a26b44d8811b171e37961448c1c971f011c4d882871bc926c62a18b8f13622f726f2c543173230644d8c1f3078e398a4d6c0470092313c5f382871851158602483770f26158413a8c4e8f270ddc13a8b9c8ac307cc11786e30eba3d1461882758a3e09d22afcfdf1722300c11786e30eba3d145f942338f2626b4119855f16da0b2416c820b005a3f847ef80230ac226c40d98de51fcb07245f74de580462db44d881d517fa0a245eb80471bca019c1cb8bf29bcb140426f846b08c6116c234869f0d421b943ab8fe70a462eb41bb838b04ea1ab24d8c4ff0a3e144c5fa8bfd0092137c1c58c728ac304e409a896d042a03145d6455f96da06d40de81af0a262ff2119c9ad046606d40db81b9035e144c5bf42339fca0b2416c820b005a1e4c7f085431fbe13ac0bb86d10ebe15841e286e51fce157c11983bf1fbe04e409a89b1018a2ee24d8c2c905b2082c197863d0266118c1688de5136219ac74386690bde12c43444fe5935a0b2416c820b005a1e4c7f08fdf17222d940db8fe5172213ac01181b71daa3a5c3a98fef174207245cc4fef8a02148c1cb8b9a9fd32e340928b8e9fcb0b2416c820b027204d47fa896c935b0b2416c820b005a1e4c7f08fdf135a2e447f281b503723f6c5d04fe589d6150c0118ed50da21d7c37285610fa603347f38b8a935b116c235802d07ae0b2416c820b0f263f842a18fdf135a3f9427581770da21d7c3728f450ac21f4c7f380cd17693f9e10a822e9fcb2fcc7f1c3c700da25c24d6c1b5135a3f8c5f949ad836a06e44d683c71fb630e24d6c1b513593f867ef846b08b62e9c6018fe507ae30f41e3897103723f827f2c4eb174e06d40bb86d30e2a2e9c0118c3d06b70f1c1ad4793805a0b2416c820b08d6) (ReplayFast.packedGroup 6 0x350426d86230c3a168a043ce5f19d500c613a868d010e2e845bf803119820d3409b81390a3e008401f8c3917fa06dc6ca86d30d422da41b88754998309d40438b7f02562f42018c275010e00c46254c6993622f8a018c275010e2dfc0188c6717421a3461c837f12e22da60678bba810f144c06782d900620b4411181af05b20b2404381c5040906ce012802b1735021e01882d905a2021c6608c69000a0ffc2798e93026e0b2423182d105aa11a409a8513035e07240d98537068618645b44cc198d204cc09a840102cd31a66348c7388b611a420b4c69819e31a2637cc0317ea14247734c6d836e2fba634c2d900620b44111800509e615d426781af05a231a400284c90c8a0b240998135080607241a1816698d3001426484f30aea133c2dd85368da307245b8461185920b5428981c50a7237ec7ee81b10b7a00fc14d826e806300142a286110da200c23e9c029004a2e4238ac5890cda3e42368c4f31e6615cc28682c908c60b4422d858907fe14dc336864f0c2e199a119c1b71b2900c6002861104ea1a345d08b7f18720094119803117fa365436986a10da21d543e946d186ee0dfc78b8c4a80632dfc3688031008a1f4a018c4fb1e660efc1198c3900ce1a74733835709da31a438a803117a11c5601f8fa8846715140da81b717fa308c28c84fb1fba08cc00984da8c23001413a82d90592081438a8611174231b40da8c230a3236240948be298db1b440128c6f0a2a3d846364c6f89f6151423182d105aa11a46358c6f18960d3428b8f1709b616242d186670c8a0ffc2b84c6f80923b9475346118a1a00142a282c905b2081423182d118de31cc308846908b600b2639c4630a1a13ec2a2813305a204d429b83ff0ae21624333866f0ce2059a637c50d000a0b2416c820509f631bc0e2853898df116c2348617082d1d762f285888e2b09d400282c905b2081409c813708b611a45bf87151d261d725b4c433023a0a523aecb790a1a13ec23184690eba14e45b48b87086610944224b698c3a2dc23aec1cf16e11b461bb8f1709fe2de41bd8b7489ff0e541c48c3084eb13fc13a83771e2e0e7c637427589fe0ddc3468b690da20e5c1c58b9b186230f413a81bd17e62ed40f78d730eba3f9a368cb6909fe0ddc3468b6517062db40f781b91ae61b443728fe716ce09d4637cb7906fa2dd25b4c4ff06ee1a3416c82d118e62e0c5ba837d16f209d45b38223042a2da40da8cc896d304e409b834d004200fc5b4813318dd31ce09c813706ee1a340de8397071630c41a6802104ea00fc5e58c3d05b204cc1688223176a0854637c9811136060c0768a0698a70d6461e4c519ec63acc5da4c2f808e2f7c6f2811a97bb30c44d68bf2972b04945ee4b8597222e744d6c049198925c603b83e51e711d1e28a8f608c23199c2c44521837235ca27fc4ff16ea1a340de8521173618442934715804200fc20c4611804a06f43a987571d2e1a846b9806717e604a40248c1917ba0a1c6184521800a183430986110a410a36146811a8a43116c2348c19187e310c38a8c4089ff1a3400285210c1a184c3088747037a13fa3a3c45b08d22dc45c28b89170e1c5627c85990c8a3a3420c44ff800a1a3429086110c2618344d68cc10e1a399c76c87531ec613fc38a8747088a25c23a3c74718a1273e28c851d18e91c5638a85170a3631d227fc68d000a14844d68cc11cce1d4c7b186110c1a116c23484ff0a0a105c38a874788c611a46278c5318aa19742cc8746935b00ac271878892e301241b245218a4206f44d6869d0d42399c3ab89711d9d26b629081bd09c6330473387531ec63b3c3738f0b09fe149438a8b9d189e314c3aa828b08522eda38ac46308d204e473a8715086e31d45d48d430eaa2f0a38ac3750e2a3d840948be68e2b04a45f44525985230b47b08c2e8a43138c5b28b71005e14940da81b916da1484385843b16d2360c5c245219e622e1c28185208a4b14942818b871e6207045b68d730da61c544b84525805e138c67a852492e3140c28084ff09c63cb45c18b871ec22e223e6c5451de11a363468c088f97035c1d447a5869a0eba346c137026a1a34144811a8d1b2f6434687a5026e04cc22d846919aa03ea346cbd90d1a00dc3d2c12717891a363468bd88dcf140c30885248d1b04a45b74591899e15d2274c4e3181507360c3820482f706d40dd8c0919ee2faa066c3c3104d010609b81391e8500b630f8416800b00146058005172a3044016804103ea2fac01c803f16de04ac5e2404188b611ac1eb8005172a30441e3802d05920b641058041007e30243e58bc504c61f344dc404188b611ac1eb8005172a30441e384e9005a0b2416c820b019a2dbc0208c09026a39fc0948bd8819b2fac0998885004600dc5e280ed02f61e94369405186ee1f347708356800b00b416482d9041611ac22d800517460f5c61d81cd170200e47ef805100de31342c88bbd019a316c1e183791399164606b8c4d18b60de41ef89ce80a3001401681cd170201440378f1680a3001401681cd170200e45ff8fdf18762e8c0118c6f00a236542c886d10dca1a34632838f18b63f9c0668bbc8d1b001401681cd170200e45ff8c3b174601440118f570b21014616c82d1036a06e46328513035e0e9402882228b233654369871519d6157e06b8c5a89bf14046cd41cd800a)) (q (ReplayFast.packedGroup 6 0x158402880410a3206bc10880c50af603346188cc50a0a013403b83df1e9d033609c813706e60084062846b08b60f4406643738ac21a34028800508d6116c01883d1008214640d884df067a031416c82c9007208141b983c30ee61c4438b872f0d260fdc2908bad07be2fd22b0c0310082146409b8139069a2f3c010437380720dcc5e6806f12dd0146002846b08b600c41e880410a3206c426f833d0d1a031416c8137059204e461c83c3005e15841a68021007200dc1028bfd17a207bc2788051071a27322b0cbbb187204dc09c8c4b06f20f7c40e89d7160d137e28c854508c60b442b040c580821464002854508d6116c1e8846305a203140d884df174215862798d410e2a15c226fc68d0082031419e8b8b0a3206c40188b9b000a04dc0998139026a0e3c26f84fb00720654010834d173a0f7c02687750942059c14b8b9889bf2e6c1c78b8b026e04e45c881b909be00841a68b9d07be1f1a26fcb9103722e6c01b8b8d17323cc45d485031b35031601881c717310106235803108b60f4402082c905b2070c102800500da2e52020c8c300621a3409b813909be01045cf8c59018a0d346648021042200e410781b90f261482062c8c30082316462e8031186a2e7c3468c4706fa25c4062404180620b64168872b007201042b0472b8d1a00c446184df08d6116c1e8800505b20b241028b950e56147c5e7c06f1d1d1cae235845b07a21cac4ea8973179a0f0c5c881b917412f3661c81b917e51cae3958bcd078601bc4e68379071e312a5e6cc3107ba30f25cac137027200844bac4cd09ae15d226fc1e912ea137c3eb497580723f7226fc37309be0e3c5d081ef17f9137e1b9813708c611a409c89750f7e0d3428f8021006e137c0f78bef1eca2e1e79884371ce9137e5c88ba1174e2e340dc84de92eb0dcc09b813906ba25d45c88ba10e5606e43e3898913af01bc010497583de0f0c5fe8c031d9a1d12461c03105b20b440e585130ac315840d747d7973e07bc107437386e62e6a3dfc46b08c6116c2348b9d03de1ab23b1c66d0c9d1a3e036802086e707bc5f9428787be2ed213ac039004103160658bb8810704dc09c87bf004100c6018808316fa0a1c3468b9f04ea0dcc16c82c9179a081406281c91841031610781ef188e03142318469184235ec798843d17c2317c2168974818b06dc1078c2119c635ec5e7812517c1020e06281b301061a3413a8031050e0dcc002868f0e5a0f0c5ce89d70e551cb661883dd07be30f45da85450a1a08842c5472b99aa2e72347c0c5050e1a3c5ce83850d1a00c413a83730e5614245d3875b01b11cae77381b717222e646718d7b1fd11a3e0628083077e1a3413a8031050e0dcc00283c318620e143478f53187a33440db872b17e51a3e04183c30d1d1cae60c8ce31af62e52347c2c905b2081409b81330272235c41c8021007e061c5e580ed150d03160418b6507862dd2041c0050d1a09d4018828706e611ac22d808316ca1f5c5b683d116ea03147a9850d026e04e4413802102fe0dc45b840c596f20de40178139026a2e0c1ee850912e21d145b3872d0e560314733876304221a3c1ab47d78d1a020c5b2828716f209d40188373000a0b64164846308d205bc0f78205118606d45b885131af63cc45b5843d170e10b43eb837113c20f745c148c381060b2416c816f040a2d9434681ef050e2de413a803106e6230c5c183dd0da225ca461c2c905b205bc102868d000a09d4018828719a60dca041c28701060e141c88c3081071a340188275050e0dcc0418b9d180a06dc4618b9099ab0f745d34c05809206cc5cd80670d3a1a7c733872f06ae1d1425a8ba71dce275e1ef875b1715020e346827500620a1c1b9800508d60b64164845b004a020c0b781b7010e08141e88c311ea6334461e408381061a340188275050e0dcc002846b05b20b24231845b08d22f3410286ad19aa06d46368d7b1e622f5c21e8c05085a3b5c4eb4cd599a2300c669ced71ea5331661e833d1769330e35c8f20979b00c43468275050e230c1b94b95972a2f2a461c3ab1b391d161ee83f681071a340188275050e0dcc0418049008e2f7c6bd8c1c81071a340f7803104ea0a1c1b9808317ea30746bd8ce317be04945e64083868e1d141fb872b1db20d8c28480828e8b0d1c1ee80838d1a07bc0f4827500620a1c1b9800508d6116c1e88f53187a020c1aacc031852338c5ea4083804a04cc467808301d60d54386882300150dce235813708b604e409a8ba116fe3164625838506e61d140f78bfd07a20eb44038021007e2f440928c6918451d165d08b7f18b2312c1b9838508d604dc099845b02721d145fe83d1075a230c4e68807004200fc0c38bd101da29ca3a2c37300920e140128139026a06dc668806718ce1a7435384eb0e8a2eea1b9c3c318710a1e346827500620dcc62c8b7f174204e409b834d0042008c61c808717fa00fc5e88cc1027204dc1a6802100462e8462c808717fa0a1c6114cc1824a2f8a043c391010e08ca5b4c5ad0b451b4e0e4837086e700c423184690da607247b28f31086e3ed41b946d380620b2416886d30686116c23184b3026604d40b346d3973200c4610803108d6116c1e8851f18320f0c22d84690da600b459846d3800a13cc34682d90592183429c81c5040a276c0f78bee86e313cc16a84690a8a) (ReplayFast.packedGroup 6 0x2eb47598c028e1b1f4c4b98c6f03de0fda347c68f181a2ec46078c150a021b9e1f28ee68abf0dc43e98ef30062010c0bd80050a8a157c3478c0f1816019c271869d1cce0d5c2c583bf098e3cca2afc37102f63bcc09a83f712f224040f78dc917590dc603180308107019c3aa8082835b145c2c5417b800a06d40d683710abe13ec05a8031001a0a340ca826100be05ec0de8cc117a105ee0d68371036a157c05a803100be05ea2afc55f181e06ec5f5455f837a06dc5fe4371835a01040da80cd16de2dfc05a81b916d905ee0d681b517b2303c0dd8beb09f602d4018800d02f604945e2428d984606f460441ad836a157c05a8041019a06b4373828c835b06b40da84f306e106b60d686e7836a157c05a805f0061071e14d811e835b144c2af81b5016a00c400684f3032a1b9c0e3853905360b64168805b044606b2373c1b509e6157c05a8031001a065400c82d905a20b5423482950dce016c0d682230a8a136c2d885a28dcf06d469c40b5807a02d22afc041036a144c2af8b7107aa2e222afc1b50abe2fac6368513180e0f5627983d48abf144c27981b5036e302460b83d58c4a14e21adc2d905a232447b88f30851b04a45ed40b589f6080c0c9404180aa035c068804080eb14542c5400580ea316c2af835b17fe00145c083a718ca02d40dc8c10816b157c03a8c5b000a2e041d18c4d074e31942828c3b06b62ffc2788377026e04d41ea870d1cce3b643a980b50dce2f946388053051a309a1eac55f18760d6c5ff84f100660e861bb8718800b30ec1ad8bff09e200cc2af83770f120014626804918760d6c5ff80330abe0ddc03381b71821001661d835b17fe00cc2af837700ea316c1d08c6503760014033835b17fe157c61d84f100660ddc3c4400582562f4c1a68043085a00ec002435b86b600e41ea8b8086b71f5c632835b19c6309a1adc55f0fae319403a8c5b074e0d6c5c047d788b611a420b87d717023abc61347d7826e04e43eb8c4d069a008403088c28faf1f5c2af8049187600ac1bb8d368abf157c61d47d7837a30422afc7d71822015402f8b8117ca157c0de81b718ca27345ff455f8fae01545c0802b1822018c626855f0086003416c82c9026604e4033869d1cce3a5c4df84b50a0a0d5c63283bf1b3a2ffc1038ed501523f7a4dfc7d700c631342af8055170200ac02180670d363b6402f80b517c9241e06a83d68abf157c5c0837f189a1f5c00c800d0859157e03a855e8faf01d462d877581aa00c2216c1370272018c0104075937e2ef403a8bff120e2e8c1f6846b05b20b24099845b027230ec1e78033085a31341ef8379040e30440548775001a2e040db8c271dce14142858c6518e20724798442d80ea2ffc61d84f100660fb422d846b079e26fc5de890717461dd45c08391008a10b4672477585b20b240998139006a081c054442d836a01d45ff81bb18ca1f5c613427589e200cc7768ed480eb01d42168b8100aa09d41a68c3b06f23132216c77500eb01d402d805500c6017c5de8be51fd630442168b81139b309c671812517a510b65c08c65037a31341ef83ed075a262203ac907174600f41f68137027200841a68c4d137e2ef41ef880d00ea070c0e283ac80eb04e409b8907174600f4010834d07da31345de83df01a2309c7988075085a35ec1d6442d869a31342318469087a2f942168834937f241c0638ba2920f02044838bbd12df016c0184275826e04e413a4907920e2e0404080550009241e05583ed0102019406c48c382522f923ebcd7b0a26118c2348063170d1dd61c88c3a8e9f12540a7472b807e3f7238ac2f30c851ac617286a99c861a9671483348d1f303c1c58c0c8d1b13ac1f083df189d15860318cc88a431b7438244eb88d6118c22d846917722f041ee8bb689bf12547bd8e251d890fde5c28ba086e73d8475843718a1e187429c41c7803214341b840cd8062033402d8b66819b00c4066806316f1042e47d80ad12e50336018805f16d6109c231846906ba10d45b28b6f05b20b2409a80cd042208545c1810b04162e040f98907015a2782085c5191e5d0336018805f16d6118c234835d086a03340d2810b084e2d945b782d9059204d41058b8103e626fc080890682170b6405582d1044600c40cd805f16ca2dbc021800d038e042c0f78f9516d9042e5ba837b16d6109c231846906ba10d44e8810b1ea60eba0e3c2d901560b441118545006206a40cd805f16d6109c5b28043001a0064164845b05aa11a40f4820509f63bc40ca810b0ae23edc2d18f610c9d042e1df8b75005e0dec27586a50d523b643888ec706c90336018805f16d6109c231846906ba10d452240c58bda10ca041c1370266009c3e986b117190146258864e8063010406b8030808300c4002846b08b60f44020851900a2020c62c81cb09be06c2041c03100a2001422d8469018a020c27d8039032a30847578261083d020e028868d0082031401880050a8a11ac22d83d105b20b2423482050fae083c0dc8083006e15d427c841e818b00c402881c718410146018868d026e04e40628051036a072c0e180cd069a1a3a066c0cd18722ff462583c3005e07bc2788ed506f2397c1ab40cd88d6118c22d846906e603343b9810b0e2e141434985210d5903366188bf30a0a1484272874e80a301442b080cd06e70e0c1c78c30819b)))) (q (q (q (ReplayFast.packedGroup 6 0x4279854500f615c4050857280f7000428680050a8a0374024802309e601940bd81330272041c1aa80670d3a399c2c58211018e3bc411780a90c220efc1e6835b19da0d5c5d6807b096a05e21adc04902f6019c34d8ed9000a0d7461a872d1dce0d8440687c70a16108c29a8c410862310a117c04902f6019c34f86e502d207a411743558032136a083c50d0a8a136408340dd800a000401180dd021700c4279850d0032151426d82d508d2042c6a083550b4616c42d68d8b1de615ca1aac4f30a1a00642a2875d09b5042e2868545021600c206ec04902f6019c34e8031068e05a4000846b08c6116c234896f00be0d6c25a84bf0a122e9c5e08be71b1e01dc34880dd06a90d6e02480670d363b64773836506b6109c5f3435b87ca109c5d5428b80b6036212bc34d004610b2118c3bf04ad05a600080051812144c0e483d5182d008e0068023000205ec16c82d102d2144c11884ff0516088c0d781c9183a30a45d985090dcd0d6634e869b1d2e3b641b184b50a123b54601428b801a0a1e063803084630004289800d0062004c00284f30a8a3bc411885450026041e164845b0b120dcc08342318ae2029c2b94169825605a2005c469001a1444009800508c6002a0b4c001001a00c4002803b0a22004c2318469178e002e0e48d7b0da60d6c3b0400180020e7c000800b18720e4406a8c58811700f401040018002002c09a8169069a10b40458c23008e31a2045c001001630e40b4834d085a00f45fe84f1011505a661c802b02f600140998139189601240b48bfd040600f405483bf079a019c62c869d1cce0d5c06384b5177605e61ef8ee682d330e42788049011700ac0bd8ce480030004005817b011605a4006803b007a0a1c1ac875b07ee138c67a8f630986149c6018bd50a06183463a8c2905163c0c108870b0e221c5c3728693046205e41978e9487ef04d45c74359807a00ec1a6817b000a0d645f98bcb176a139402280670d3a1a8474b875702f2148c12685030a0230fc62083f718790d660bd8359026a1c5c73386a30ea6019c2618045008e140c5d58bc305263c321fbc5450b3213e477842878016022c0bd8c0b09d2031c5d8804519c905a600080b3869a10b2045c001069a008c2164001801605ec00280010116008c015802717ba2f2c27d8203032e098460c408b850e02cc0bd800507ee0124033869d1cce12dc1df8169011512de0bd804900ce1a7474b8e67000a04cc09c80a903d2080c39e835917e50fde0bd8005026604e462383cd019202a45db81e9040601145fa80670d9e1cf2143c17b050e1a74033804906e301140638bb6850f399c1ac817b1862141477380c7050d02ce00285450132026c01e803b02f604d4059869d00ce01240238bdf13623072059c17b000a3a5c4078bcb17e613940bc8575049a13e461f4001801605ec09b8135000202cc6278c311ec61d5c3508067008630ba059c17b0092141477380670d3a1a8473387570166314a12bc1e9015102ce0bd800507ca0f747b189ad016600f45ee40b3811604cc09c8bb501520324101820e81170f3461a400182f6001409981390002008c0158027187a30c45ee8bcb04063ea40548c3f079a13840598c348107080c054400b8062016c1b8800b0106022c625410788c60b4416a84690b461914333408b976e30340bd8b9d000a0fdc3aa869d0d4e009403b84fb0062003400c82d508d2041c2a285191de2162c2c4819b032a064c0f4808b077e15c425b8c54820f2e745db8c4f07ee085400284fb02f61d5434f86e5045e07a40c981c11839020e0058031008600340bd810707161414041802500ce3b9c34e869b0d42399c3538ed90eae149412b8c51177d095e02f8bab0af6095a292c03100be001427d800d00320b54234807707ca095c5f385450a323bc42c58589033606540c981e901160efc2b88be9096f3edc32e85a284af141402183650846095c25b89cf000a30f46208f61188512de4e7800509f6003400c817b05aa11a427183571e160efc30685250382065413184b70b461f3463a44b780320b2422d835b096e1514758857081070e2c0bd8b8b01061a7473381b306b22e6a041c083173105a62718356820f00c4083805f17c5041e6078bbb174200c40058005001a1c344b88c670a32151402184fb0032041c0f481930217066c2c54107800a151403b802502f60b2422d80670d3a1a6c3538ed90116095c1df8c6b06e615c2005c3710062010c0bd81351de61f4c2af80670d3a1a6c74b8ed90d1e0d1c0858211034a017c0cd800b181e2ff45d08bbb17c605a46c781ef00ee1a4425a88fb020e0d92005c3470062010c0bd87d300ce1a6c3558ed90a0a0d943df8bad17222f5c03b80af020e04243e1800a8f7f05ec4d6468f989630343df873d17e9042e018810b0346010c0bd87d306e2157c033869b1db21a3c3e789ad0f111f3e79780048d1f00c4021817b0fa60dc42af80670d3a3a5c6078bfd1742365461c455f8e1a312c1fbc3971861042e3e98ef306e205ec09a855f0d1e0fdc38687bf176e042c4b6470d87161f3a1fbc17b06e21f4c2af868f08d6118c03280d91de600c4021813308b611a4033869b1db21c343eb83f70f121ab23ebc87512da25ec20183ff05de25fc7ea897c87ef1f4c3478ef30062010c09a83f71ada07bc0858bba8f13) (ReplayFast.packedGroup 6 0x3a625ddc5bd0cda0a2a5cdc47b1ce2158c5cd4bb985c60cda3adc5c90eb5274619289d0976b170c23c8bb48fa7125418d8e270f0e1f4a5dbc26b09fa09ba25bc23d096d2ed607b8e2a976709b427d870a97631e1c0d9427d86221bc413e86f8975b03c41374bab8cea275a5d4c49d02ad2e9e2f782948c7f1c2431f4ba38e1236624e7c23d139d2e8624e811702ad2dfe3608b7e973f119c22c8418973b38e419a405380a63a0212dc2d304b6081a5cdc6350192345424f851512812e667778342972b134c26b858897230bec2e3856b0c992e3e2bd8f96971b0bcc09f4b8b8822179c2d8870c97133454291861b0d111f5e18d84950fae3e5a5b8ccbf0372324a146c28d16e12e1e1be8cb2970b0da47a34b6581022d925c1cc9d1a3604946a547cf85e61f3a5c0c127190d2dfe3c2863e96fb3b8c29c850f0cd52dbe169820496db160459f46b385e61acc09f4b6b84b20b725b3c6f10d6d2d9619c8356960f01540d849e19c4a3e5a367c32b0d9d275e2f780c893a317d44e7c11705292736080827e8a1311e428449bf892a3b124d8c3c50c8526b65fd876d0356017c21c496f847a1f0c716863912dd2626184833492e303a44b8497f88ea3dda4bec1e1040d10a624f832d085125ee1738e4092e718043354971810204f24b7ce2d0c7610c220dc2fb083609aa4b6c17d04111b3e2c385850d9d25067188eb08ea7161c28e852288531d4c214852291871914138487589223c92407c4e50f211f5e712814c8fa706cc701814c8dc33e5c370874e8f9f190c72783568f8f18ec0f082dc8f870bec0c485c104d9022e2a985a501151f0611a86f884fb0afc13e47bf826e08fc3a540c385e61efc09f40c1818603023dfce4f1b311e2602f81ae8eff124c76247619c52052a1e7c475079d1d7618686a501991d6e17e8f048eaf38a40a7475585f60b4c12c82048ea70554743805b00851cf637f8e271c862cfa214c4291d0e017c0ab472d85a60b1c16c86ac8e370b4c163826c818303040104719958a040c498470d8482168a385c26d04de00fc0c946e790a2136a372c5ed1d051b4e11f80208da3170431446cf8e96090426d44b588ea12d420b421b9c860c5c10d40b5816a09ca281c5ff0a051a8635082228d5b3bec16e46a7861a0c24498469b86161a6a350c05b03611a7e71c82b48d370c24509469184820b72347c2dd03c2136a294c2fb0a511a363528ec48d1738a4198465980360482308c3b30752015c73a45f380aa06aa2afc187041114a6103825584aa0b72293c7690b5514962bd8523893e0cb4335450981ee051a282c58709b5083612a820c8a0717e426d4501881a105a275c1e10aa113a61848e3a89cb1a6419a44e39b32138607485a50839130e186814e897f16142a844b7864a0b7225ac465079d11ae0c281d48863069c26d442d847a0d8a20dc2d30419102612c820c87ef17a42f984da81b708f406d43d582fa07521e6c1dd040d0dce1bc894086e318cc755402786fa009a043c2e71fa100a6014808686cb0bac790436385f63d2a1adc0330e3508ee1a5868a83b70d2c204416d82da08ea0b5c16b03b50d661778fd6836712540d94169862a05a2059c2ff01650d5e179814086ab0e54795428b88fe3eaa141c1d11b250a06031836e84eb0c6c7138787092a06cc0a685cf01fa10da12bcbf91fad08ce19a8e391fad08c607a8146845f12543bd87851c4e1e1c34c814f1f2e085474d41b3863619620bcc2f30d721df409f8f411b3105a62468ea2821712641938666820f170c20d40ff85f604cc04e8e2d08b2051a06ec1011c39033624781030299032624f832d0ccd02ce2de864c815f0b4c162817d040d01e611180791e75022e17d8f1104d9020e17d82a702fa3c447a5407b8ade39c203bc4930cce198c183857b1d16053a022c5eb1e79010e196877e808313e43e640278a0a00ac27180271e16111475f8718804f00ac67a402385060ae4140400b826e04e404540058b76193a000c0010082009c0028b79069a10b40058b70800b009c020800100462df40028b6702f60f7c5be838106ba0eac3688988804f0104000802316fa00145b3817b16fe0e640138b7907be013428283630a522dd2013c04100460d34216800d07663a12011c041004500160008041000900960128c47071a30c2012c37b070230d2011c00101aa0332002c0c701990006000825709fd000601180b30046009c0128c31008a00c402d8463004a116c2358469000a00040118027186201145ce8169010605ec018804300ce1a7474b82330d5a1a6c355834505b20b445db810b00ee313c1118215015e071402f87c101fe2f7a022c17b000a04cc09c83cd019202a45db8203008a01ec5fa402784ae00940028001004e041c5fa802302f630c41b8807b8052019c34e8e67026604e413a823119d9009e018806505150096000807b004a009c06e87d3171a338c5cc40dd80f600a40158bf3000a041c0004083805200ac099813903662fcc1e6808280f70124011817b000a04cc09c80dd00f605e41e680c9015207a410180670d363b643c48275176a3acc61e417980f60374024835d004600040bd8005020e031c033869b1db21e240bc84eb0d1a3acc62e4179809205ec033869d1cce04cc09c8ee706b214240f480a9077e33b461e4107838a02d203dc0dd000a)) (q (ReplayFast.packedGroup 6 0x241c77e816517c1241e22b8475120e0f3a77ec41d01d2115c77e8dd31e060f061f683cf071a0f02781c4a50e861ae45c6844702c2232277ec4870906111c77dcb210bda2c4222bc46508ae105a779c46f082e3bbe22e84b29ddb32946d681b71afd3b9e279861d0c32379a5ccc2f717313b9605082089dc7111c4d24ee1888611bc20b840b13453b662378f0e9daf10042388f1f09653b5617c864c9d9f11bc715420d85f60b4c10645e3971a178c0a64ecd86ca178c0664ecb890e0b9c1878ec7894a13943a44ebf8b7a3a52634c66d18ba03242b18c689b1319ec6c44665865619921b6c51106d93ace29583a88aa3158c2a84eaf8ad217143294eab85c20cd2753c6711a7d36d6175813e9937326c1cb838b1b69009e024802697370c0c5cd48758c2a3bf225fc1e5097d105618c8874848f091c20a4ea585b200042a982c904153a661728e98998b04dc662422f861608ba50dc30f06160c2450d4ea385de050274ccb9d0281388e727873a9baf0c340664dcf82f20d5c1698e229b7b0c3476d4db98e861292361c6c30949369e28f84da964711242238b22993332640de83971b4d326e6dc837f1b7932666e7837f1bad325e64d8c9706fa326274ac2ff0ca53936726878e9d27121c7c24e91859a0b0c1364e8f890e0c3c75e4e8d84823a92745c47f0ca53a161878370847f004411f80f11795142617e850884c7103c1314e71848239c225bc135096d08ce17782329d070b940a04e8189ea13dc13645d98ba617645794e7f9c522ee212dc2fb04b5095e177822b04ad2ad617f8fb70ca5026e04d802084c708fc55a426184c2098a739c5cb04d939c62db8ea49627112421f84471625398e20c8269082d2eb62db8bac8d1f0bec3474e5f858619aa447c2e706691d5e17282e305ce223a361c6c302990976186875684ab097412a4d138c6e08f4689498f8892111c4c7426384c6107272cc6d305b9393637e84a49c6f0b9c71b4e4789120c3471fc4a50d86053a704c6a5029d285e1848a168cb310fc2248af2802b005432c46e18f0e389c0ee83230dc1314e18b8c52981b16bc6064e0386b238e45dc4c5d88ee3172633c05f086905ee22d8c6702f5379623b8ec10c9d33ae17986b90efa0d5c321808119d5372620582749b7f391c3214d378b4a34da6cec5d5151d1c665ee87189b370c4c6a04d9588f2106261cc30918712e6e2b585b90c99167e09a8b9a8493167c12441098626042262cc477082d08c60808c58814711e418080a30461364e02f8e809b1f127478c4c4b8646312a6c5c9a502e227ba2bcce131f2615e47048bea98df0c746374d8985f200126b9c2e104a135b62d28d6c889f0b9c32143c187822c2213ec78704fa113c7484d6d8b9e189a6a1c9bf0ba6350636386f5139b08dc4e64d3781d209425f0cb5717c227ba03dc30300f51a7e34f836482ff26247e58022814f05fc0534d1b860616b43274d0586060b7267bc2050a8a13ec2b84cf58bda3c62676c5ef0cd533ae2a9820899cb39641b24c2185d603b46108364814f029c1024cd7984e1c0266ac5a108260922669cc0b0c9923fe47f887b188f0c7c17b8c4699a30c3c6384be786362f9a5e9c30f17a5105620a85a2999308dc7e64cc58c72091c16e4cc19c4e1e1c3704cbf8a6a0eca643c2e118d909f611b827c98eb04fc6cc80e918b531c65ce836498df0a7c1a1400588ee00125b6cb6d16b1319633d8c6496db2db4526478d820a1e3213ec6330ba609f2636c30f066931ae184830f159d31a60228c5f88f6317a303c5990c0d319e2a98f9a98cb0aa41a14c5f8ad216e43254973864e25ca025c47b1ce2193c2b1856900950a7618e829d068531762dd864a93af19b44eb4ba1864a2e8262dc5a51c5531661898c538de209ea61ecc3d06c91e3618a85d90f1a05a2628c30d0661313e12182dc989b09142d78ea49897389c3c387d305a61b82623c1dd184e1e2c36286e08d6703b43594c4189ea107261fc4f7041130f636087851c7d30e661c8e3c987716fc2d7850498733f2c1984c318e022622613c2f30d721df461346e186361b82617c6b706c930a601b80fa984f0d5c7268642984706ec6f04c218d761bbc1274c1d802e03ea084c109091e09fc7b9814c983305c46c045cd89ea173260bc2170df1305618f834298233664607c78306720d92606c5bf09b52dfe1798b7f06ad302e1058207007a1922604c1b9036e328a603c03d007609aa602cc0516b617545a54c058ba617645a44c038bc60d625d8cbb10dfd07de17181f68a0b16142824bff8226010a5fec2ff1766194a5fdc26f007e09b25fac495063605325f9c2ff0b9211dc329474f86361d3a5f7c0f91ced2fae23a83d708ca107a5f4c4d10a712f9e19a8e29137d2f9622e815697c3156c597409383c6024c3bb4bdf87be36fa5eec1050202255a5edc4d5099e18225ebc40b1ced2f5627c857281e703cc0c6c18d04e12f4e407865a97a3126c3354bcf9f2e0c6c24a8f26979b06ec64a4bcb84d62edc0c949e193c226fa5e3c5c10b6210c22efc63b0bbd2e3e205827988ea105a0ebc787171e18cc18981311c4e1e1c3a7827901561be40eb8222978b044c08680209787017c0d84bc188ea38aa13cc315092a06cc13c814c8d2318e43484bbf807600f413841b1844614640d8476385fe16f43b14bbd88ea) (ReplayFast.packedGroup 6 0x215604e850890330bd440c484985fe09ba420c23d064e2e9a41dc2370baa042241ac34f0ade028472e483186a220a623b8418904338e409f43c79bf20f1c6704819847a0a5c137481385ce2622408c2a702fa09c2389c0fd0b9e10e2256c4991ecd0f3e1e784ad0e251d161758cd08e271c4c26984cd069a14dc29c84030e891f2e23984990cde12ca3a2c07107551cd626684d30dcd0f3e2268859079e058c3cf4713869a1c443e583ae8e23113440b46c3892e10ca29ec8270ab61f6227bc497086911362268377069a1cd4388874507021b0c389853d09ed1d1636187110e6a11341bb834d0e26372c29ec4d3099a14f2388c44d06ee0064009837b071a1b0c38880728a7b074c312853c8e6b1b0c1a680468e270d343898df1073237ba389c387070237d2361c0d7089918a606882088c3b0e241cf83951be113fe24d846c89b30dec1c38cae895b16ec1a88c58889b113422384d8818b126c062444d869a113430e84ff06f60e245ba84ac8a4f0e4c65a44ff8c3a0d3422684ff16f212b227fc61d069a113427f84ad869e0d4425641c189120c4c3614025879e149c314834d03821c4c01284b106f631520e0c629069a0704258837b18ad1c4e1a6834f06a21cd402384ad895a12a42364629869a0d3c1a8862907da011c25784ab0382009423647118c3a0d346f783931bfa074c6ea461d8c3a0d343884397872e2e1a388c71119560e046564711871a0dec659461d872a1872367c6cf1719149e29384d88d47388c1ac43c1869e0f02293c447079d076e0ed8526879f1a8c1e744e388ea0ffc1e843cf879e1362062c34d06a203121e7c3cf0e8a138c38987110e861ae43be83570e2a02042a9879387fe0f4a271c4e30f261d0c35c877d06ae0f1c38a4793879e1d1625284850f26120440c4713879e1c4c3a284a509020d341a884a50906121c41080c51061138e40883cf0c52204c271874309b22064252481389020f3c40983cf0c52136240cc34d06a2120c2428487106a031442048138e261292408c855079e18a422484d8901f12942428793889220ea3a2c449105118a63a284b1095a18a23a2cdf9186e30d439a46e780e214e21e7c3cf0d46136626b84d3099a13643734735895612bc718472f889210fc424471f85e61ae43be89b106ad0f3e1f683cf0e2f20e41f888268e231a8c409834d06a21c4438984a50902120c2438811103610cc2f6844910311c4e3a184e38d721df42718b8c8e231a8c40983ed101a0fc41e788068d9f393c38a46a386a211bc35184190d5f169407480c28d470d4476a469381021f3a314cc43188a12a471843cf869e0d4423a8417079e0f442d2855301022dfa30ec34d07360e246f7461788ca0f3a309c5450a92088a2c8c4c70b21160e73e83231fb514c664d8c9689df13bc0f787930e3d11661fa83f316490dce1798e3b0e29071609d8166809b01341ef8372804f009c0e28458887718d431b8680838b360c5cf41c3961a160459041c183820e341bd8c48838330cc1c08c36804f009c1bb8f1b0b05009e01381c1183e14c427e8617038607040e281b5184a00ac61586131cae10ea30bc1c11835160e01381c1183d14c631d8639069a369a0e1c1c103862dca013c1c103862dcc0e2802703823092013c1c1036a009c60d445988b2119c20b44ed8d0a18a2226c44d16ee0e24619444d86f60e545bd43a793ee294c1138afa86b711d41aacd87083d0d4e18682e1046e0cc462986fe83a318dc367406785fe11cc7c4405785f61d2c3e3858a8093012402b8cb6808f011c700838d1be5015e1ca8df280930dec1c48cb0808f0d741c0844c805f186430e8dd30c2e37ac0178ca906aa1c5c351802b0a62015c02480471bb235546c285351b19015e03381b502520e9a017c6190c3a36cc298861d0c2e18646f58dd309da143c1ad8ddd01a233741e183530e221c5c397869303a200bc6ec80570d5d00be01783c30e8a37a46c68055035e0cf46aa821119fe013c1ef8582874f36346aa41d1836a074438f8d8086b7034c28783a70a7614c430c861d1ba606d40e88d8106b607bc77e45318c3a18646e9850f06ee3c1227bcdd506f63732226cdf906f63802140cbf91c3d034e783852f120e2b7c30b852f0a62034c4c68ee11dc5034e0698fc50c2e187427b827101ee1864279852f0a6231745cc850f1ba60b9c13880e9089a232414089891c722e32140c281156e17d4588444d86f60e546ec8ca900ae01ca140c281089a17bc2218ab6889b110c59042818846132c2e78655061e12343058f85047a1e443e1869905020ccc6ec822b06f6274a0b9c6b91719034e30b84570a5e05cc53b86190c3a13cc6e9838d072a379c6ee8f031952034c53f83c188ea0f5a0b9c6190c2e187429784f709e614c44838c5d17323c1c4c68adf1bd6115c17685cf1ba6379c1e08d8102e610ec3898735089a3c2c55b85ef16420c3c246880f1f0911362e7860d1df61134726c4871c9a3e12785c30905da10fc58b816318e22322783c6190c3a14bc6e9850f1e0b0dec1ca8ca91ed63762781c3c71952377477ec0d319b9362e6c58a96973314bc30b8b1f088e110c5ab8ed9169d241e279852f0c2e18644838b989dab11bc20b4b999daa2e6458f4ee782e235ba5ccced502ca111c5ab49079dce13cc27b852f0c3a185c30c8b991daa))) (q (q (ReplayFast.packedGroup 6 0xcbc205845308ea11bc21b843315722b2c34280fd06ba2afc24283f1076a12943a08e270e4a38741f3852512652e563168e9d0b4a2994607897a82b711e45da8a650816056c56a849b0ce617b45ca8acb086e1dec3c280fd1c4e1a6470e8eab12660c2c2918a151037206c20b4b95881625ec2d2841682b7102c173863d065e19541878685066a125c37f827502b624ca331c49b0cc52e4e1708c70970f11cc5bbc5bb1e1d2ad635c877d171a38bc72049758cde0bfc3274201893211cc33387d10cd107fe0ff820105b925be3278453008a199a433c5c91c5510c626784d1098e10c242ec3031a362e6c73488598aca136a3e8c5151cd215143e8410b8bde042a428c5450a2e136a304c49719e118163048d130c09004e0098c688d1f004c347484580262ad2369c0130da520e60098e58906b004c6f2483180263032416c0131789012e009804a904f004c5e345058026141240dc0131875030600980c083a3004c0e846ad80261ab2396c0130e59205e009896e8a07004c2814079802601e2022c0130089002e009800a8f9b004c3e6404180260102218c01308610fde00983f6901f004c7e0480580263eda3fec0131cf51fc60098f7e8fd3004c7b647e580263bda3edc0131de11f660098ec08ca3004c32847d180263ac226dc01309b500860098020828700fc0a147bd81be3dba274c2e709d225ea2e6c61f0b991ede0138bf1185609345e447ab804e1eac5f68b9703ea304a3d8c51303962c1a3d5c0270f621eac60047b183e207bc5d247ad82c623223d5c1f317251ea659d8a450b022d420e1c1c314551e9e0098323047a38b43df81391d4a301c0d280208f430c845e8479f85a60b1c135409b8a7e143c069853a812f004c048809a811b004c04b808c8e6b327c651838319411cbe00984fb0f991c5e009800b00611c460088e6488b31164584457387ea0fc458644cd817e059a226c0e91c3d101620a8e251c850f3e34c83c785ca26221a8c6ff1fd9007e343873880333aec0624013878e0064009815906a2007c20c43c78032004c0af8851026a0f1c31a8e31093a1cba1e3c01302be21440ac8404869b02fc1948e788033004c0ac847710b1004e00c8b9500260f3c0b34019802611341e7885102ce306c5bb80f70e22006440287f110360b841e38fed1d76133200cc71100260f3c0b38851183615cc00c831b16ee03dc1e78851089a0d3438986ff0e821c5c75587e88e2f0f1c26647139c4e1e1c70e87131f091c4600983cf02ce2ddc07b8851183611343d487bd0f561e9c18783c705c21eb47634573879e2114428453d861e223a26bc3291cd9134e24c8662899b1c5c25243c787fe2e1a062c2e518d900663fe801382ca214400c801310ba03140b08859004a126c397401382ba1edc18d816510a212242668013003212943a08e270f0e053c0558f01078e1f92266c01302ca214438b8161106a21621e3c41510710aa618e82a887830c8462a434f813a0812177c101038100963388d9e80271f640b28851069e004c1f68161004a36241e087430d720bbc09f80e910610f0600983ed02ca203c428402589ae13342b980250fb60f0435c8743089212943d08487018a219a1e0c3591d4620b404083c0869f05843cf42a9852e339a107c31b019902a61a08daa803b0be4632401380260d3c7648711069a03441d5401382ca214400e87b1003a134c26680a90a7602a400e84d3099a004c15485368027004c4ba8dda8153135c2668575002600741a68dff1bee381c1be88168027083c00e85530a7a205c0b28851099a004c41380a9192d083e00e84d3099a14f46c4853681531f640f8820f17e6065a00ec34d0752135c2668575193602a400e853d19a218946ed401d993602a41a683ab0506083c26b84cd0aea19ec00e40a9869a1cd41d5401d802600747c58e0b01520f1c3e88ce099a3135c26685750a7a382a64dc1650e2e214240ec0c704451f460fa87d08eeb0b6c3ba439d87060e74655480d861e3a62403c0bf17411ec63d8881d07ea20323d8c3f107e6201a3d6c7b107e21eb2345c68b1bad325e1a683f51b8236dc1be8dba96e70bd45b94c57862a0dc2624cdbf1f2d2e1e1a78b8690b31e7c01288588a7b14f442c47a5813a051a3bac027040d1b9e17f8f868033135c2698589189200641e78851018a101622487a080331b9c226801907fe205a00cc3cf10a21b9c62b80d501ae00643ba84d709a6162c31b83ed080a1e9464b8839104e1f642428fb306b1325e00c8013060607740a1820498df0bbc0f9814098af1e7c624c4d709a616245cac3cf10a203141a6835102b21cbc24d8c4908651b9e1e7885109a613341a68b95018a1b9c3884c5585f219c41a146e787561b9c1d4401f803e004c1a88ed301f52e1e23e8b8698930f3c42880c5069a007c00c83510e5e10d4300811a988b0b844c44c43860a001261bce291fd903160628845887e211261ac67518dd2e7e1808b9e87170e2c6564c33865e059a612c35f07cd21861f884a48f431e840128860983f0cb47d24c1b890a12243d847298e520d925d3c3171d992e7e04e8e44973305c41158d6e8f031e043c282b909c9086e0ec80ad04352e1e04f83d096ff027c28447098e123fb25bdc47d013e051a5bcc2e10eb92dde1a88d9496eb0c140a34b73852e35da483c2e70eb9) (ReplayFast.packedGroup 6 0x2fcc2e480b49337389c3c3899a909308f44244b6786ca2d9c2c74cf586920d2c36c4ce185c203b45cecb9d02792d9623a80c31b3203a43c18b651d6d33462b184da999311dc5f14cc78b020dc2012c32105f211ec0124ca383c601fa269c67309a5251e0af89468c33143c30c8536993707fc0c9459d8b3a193a10dc58104353226093812b191132662f68522992f0b8c5f34c8f97a23a6a642c5bb171d320e16884630cd1320617d8d1293270cac4c94c75865227821e6c181079931ce4188c6898e300fc20e4c6988f21ff47154c65830e1b4a148c291051e0b72073c24301cd18fe173863e98b7170c315497188be117476489711ced31561da8450989f18ac017862e9877102c7e74c39860a3a2a616c011001a0482615c1370fe23a9260dc48717a5304e37f80c48c770c8c31c86371cf218ec72887da8e5f0c8c0ee81a50c6a0c0c39787f1026e313a397c3030c6a0c8c0ee8ea51d3e1cba607c49b0bda19b41958666981b0b9437f87011c4e1ae470e8127027d2f162b787211b0608220ffc02703fd219e23b886688b315cc22c4143804e050a26cc38909b10e5e1c783968ee311bc3b842d588ee0b5245ac49d17891ef617b8c14807700ec3de4841853621023bac47b1d5d0b6e16782da8acf051445a410b8ce6042a165c2cb0ee913ae2b384ea928318d44a0428586460a12604c2e11871301e1708cc8975b0c4c6a148178536205a4e6c2411759095601382548e5b0c4c4e642db85b61cb2600c49b1d5207945d24bf189362e943334be389362f1e17c83210049168e12285a2804b19c45e3802497b319b40024bcd98961bfa5d7c3210cea3e925d1c2b713112e161018b758d1234fa58cc40f083108063378200960f0c0c2b78f2893c318d468249a986560b724d0c30f06e50d3e180834e93371d3c10a8f96933308dc6b9428185ca0a024c9c4990cd11d562d28754930b3e6425949438ce612b247fc26d0d5e09aa463c2e71fd9230e17387090c8121d635c83648f9b122476247a79b921bfa3c6cba306691dc624b84b28eab03a476747358f0e1c66243865a83eb343466381f51a311b8e23f8b748c2735fc6d681ef19b514c66758c30862b0c546a089be89bb0a8429a862c86ff13741bf8d2d0722349a1bfc37f070a34a226ecc8319020de464243d587fa12ca1d8c0ad19f90b562dd8e2a84d31e1434c8eaa8407126c67a41758c3214e209cc25d056902be2fe866280b704dc09c802080172e1418f82f5068608440f481dd0f7e05d402d813508d20b542318ea5180e09ac137807902fa002c3d38d3d00aa018c43a828d185a059405080d500be10f40578269087e26544c2871913360fbc2ea8bd9175e2f8a057c993133226841f8826880b7016c0508b85063e07741018e210312016c3df803d00f207442bd80af1c5a05741d883d507e2252459a89e115710f565a28abf13c2253a1d8cb8500b60c7c3df817501a203543f8805f04d3353c68f81251941080e02d831f03ba0bd43488175040609c427c80c704b31f3411140af80b605d418f82f5068602bc12c8203118509665f980af80b60c7c5c2874b046a38b417a87bf03ba0d0c12c8e21015e062401e80790af607441348f3f0cfe18640ae87f100c6017c21c8b590e321f5c4ab878d126109a602d8b85063e1efc13480d101aa1fc403183b084d3016c063815d063e07745c28e2d0e96016c12c80af1c4206243df803d00f207440b281b100aa018c0b080d507aa09a44d488ff134d0f5658c8b1b1286311c463426999321cd212cc05b014205d402d820304e213e418f8571018e184a02dcb851c5a0c7c3a581dd05ea38d4102818700b61b4c05c81b080b70bd40ee831f0d22188402d8f0082eb07745c282f5063e05d43aa8ea505b905d618f81dd02ea388417a8b8504b20b741348c7282eb03540ba422d89b232aa0bac31f05ea2fc427984c709ba2e142a980011c5a0d0c10181e9049608440ba80d107a905d61978b0702460eb40548531045a1b8c74b81750ee22632298c531131902a660080a9179a35ba600cc091afa06f46474bf1863e2e142a9800103ba0bd4348803b0f7e1f3403c4b8585ea0b5c013826d063e0d0c31a863702ca170c34046a58d4a0532410c30b0aa3089c70141e583ca1542016c30f06162b540168a14828b2e141828ad302c22abc410850914ca0b8423c8159028a24cc3ae8fed158e1c043be8c5b12f52e160b08aaf1042142453282e108f2058c5658abf090a051c0ac8933061a1d747f68ac70dfe1c1c71386fd1c8605340a784a5142a03f405583ed07e20fcc55c8ab701263b243fe845f170920860b18acb02b224cc244809d1382027c55c8821094a0fc455f482182c22abc171882097db31b413a86fe97a338a47214bc9844e3b7a5e3c7d10ccd2f16209810f086d2e962fe85f709b500b60af8acb02ba10fc563802d08922b42016cacb174a00b45574ba58656112421f8ad11f4a2b1a34bc30f0ba21a5c0624b9785ce3de2052c30508fe03d405248218e921a640ac8fed126518860ee86208e5f077473c86219c8a1cbc102402d881600b4569852588ee05ce2dd841682b70b9441080c4805b056c45a81730c7a102c292802d0c42105a5cac6b90efa31d20b9c63d065e18542f68ad50d0a0314767870101d205ca016c63d0a4a102c0168b948a4b)) (q (ReplayFast.packedGroup 6 0xb0c3e9414188ea025c75b40079092112400388528163146c1ba40af8c02045c3fb400786a202bc42b800708a220dc101811702821fec40987f4815f11441a283470cda032460f85eb06ea37ca004c6b70e821dec1ab89b10949001e38086b9057621243258e1f01d2183421f8365000e002416a885680131fb442584770fa9001e15d8849087e1bfc097834b069218c437d8485106612f430684c110920aec21f87ed09721c0435c83650efa36642d587691e6a176c355834906961bfc09786310df612143258e1f08a202bc00480070bda080c0a980b1094604ac68080d718f1192e0a087fa88a302bc3da42c98e1a136a0a0c141015e21240ae87b308921ee20a0c0af0fda05743dd413b8c020aa2057c13b0c6202bc42b413b909210fc05782bb025e0d241a5884909121ba43c1813b083a16946cc884b081633d43a18e77028104ee15d812f109212241a4834b08a21b0409d80af01d21d5470f843f0892200442f41419056218441e413b815e212424487ed057604bc1a5834910ca18c4179875508a21ba467a80e90d821e0c3a181411b32190c2528081136216942a983ed12fe20ba057c837081611dc09d83510936192c7e982c90c9e16cc3e88663015e200a3e8c7d110a210ca164c49b05860b243348fc917e1192e24d840b08ee18d43258e690b8a0b0c1648bf11f8e19a21a8c7ed10b504ee3fc832f02920aec09d835102cd1fe63f687f9104a1ffc3388862908703a420e4837909210fc4214825889221223f6c8490892214c41b8849057630243608365087e210c3f688251887170c5c748379092121c15d834b06923efc3a184a507e220da61bc4770fb2192a40cc5c31031302615d8849025e0d2c1a48633090e11421bace7506ea01740214bf9848a2da25f6c5f10bce136a5e3c0e905a92d9614b800a8eab0aec097834b06921d524e7c5911e5d25c619385f90cd52506044884f861a3a62386c4110e19200e31b866919060b0c4a0846d0a8e39a23fbc40b093e10da3d2c3010f491f9e24e880f02ad1e760f081df1c2109a6134844e85770d44427879d0fce1fdc15d880310ad0aee3fb87e710ae10fc2dd8d8910862ed45c782ba90cf0ffc1e8c45707a10aee2438633104a20dc3f687fb057621823fbc44910a51ece21f87b285770d2c1a482ba8fcf1f9c3fb42bb8e821d2437d869905763aaa3c0c2e70f0225ea426cebb10251f9e318834b069204c424486fb0dfe231c3f347b9975e1ee2424c351109d211e07b8866907f203c6c7481f8ade391240ac32d0c02273a400c84b175e2002401cc430cda216a3fcc67b0cda200a05bc0bb016e00823b7c56f0edd1fde0ac87b48fe711dc5e347eb893e00923f3c1610ff51f8e14d884886a30d440b287fa8f8b3e5c1f0874e8eab1f145c647278efa1ae45c687551b31180e24b8f1888c3172439044418cf21dc21a8c16306a21e7417284410cde215c0af87b5061a1d743c688431fda16943808ecf0d721132220c46f0f3a04bc1a88499068e0d2425983ed02be20dc3da830d0926180c3f18f9d0af60f9c39386b919ea0d9431887ed0e72215a1a8c85b08c20d440af88150f6a1f9c33c88530882210c20587eb17e61fb424b82e117d91fae3228ed88fcf118439c87ed0e8a058c3ce47e19e6e16aa230c15f10b61ed442b86330fc2125423047e182620d2c1a48d408fbb154c2d28c388fab21343f58763108d1ebe17287a397f20d92301c0ad0c050d461a8815f0f691e6e0828c088f2b08f44e8469396ca169425a84570aa61a4c76444818b4a190c2a984b488c312443d74351890211841a884030f96350a240c3510902100c3e54603868e0d2424983e9029d1206230883f061a100c230835108e6124c0b187a305ca12040a7814d1c863b1406680ab01fa1f9c3fb884d092e12cc19a87010d723c64301872f0fba0d644178b8f0c8a386c3ec448188c2058c3d182e5186d11861a88481080611cc259849702ca1182240c3510cfa058c3ce84950c6604c41a583490df61bfc06287fa88c3118424a863302620d2c1a487f902c61e6c7d080c488c3125418d863302061e521a8c403197e11841a8885708de12cc24c884d020612043188795061a350a230ccbf1ade040408187f3092a0d4442b813108de12cc4198d0d0fc2346423184610c620d2c1a482f30df61adc1b289710fd6207c71683590fa935be24a831b10ae18c43ca4cbf86a21dc23cac13106960d2422886cd02990d461a888568cef1e9c062435186a235bc0b283510cee1e540b18cbf0f45350637d8798997f0b9c255875d0f36102c3f7c2750f331bfc463479780e232fa3cac67702c61e5a33bc63102620d2c1a482f30df61b6435b86ff0ef61b145c683651c823b1407485a50cee1e540818fed1d9e1fe23cacbf5029a0c34401467781d2049c5fa87ef10321fda1a8c63102620d2c1a4879505e619dc1a8830d091e0bcc3c683350b4a1c0435c8b8d01d23b3c42146778cee1fea3cac7950926058c3cc47958caa1e540b18d408f2b12640b1830d05ce1d74352879b01fa040478c86010f290f5623883d486a31bec1a84d6f8926125441f4d4382ca200a6a0c7970cee1e8a68fc4990ce612ca68cc1630f3534361a481311a1a124c1a586310db134363628e429a0b0bd477a41fd83fa095267ec5b709b503060608156816b) (ReplayFast.packedGroup 6 0x39e07389e711b623744438227106d039e1858757089212141a888611d7a1d24113869913fe27f44098c3b138902161f584e51486121443087490d32021444e853d113d021624288610e921a643a1877d0d721d041da81e9084604bc1728e1f1d060d9407480eb010a21dc318844f12f6204c37d85550b2a08ec0b5816d0df2031450d8a0d022e2e8407380bb12fd21de0628a5c89cb0c2c44084e511b6237441b8487089208a425288d910ee1d0c3a4877d0d32113c4bd8eab0aa6169404188a089cb0c2c27284a5090e2d12440c30b090a0d4443087430e921df434c894d1d563b6c47c88811156113c4bd84490aa6169404188f691270bec3e84891935e2904351889487d70fac51e8d6711ae0c2c1728b931dba1c0435c8e1f01d23f0c54343eb890a21843a0872507d61d2434c8893112228261e38a149123227440988909127121443087490d320c2c19a82e705ca23c2424c159155e076c4248a091462224c24284a50e921a6463a4a099412121425287410f0e105459a4d7385c631b24f3c821178e279a424c8491411290e44a8a43178f121c00c84a4941314946b34849955e076c24288610e861ae44248bc71412226a5e3c48510c21d0c35c835111e628265e38e1e9093121443087430d721284343884911360d9422487391411212624288610e921a64185835108921ce44244aaf955e2dac6b344e58e920b942724d6788922d02557caaf16d6331e2248b30879f0f3c3a44cbb85c62622557c48510c21d0439283eb0851076e0ac81db15dd25fe3be87150aa633ac3f882fb030e25fa0edca2519762abc573860d084633c46638631076a121443087410e861e1c35c877d082a230409787151b322e341b286fb0aae165407581da998f331c5824cf1876a121424e85ed193215ec43087410e4a0f9c1ae8cf099772bbc5738a25090a32ec43087410f0e10545814cbb955e32ea4b9c32d0132023c06387e687d712744b98ba10af60faa65dc4a10d1234fc2144aaf944a35bc5b5858d15de35cc65d8aff18ae2aba65dc1171742033c0658d67025232ea6b9c58115fd35be2248afa998f0c646634bc985c62f226aac557000d0fae05583ea832f2e2c2e084da807b065c01f803d0dc51f463be87d0992315846488289087106ee0dd8d748fa33d343e84a9389b610b45494d43837a06dc6d1459d8c6a3e2c23f859c904b20946aa4a2d888e11245164cc59a8614e22cec59d08590fae24283ea8a5313e413942cb85960bdc29483428a830c845f840a78b1a01d47d1409583ba029c0ee85410336141466280948c8f191c2b28e1084ab095410244ff8c6e13fa414c40b105130fe2798c3e9a870d9c28784388b473cbc2d14d41893625ca692c1df00fd168e549858a875f1f641b3852d075d10d620885a282ab055421a4d1b841633542b845fb8222039a2d1c5fb0b45319e24d8e870eda319a68cc1dd05ee3d5472d4469898e3be2233c46908cd1b5609b86d49a1b383c1044d0182fa1c6c71a4cd5841613ec102446788ce335416e4cf5882233543e384da997f08dc0768250873f0e7c1c98cac80ef0ed40568076960711245814c83893615942b581d1174a3aa2604c65d181109e62e5827898f3102c21980611e3124de1878309126d31d60628a3898e30c3c1858a4298df11ec4224c0989d62e925f6c5051801215e5c786af17ad149620585248be3363c2f8885691530b944544bb183ba31d25b5c66d183d214e71387988a570c0c295861f085a194a04ac853012a0082549c1e1041526a631b81dd1351198631b86610f8e3b42538c4891c7d291e0e88078940701d4334411982320444010497f8fca082a4a6c2290569214623f85f110a221723cac29b0f2924be187848705ce1a92489c29919cd1026169840890a7214c01048ff8b7a1c82451c02716d5219603f8fb107762fb21c5cfaf072e0e2c6f7464194e22c0c3208b0490c714ac29784da90a3179c30a885081830ca4060485f9aaa04a4654485b882210da42cc649082d215e205883104f1054e08a8153101e214e3f2877690a310b461c484b9d562a2a424ceab154920f6343828a906f0b9c747483386d20eaa417c365152520ae0be8e350412191438d4825824a3492401c3fd0755200618180048fff2e6c0224665808a19923fdc2e505c2228a3fcc243004117ae3368b9b10ba346c28285eb0cc917962f28504868b103c1a2442d8ad62162150c2a10b7a10b23facbb1078d1fb67138e4315d91d56185875480af181416980568f7712243dd47d5894a398439d47d18d72373a3ddc48512991cce1fe84b48e6312445e946398c723a7a2f0c5930bc21ccc39846bf89261a32262c30d0d7d001e00384c48e63001c39847b983be20b23dac30d0616244a3b4c76912b51ece7218b3a8ed3291c7218b3c8eab0c2450846578afe195c28583e682431efc71681208dd3112459e46058d221812363ca9106ca238235fc309125d12062408e408d5703745644663847a05e2325c4931671176e52386411405146e36386f504f51306181820083f7154c136816f03f512f66cd8ec489730bec0be823d11fd1146380881281cb039422844a3861e0b8c20a82270d7d114602f812086eb0a94005435187e21604742434b861a089c73f8e428693063c7098c70868f1adc3bd8c6f0e290d160778e768577))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85614f88dd00e2325410a8ca691bb1584387489182922242468c44912a122ae4688083115623660ae891691a3020c46888ab175e23642238a2e91b3122425287410f0e23147cb48cd888e2442455c08311a22ebc466815d1155233618b8a71015a23342238b0e91a3020c46c88d108160c8469f8c6691b3220c25086810936020c46c865d18f2102c78b843291b3102c34083211a82319a469c5190f1106362e580f9031923465168b23119b0c641b888c5888e070a455c4471289228e1368553000207fa0c5c7f1085a082c10481e10fca062c26d48a181f200820aac1550865220e0418d89110622761f88d66912b058446b488381063624441889188920cec25287411c4e25945a08e4314a5221e242886091070574041486788ea219a05ac2ff016922063188c5489f713ec64d40a9868202a243bcc91135921b61758cbe84cf099c45147ff8cda1ffa3efc31d1a091e361478d928e270c3449b46a58bd22fe2330c2f3172915d6336896e8aaf0b943c6452b861a1a92272ceab14f2204c53044dd86160c3448c445986160c3c186891c87d7122434682e1108e2a7a0f3c30b061a245a016c3090059020e04181e708b1080e38f845083cf079c59284dd03ce0fac1018a331666214c72144dd83ce2c940f386610aae2524519840509ca2cd2101c1e70cc225220f3c55707d6198404181e704060a82117c57b17a5080e1f88a3d16860b9c1018b45045e2f9c4bd8abf0b4a17d4205892f01fa2312101c2e7061a122410180fd0d490a861f8894e83cf155c04183f10cc20fac2728c71129e2d1451e84890542235c23f830509ba278c5e486ff1c4e1c4c70e874f06d2102c16a8eb901ea03bc07e80ab00423f4c046886503ce15d226ec47f10a213741708847150d13765a28be7157e102c2dd880117f213742958c910c590a861728b9310422f9c54389e3181a2afc4a682a08cc31f7c33083eb0aae2ccc4368159119d21b6519830b172629fc3ca85c31572204c38086b91097210c70f483785ce0b9446847df8cc20fac0ac8557164a12145b58b351466233c2c087c985ca2f4a330c1590cc2020c1f583f111ae28f45a182e50e3e0c2c66c46618a4a155a2f0c8dd17262a322abc0830aab112470c453d81da178a283c2ff100a193a1f5c08303b72b9c042c3f115dd020e04284230106076c1f586610f9220dc244830d094a1d043a187491c4e1df434c8ec51d56212c7428e4d0a0e14f43068bb514161f7c500844f12f615542ab85e08a7b020c0ed83eb0cc2021441b884b091212943a486990a7a112452c484b891212943a48699118e297241bc91d1d96246a3e4c7c9123a2f1c43547c9891212943a486991b7a231c44e466187d6076c33087c9061a122425287490d323aac4238a068f9302146bc466187d6076c0418085123a0c3c24384a50e921a64755890d0cc2211c4354661818a24720edc1db061620dc0428661090e3a1425285810e821d2434c87c9090e12943a486991d56248c5da8487094a1d2434c80c510d9022e0be82a701150a86150899c909316044a7483783b619840428487094a1d2434c874108121f264cd82b48cc3076c041808512d2391c2fdc0ad1689165e2fd808c81070fac0418489061a165c33084a50e821d247138699029a03f406e8eab0f92231c50c884114151f2646384a116ea2862330c3eb01060c3424484a50e82389c0a680fd0e921a6472380ad0b2e25343308601064e1f2417384a50e921a6476e47c99096244c4cf4661891212943a08e2701ba1d2434c8e47015a231c560459787d6020c1868489094a1d04713814d01fa080c2cb86578892294a2cbc52501060fac72380ad1acd020e0428949010a020c48b44e58cda3e941618bd881070fac04284e50105039e18580e681070c2c041896701ce242a041c4090106259c2cb8ebb1d35020e185822912ce240417385970e861d243be8699089e390475585530b4a020c49345978b2a1292272c3eb010a13944a7848510c21d2434c8bc9121513961f5808509ca1656242894e89cb12943a486990616253475584090cda3e941668901124e0a9c2de8362881311244b2416d85f633ac0b687d087d7076c51243518cba2e445d241db810a076c25287411c4e24f40f4ce4315dd076e2428489127105b60be82b082d7272c46086a315d5021642481db010a05ac0b68a39146e0c3c24384a508921d2451a86991d56204c5008795141d05b6185816d16562ca441b84870452089c2528449132227543a18749164e1df434c844f12f63aac2a985a5010629ea0b6c48502da12943a087490f0e1a6420a8bc913bd05b6242830b094a1d043a187490f0e1a6420a894d1d562cdc4cb8a8302b205f467588d282d7021442481db02d628dc5188485094a1d2434c8813015e283a0b5c0851092076c0b58b25090a07a4173816c83d3121418589dd05c6089c75e416d86163af411389da82d7021442481db02b225cc185849d026a05ac24288cd1726112453d8b2705f6102c2f68c1f1932170c21985170cc23cbc204841c82d70c2c25287490d32223c59940e7844e156c5cb408583b621240ac842307d602140738891090a21843a1877d02d6227439d888282d7121443087430efa1ae43a087250f0e0ed41ac8e1f136a26cc3e480eb1d0a39347df8657089e15f42cb823b1aa9) (ReplayFast.packedGroup 6 0x38d427f83ed07ea03640388ade89ff2e8427f8afe8e5301f404180bf02b205745d08d6f0e5200b43fc8449046623ba3fcc44913ed1ca6041807d065202fc5d0815d1752043c08a8d6f03ba39e43f881b10af6146471a85550e52062e1818e5303151ca65d480fd02b22e8474285948e4b1cec46d45e195821a8c45742b7861e09ec15b8c6c89cb121c1878e850cb60fb41fa879101b21a6403884e48b2b16541848c070bc22a9c242884d10c1165645c8ac314d2121439488608a0f1d0c44344ff890e315c25288ad0e52297a208c3050266350410e8d12881311dc3ec8416857b10445b442a385463052150c90b0ab6259a0ffc3411895053e1918ef480fb244c041807d03fe053c20488dd0542129424288d10dca303c49685850ae20c2415e4409829e07fc03e891301061d2434c840909fe1b9460785850a0e15c6180809d1c8a0fac2b844ff8e921a6427f4507828a32ec48544ff8e263aac5da8926881301f420443eb8602077404e8cd487cf07741a741ff80fa07fc2ca8894857b254c482855b176a09a449141ff829e1d2434c87430efa01f4489808303fe0af415a822b0332240215ec6e1121507fe45581d7864604cc18081dd013a0d3c7228641057a07fa0a7c07d03ae24f207ac0f501de03fe05c80bd004101f648981d7091201f407f88610892051476283131c4e1bfc5778eab029e2ed4543414f89123b1471386ff10260c4c1f58b5c81ff01f424489130e82389c762814480fb1224489813301060c8c03e830d01fe2184448814f13c60f9c205884708f216ec16a819905c618d418286a5150e30e4074899d1d5605c42c88fd30e021ab43768235049d0f9e5a189e3176a156c1348a86829f04cc40b895081ff01f418684891226020c3a087491c4e1a6470e814f1d5603f4055864101fe17d40cc8421137a2ee4115898281ff020c489848900fa0c343a08e27029e02ac32083230266075c25080ff0c6a0c141f3823d0bbe0b740ed8687043a35021f3c07d061a1d2434c8eab06bb112454f40ff89120c343a08e27029e02ac32087430efa12843448d3f0b2e247203ec91301fe075c03e847f16ed01f6244807d1105076e23f8f8b0b22141a03ec1db01061d042cb8725060a11fc31a8323091204cc2058aef076a2bfc24d86011a8213fc2bd8585077a0f9c03e835d05ba0a3c7de46e1864604cc0ee872f13c20af605180b9017a1fe207fc4891226075c04180ff0dc224e43a085f509122ed40ed8aef12a224dc582849b0dca15ec15e49518602077404e80a3069e39140cc8f508dc312240eb80830dc224e64308aee8dc31b843a040ff9226075c04184a10d1234fc44887410e861df407f80830dc31b8424481db15fa24de3ea89c8925f0f946ec491d88922d8c39d89fc8c830c8c099830103ba02745cf863919aa096207fc32302662c14320873b1396077407f8267069d165e191847919820b1c0f181a50ffa165c0a3491383ae35e2210c29b0841237646e889492230b946068fec879b0cac24d8f9d0b0a2fc433385f70b0e18d40ee8303059610b41e68cd285970c0c19581dd0f7e0b2c22d80011d4a154c04c8e210ca601e40c485b50a090b2e19581dd19061de471080990312291a0ebc1610596075c04189111b12259a488cbaf122236245b049119222362447849119b12122418f88d91c4e330476282d3113a2b4a46cc6b706ca0d64550837513f10b2e20482cb0873112447742cb83ae020c46c82cb122223e42248489199210e2488c8f91d4e24362248b5e8597020c48689110892244c1b282cb020238640e042cb95b2299c33882ca9227122435b8e271d8a2b42488c083121a112470c82ef15ad24360ee82f7063e2d9447c8ea70e5e02f461589e1046a090c3f8820502de308455148f988922d7246cc489063e22443a087431c4e1e1c66086b91d8a2fd40d981dd06ca0d6407e85cf137a0aa44e048918912220e4308d6683af220c04181d710e62ebc24488d91122389c7628567053e312c47948918ef6224246ccbaf063e0774479848919821d0443088d683af1a8c0eb890b03ae2ebc46e82f7184e1d0c0eb889590c2253a0ebc2f30d462ebc18f8489112a27ec0048cc103ae0b4c4e0889d853e1f4a004c2f3001122562448baf05ee309c623874310c22d12441c0830892220a448c73b1115220e44182f7067638642528743184e23ba441c8ef0d4627da1a8c55b16c10b2e24d83210cce17f42fb8be308b6367c1a8842d03c20b2a21ccad9087227f22b9c0ed01fa178a21ccc031d8908562e5841c810710e410a80830ae621265d78b348ae708546634439842a28cc10a8083087208542028b24887305744a4421588720fc451e843907e2020c4248baf168a212421c83f11106020c5a1815d0ae60fc44a782150e3e225210acbaf0b1a0c6424386c5137e053c0a68abf01fa04a410a4849913a10e6424843911b2020a424c08311222ebc21c815d10912376242848712a921264b4831910920dc2455c9670e76242a448c439010605742044439912222ac24484a50e861d0471384391d8a285221cc083175e1ae418e829f02c210e45038365113510e611e87d314ad0af63928e2702620ed41f3835d086610e420380fd0df60af40a648ab891212943a08e271156020c18b8e4314e2053407e8891175e16347628129157e)) (q (ReplayFast.packedGroup 6 0x1654139455982fa15622cac0f901e220b405b80428ab318dc17d84b703be0c9c11e81350f8e06240c38503105a148c19e804288b30d8c0d08804810f10fc04382970012001c0b083c102ba1564003874305f623843e88b4e810f021c4a8845889cb10fc27285078d72141c576457f8e86155635c86c6810f0024003845902c210fc5118087091215543f6874088b300240038459087e05745784459887e11642acc7bb0aab21843748aed05ee30d222cc7430d72139417b8c3508921162272c8bb06ca29b222cc82f11c5080e22c8eaa80130024101422f847a0c9409a89e103be0bec3e3822e88630d944794009887e0022215c22b033221f2004c4310012121c003842b1ae627aa233c29b17f910c62188009000e119c21f8855090e1394215c42b0e0d139656383c711c1119e23384310012001c21f885509c9150e4a68a4489cb0cbc25085430e02139435c868707b611344704543818a2382233c4310012001c21f8855090e119c38087070dfa12945a7871f11c113fe3dc80da89cb1bfc3c38e930b9e3b0c14d8c5a88f305644b54467861e031419a82e711c910c60048007087e2a442438c870e0e10fc215c6fd0843218459d440985c208ac0b881f7057e093a1edc5bd0fc50dd6154871100be3c245e542ef9b122a7a16ac93b05de2aaa004c0090523001c06e400982c2002211dc73b13d500260048202845f0a6c2de87c317f60fdc4168ce68407001c0ebc43f16a10026003800901bb10fc5784009887e23840ae8487001202364ac80dd01dd00260ae800902ba121c4ac8ec301ba0232004c31d025e121c3198959148a0c6c76180dd169e00241798e270f0e22743a78f97046a305a088c05f024103be5638ec51c4e2d3c00488e081bb3624761408d853e312c00488d8810f056449d40858faa020e1f88aec80fb01ac06c405388561bea00cc6ff068e2ee2003c085000e020c00c86e5081611e440d4019810e020c0038159010a014c03e8019011a277c1718110811b01f40038053010a021c0468bb5045d023603e800700a6020c0ac8087010a075c00cc019060a11fc31a8133081616ec16a8eb90d4a03bc2c88fd305b603d40d2829118d202344324019966a05644a480f301ba006464341118222252c55d84890d190446187830d129503ce2fa832302660bf414d8431047a2e2c21081a50bbe136c0888827176e03cc010826d03c6099a06ec159150224842cb8798810f020c0038159010a021c60786e50b0a15c2043c083000e014c03e80870dc20374170807d000e02145da8a7e81bb080c19a86ff1c4e03740ebc14517ce2522043c1dd013a0c04105855303ae080c0438b32845f0b8c17089b881bb2aec06e894a84070c24186892a81d70c3434640198b2e1bfa003c07d119e020c101805306ea01f4003852501d602fc5d08b3313b62cd401680190dca16142c381971d32021c0f98843050103ae19480bf175204540878ba103ba1fc40d88e35003329fc0168b92800f014c172820301060ca405f8ba106ea01f4243822f0a4a121c1728019094a0c3c21188231666276c55c88130dfe1c040ad8bd3010e1e1c07585430ab22c94749857f07b6175c003823b1f7d0fd636a80fa80a701f40298ae6879f21d43c54375810601f40298203017e2e841e783f506ea0b8c172888487eb112457443cf8106080c1e78329017e2ea408a810f174204d40ee83031cf21fc40d88e4519aa146471a856519ea10221e7c203010602fc5d0807d00a62b9c41b837585961c1c37e8375090a2c921bac55509490b2e0168334845f08bc73c420380a635e20c0c67b0dcd014e0ae807d010a21240b0807d12920214243808300fa233c0c086b706ca29fc17a8375054a170c6c489db16662e341a380e9024e04ac6a38c951032014c1374181863e389c6608ec505a6227455c4085998e01f60c0820300fa020c05f8ba102ba05641f8863711ae2afc04282e5061226245c982330e022a1c4f1871f05962d0a0c0c20300fa020c05f8ba102b20fd40c08b6b079e1d5c233830913121c04383877d0dfa129424289e304661c92233c9c10bc212143ea8ad2879f02fc021811501fa05645d0832903ba25cc0d88e35079e301c2338989102622a2233c7070dfa12942428a86879f2afc24288610e861ae453283650acd06061fa807d010605640c083cf08922d0424288610e861ae41ac88ee879f02fc0ac8ba10892279444689c3090a0f3c430418180fa080c04180bf008604540ae8ba1065212840ee89731f0606c43a985851c6a0ab40c086890606119c204418197e2377461f818101ae07521fac3f500fa05741018cf115dd0fd603e815d1add0ade20386fa8307060c0ea420380fa020c05f8ba102b21ca41fa84e5056e00b4292820304663ad404388f08407222c4fc820313810ade041807d07ea13943948159056e14944fd88f30d462d8215bc329017e2ea407e8ba1090e12943a087490de21a6406282b70acd139619480bf175204540878ba103ba39e43f881b10af638d40c584e509fd062e28c8ba9021e04540c544ff817e2e840ee83291752043c08a87f1036238d407e81590b290fd603e815d010a01f40ae8aff010601f41fa815902ba121c25287430d7213fc1ac88bc89ff05744e443f5865202fc5d48115021e05640ae8ba103ba39e43f881b10af6) (ReplayFast.packedGroup 6 0xb8c19886ff1c4e03345a384bf152e163c01e41f983f22cfc5ac8a4d094627ba0fcc9ef149a0b8c0e28b2f08f618d4332895f026a056424f88e917921c0436d8cc3152e0bfc3b18bf30eea2d542a98563088a07e45a38081177a2e941dc83cb0fee0d5440746658e7a2f22325c86d0c1e38f22e9c41d01d22e7404088668b6b17245c745ad818e033c41c835588f6172407c835488cf08f4233458f861a1eba290cbf712e112fe25f85630ad22fb45d285b50e1912fe23d8e95097e31bc2e385871801140e0748e2a84471dd4195847b0c6a079411182d305b2067435687d9081a107a13fc48f0c95012e195866d18be09fc02582c50a0614140f284da8a0719b42d68eac84ff133c2c3866483f7158c2b48502827302b409c41f7843a0b720e2c9ef05c607dc47483590d721c040e28989159507160e289ef03ee23a42e981fb16b20c3c1ac86b90e02095c5e489a5033229320fdc3590d721c0435e86dd0d6e1bc404482e30cda275c29080c9159600b45a385cf020a09fc2c78257152e26942de82a703f5174e4f788e906b21ae438086b71c4e0cbc4af830d019a2d1c2908b590cd626fc565819904ae2692290cc0f179229320fbc1f7046705644af41f793de0b8c0e284e516b207dc5f38aca83ef071427281f68437086c59f41f7860a11fc4f781bf0b7a3afc11e829b0466154c1368a4d02de1b340ec8bc90a4207da0dfcb59092a0c344f782e3152e3aac29587010e0a1b6c37686d70ba606644d28d8b045606fc09284090fba094a2e9c2e30dcd08ce11e85bd053606645fe41c58ba62b2c18489ef038a257c0ac823311d1174e0e2832f13de2d544af815911d2174c208c0bf17420efe2228b46838b071418689ef15960b8c35f8b3e83b7052450985db157907160e2830d065e0efc208868713de2cfc5ac8a9709460bfc11e8233149a23a419181330bbe076a208c1c5061a27bc59f8a9705c60cd43ae82330dfe2d1c4748e270822390c52641c5865e05240e286e905c20c3419a86ff1c4e159c3bf8b3e8df72b143bf8b388dd30c345c986e9007b092c19789ef11d200f40cc82b31732269201ec30508fe3e3401e46e985c21b9e52686e58292176c59f46cd844e27ba2edcbd10bb50b3616686c785a60afe120825883f708d415f82ff03f61932357cbcd06691aae3228bb28d4b257c346ca4d080a2cfa335c9ef0ba623a22f5c66d0bd5198e18181dd040e391419586370f7e062403c85870b0a074422d88448ca70c9c6764641864e339c469866a8bd70cac2f584531f3a199c2c287fe850f0c0c39780c7017a0a1c7228639034e10b22f0c83b0e722a5a2edcfed066a0c2c48a45d3949a208457c45a7853209b22cac48b076a0fbc61242b7892a04c431982b704e915fe66b88c686670c2c11483328aeb0bcc55a45558d3222022a1c6cd110114a60be8e351a021abc3cf450993361bfa283ce3304a50af616682bc89ff174c3fa425b84b6302a269c3030ad613d4329444f9bea0e5465c422d8c3a08b2210c3b30a220eaa1f8cd0d05a614a2148c5a70aad099e3398fa6847717b4269414781fa180a07bc4770b922ff2004c43f0012001c59640ef83c60082042c29b0cc5020e17d8135064a0a6c11e8f7d17f609b43e387c304ce0fdc27f4009810a05640038009010a051c041843f01ee1d0c3be823b09ca2d3a041c08502b202140a380830012001c14880ee81ef1eec21040ef887e027418087bb08421d043a18e270efa03dc52285711c8a16142a9844f07e218dc19385ef0c8202f407740f78f7610843a08e2701ed1166485822b12010fc6355895c828f001c7614121948a03de3d9895881df3aa422981dd060202741f380b9028e00fc36a8020810b0214003808d887e2382042c085000e10fc4f583590d720232072c30301dd022e0728042810b001c0048085087e0a4404540ef847a1f1c22c408b88922d32042c0830012001c21f8084810f0c2c75540858c6e02140438135065a022c05f804300be04842aa808d8e861652045cb3b090a21843a187490d721df434c8543169e25ec22786c70116268a042c32f0c6e12840438135065a1a2406485cf010a02fc02180fd00be0a4c0908ac70ff605fa042c087010a023424286e8811b12943a187490d320234447844916a502363be830b0eaa225c52485db0ab233aa043c8e112222562042c3f11675020e0418007011a021421f89c702b222ec2838358810b02340048085010e03bc5dd8d6e816b08f407b85090eb60a6405a40ef811a35e2042c08d0106001c21f893b138e021457a408d82ba10fc0438083001203bc004800702c20bd404687bb08421d0c35c877d186a15d41ac873b11c915d622489ec810f10fc04344e5860a2f6216ac3770e39021e003808702c22bc2042c4890109021e003808702ba1392043c007087e1eec59d857f10c1020e0418855010d04461538d00810f021c04182d5022102ce17d866d0b7a02cc5cd85650ae904460048d79065a04d431b80070bc202fc08880428bc300242148d788baf2f6c03a42d582c210fc0ae82d48b2b221c59d42d58012001c04680ef8ce21ce2046c0ef12b1020e0438007011a10fc272815901060b52148c66d100102360438007087e05840ae87bb011903be24480ee810f021c148427383be09ca22cc23d05321162139c23d0b92))) (q (q (ReplayFast.packedGroup 6 0x1bc0358020803b00741818635007a00fc09a80b503ba135c1948bb10d2218843df80990fe214640cd805f085a030412d84531d2902d601f815d007a1ce405a801d007a00fc072822f013a05a40d585f300be05fe6448d07025231f20b4c01d007e056405a803d01ca08bc04e866d0a4a03a40bf866d007e056457c8e170dfe1c043c386b9033a05a45a3419d9c3e23b20bfcaad1166056c56740e5807a039439c417b8132157a072c0e50d0e10a401f40e5803a0c0c01e8687007e156431a8273096d02d600e803d060618d40be80b50b7a0a9c408871b1d221b540bd40b5807a1ce400e803d007e02d42148686816b04d419280e4807f00f439c803f016a19ec338895f159607145ac417b8e722fcc2e4882b06c61fc412081a3085902d600e803d047a00fc14b831d060617244518bf2813b2be45268229134900fe0b3803d10aa007201ec03d02ba362401e801d007e0c0c0bf809d14c62a6449284df153a19c41e68a8f0baa042411a87f308c626a204ec0b502fe00f401f831f003a07740b0817b013a067411b81db12c208c461741db975a257a04ec03d007e0c7c00e81dd02c22d6c5678445046e02745a5419d92623304617417b916605ec47640b582fe00fc00e803d02c219c41e681db033a02d4566808b169102d613f81ff107612f430780b483ff111456241db91d622cc438883b11bd05fe01e803f063e00740ee8286807f00f46c4803e81170c4c766403f952e022c01e8161007e05740ed817f03fe2d520bfc17f122907fe56582eb04fa30ba01fc08b007e00f40b08a51159e057411b88ed12c60d940808c530d6d076e0bd88b2807f00f4664803e833b25842228956811700f40ae86a501162d620c5c00d01f502761b286bb0dde03b4175801d060618d4610825102de1694102847701320fd4715408b807a3a9c01fc3bf16a900f657c803d003a076c04585eb007e31ac0ff408b807a076c01f82ad011631ac343809d02ce00740ee84d7017e0ca47298e4b1bda062c602409d94c62e4c459408b83b600f401f808b152e076c0b380bf008603f4603408b803a07741818a6311662e4c15c86a7184204d405f8bb102de022c4b98204807f0074266872e807b076c01e801d013a1b8c0ee834f007e0fac0ca81590dc20c0c722819d152e007404e81dd069e05bc37180e905c208dc12786ed186106762f586a703ba298c4988acf05c20cd45bc819d0dfe2b142168cc110a20af201ec01d03b607741a7816f02b21b84353809d0dc603a41568225046620f42d2821b007a2492119c01d013a1b8c0ee834f007e0fac0ca86e102b204cc1818635033a0cac4d4859d0daa092407a8e790cbe1e3478c8bdd180e354c6ce8a98844b04cc1818a6305c20cd410d87010b4a1bb441e824f046a26a20edc1db15f107e623686470a9d076e54b81db03f208e20edc22503f2007404e86e301d20564170869b1d561c0437681db13321694145866d04661b9412941db83b624c2129ca5117ce284a112c1f9044a08e634d81fe844b08cc00e81f9013a1b8c07482e10d363aac37f87010de21bb40ed89990e5a183c5aa4223861a1424755421b85c2141c19a41f995f2086c0fc830f046607fa10dc68d03f107fe54b8b9311d107e60fc801d06062f645ac41f995f2293454b830b03f22e4c11988e883f32be45aa81f9061a07fc44c8b93140907fe54b830d02920b842ed8b9311a907e62228b4708fe04cc0fc849b1a8218042058fc90b16145c21941f9953a294417086e483d702e47dc417b90e22eb4475403d9532137c54e401d803a2d6401e8af903f207ac0bd803d15f208f414b80f683d700745ac803d15f207ac0fccacb02ba257c6c481c589be2d520bdc03d15f207140bd8acb152e00745ac803d03f22be20bdc03d15f20c7411189a5152e27bc00e8b5905f218d40b0815d11d2257c0768445168e11dc10d8a4d03fe0d0c0bd864f1f3613e42d98285034e0b6a0ffc9a503fe1adc375835905d22cbc2d28b8e8437089410d4223807a2be454b801d16b207ac56581f9975a05744af41eb807a2be400e8b5902ba257c0cc868c803b00f457c801d038b36245aa401d807a2be433887390c1a007401e8af907820abc75383be803b00f457c83210ce20be414e801d02ba2b2c5aa895f0bc233245a341bf8b922fcc3ba81c50a46363417f859f0b922fcc3ba81c5017e06fa0e2c7471d1a14120dfc4bf00860bfc291873f044505fe5098a05175a293a05ac6fb158a1b14376886c807b071459789ef007a02d40bf895f02b223a45658b5908f60cbc0df8a97078e1bfc3c3873902d21a1c5bb8b46837f2b2c0ac88e916b208dc2c7812f061e18cc17180c519c21bfc0f586f882ff02d4565803d13de325c5ac40b5807a2d6418781f9038a2cbc23d89ef016a02fc0ac8b3f174223a45a3869716aa06644d2822b17721c0436d86ed0b76119c4d2849113de0b8c31e8a971b1603b4127840904a608e427385a90ed62f4c3af857d0ab902d64af8c33016a06fc01ec1f913de0b8c0e28b2f00962d5401e8acb0822257c05f8159008623a407e864b152e12fc5a385d502fd192e17189890dfe1c0437886ed0c95163e18482e30f45104659f8355892603aa01ec1c5165e07e40258b55007a10444af403d93de00f411589a5033207e201ec30d038a2cbc0fc804b13de) (ReplayFast.packedGroup 6 0x103412c410f83f6043a142c70b050a067c36842af81f22efc5f542a39ad2109c70041bb85b61a8208ac1151a862dc208acdc703763272087c0bf06522ea408a810f0fce0a7604b8250830701b40c1428b904a32a2143c2d3058e2fea142ce810e150a06688862a84ff064c355871b057d06c60d880ef05a62fea13ecdc517be33ea139c0391b2103be07781b083ff0b4c0ff82da84b714b429984da837f2fec0c68cfc800f0574003401f85ea0a8a003c009003e001c125805704a63d7c12d80d1037e0eac589425b837e02d45894253865204d40ee82fb069a02843488620800f092c02b80bf0652001c5d48115021e025c12881fb0fcd07360ee82fb039906fe1ff8b12803f0024250801f05fe092c02b80bf0b3e06fc021407580c201d2128c1e30eed07ee2058bee81cb150c072419f8996131c3054057887e015a0aac85502cd015e02b81550012067c0fd8b4f0493111c1198b1083f701ec761419f82c223820c0c8f3080a235a0aac05702c206040038c4302a9060600381810892310c5ae41818b6a001a0aac44910ae23ba0a1c94f0b0225a2060c76d02a902ee2028ada816f390c46b40b3928a0fcc4a740b1940e195c02b800900f6058421f82490286225a02bc01300122dfc6bc40138026015c0ae8a2480f711ec0c0405782ba015c0098a6e80eb02c4679852280af015c009800902ba128403a82fb016e01ec0cf84610d1101ee059868900f502de03a8009014205742e18c43087e111c053c86715b901d6004849f09420944053852103ae01d417f8bf30eea07ec2b184db0a32148a03ac0bb012e11d40ae86891a2a032406080750a960f5a053c2510012057425080a70d1202dc32c40a7893e0cb431b81351a2a032405385d684a3057412480dc844b089402142499886002211cc0d707a507fe0c28e72833f0cb409a8d15019201d428a81e10c0905062c08aee81cf105446b40578026015c0ae81591179015e00980570012039c0ae843f18862bc202bc057002600240a0815d15fe0c642c08371087e0fb43498c4315e90506004815d02820c642c0844906e22c041f686928283057457f40e78942057400f405780260574577401380ae281c224800900ae039c0a08013153d05060a08057033e070e21f8a90833f015c42b8aa081cf039c0a0c05702b2229a073c00900ae039c543819f087e2a52073c05701ce32141728a8903fe2a92073c05708ea102c073819f154a3f3c0a0419f85ca07fa0a0c40b154e29a42ba845081cf215c54540578892015a05dc0bb17fd02de31b849d026a039c5f983cb1779015e0048057016e056444d40b780ae050405b8a530026050e0e183ff047102de52985c3016e020c14d823d026a092417f8bf30eea0f6c07b826d0ac6067c1fb81430c5909262e1832f016e0a6c2508685189d02de05b884a847310fc2238a28838710fc3498a488283015c0a0879514a5050605b8e1f01d22f5a05bc6b90e02282202bc44900ad01ee05082fb0192345428a85a280af01ec004805708c2070a059c721014215bc4b682390b8e0bfc2cf80b3093e0cb40a08c09056202dc291423981422f1205bc0a10ade0bfc20d8187160e168c0ef8517016d070e004805703863b0c02b81c302b223bc185847b065e0e9c2e485030501070e17f85bd0cda193468a859f139d015e00481c305f60cb431b832f026a128411c86891a2a032428a824900ad08e611c8251188605640464251814209446218253045210fc4d1425386160a042708e3684a30a9c29442399886076e21f8b4e838700240ed832f09421a240ac830b04921d5c0e1823907da0e9c75e42499a2a127c1968637026a029e5de83b7014d076e004815903b6310c11882490eae3a6c38087070efa1bf411c81a383461292124c15911e108c6113888a83b7310c11881da8473120c2428b3a846308c4119c3ff0d2508c621f822f888e2c420edc30b03b6089c4fc41c38386039c0ac843f11c5070e07381c283af043413141c38d2610fc5a941419742350440a82990679039e24f8637026a2ef41dc83b7081609e45d2883f18f222d407c814080f7039c0e1832f0942075c343807b0011075e47f80088387070c0eb830b065e12844fd8227050203a439c8fc30d0d070e0e181591116128c46b41c3838627dc2518b40838700242de82e50616306c22385d30385075e0ac88f281cf002407381d718862d7a0a9c5c30223103c0788f5c816f1f9c407843d082602da073c0e702a60564004811105ce0c2c46b84150b021e2c1b882138efa068e1f68480822323d400480a111b610543c88699129a21fc2e1811082a7002407382e50142163427581530426306a0a9c2e503fe2d040d185f101e203e40a9422584c602da109c43f0f5107fe2c08c1a81cf05640ff80090426039c4794213911a10fc621888883ff1d5c0ff89fb183616044f141ff81ce07fc5af40e78946039c5a141ff8616089c0edc281033b03a47e140e781ce06720e2c77d090106ae2f48c4c81670cb405941a38b862f020cec30b1792089c37f87071c6e2e5c3c386fd09ce121c20a8e93094a164c22385ab10161daa0b4c1310202146c0a582131f1d0546186868a823b1f043e940e5862e0542060cf2f098e395205acec9076e0f4c5ea886680d701ac1cf844e80d70e341cc839b195d00fe030811c807b)) (q (ReplayFast.packedGroup 6 0x28a40568b0a8147066422c4095865611f404f83010f4a028c1f38e4501ea3d4404a8f828243002400f84e501ba0482057c01f001202bc06ec5ed093604cc31b840b177a10cc1db83b918f231cc3fe85171cbe2dea05ac3ff016902be01280dc805b04ec49e401f8892007c05788ef122210fc5c98965005a2d3200fc0090892007c31b813302b20c1404f8b7b0eea0cec05782e1038a27dc4b28b4116f203ac1a58b4d028a294c1938d4103ee09145f641c585c203a42b78721103e169426e82091d5605bc28340af889208b2016c0af005902ce04f83ed0166138c1dc81e912b1070627183b903d1007e00f81590892078c176801f004a12840e281c104260c341848b751269084e004809f05da0cd413487070aa61bf419d84a507da0f4a0e0c009004a128449f8b7515621f3408086c5042607020e2c44903c60bb411681830462002421f84a512b60fb47f681c50e0108c63a48699118e2592116c02515f5078e00f844908f200942248b0105c212842448b7901d6078c5a941e997ae0d1401e88330ff904860ac812112ce2de45a74121804a2bf200fc009004a1284090844903d23b0c05c822d003e02fc021842f03ff04d424d8637177a115c0ff8e76845b04d424d81e9001218dc0578bbd045a2e4c45b84e90b4a115a116c30b142d07fe07485a50f0107a60048025117e10fc42b8af2824300942508121089223d421f8b9316a60c240f1cb7515ad04860128449160102e66bc802581720024012849b0242012c76140b98012078c5d781610171078e0f1800706b9078e004816103c610fc0f48438824304840ff800900ae009424d81c283ff04846c481ff024236240908009087e0d943f580250d6e126c71384490ed1048602b812106ba2ebc0e1412182c210fc090822d175e2382116c12103ff058421c412182ba07fc5d783650d6e389c21f812083ff078c21f800903d330f40f441fb90ae2cf20f4c8571699078e21f88f9175e2d3a072c13101c9000e065800283b7138c1db883108ad0286050856f060639120ebc3ff0f2d073624f8d150ca61a220a1c143122d06fe5a183f3163d06ee5518a6f09fe29920d8c637065606a43df866301fe154c2b582cd00021d2a01ac035047106a604c81cc80af092c02b4095844202520cfc2c71981064e3ba83ff084214e41d9418d8ab62bf20abc3051f16158c41a41558d6e1ae40aa8db8817702ec50e41559c4e1e1c3e2414f8cc21c0209dc1e9144904565908b0d080a28aa07bc415168503c6118889a81df039c44d405387c6014a064c2bb010902f6431862c80f332a46118d80803f1a24064400b8c6e0cac3df82fb0142002c75289a880170bec0ee80a1012207341058cd5017a0082003c4a10496015c003801f0012055417d81dd063e002c0508ea504a9007e0048b7f00f2007c05cc1db087e0924470407b887e256200fcc43003d01e60048b7f003e01ec0038d78803f002403c80070496015c250847516fe059c00f80b90a7e2c4c4c781fb0816398c3b381148173092c02b80790942001c5bf816701720c7c17a8343003e02441ff814f023e098c01e8421076614e427a84f3096902e619182f5052e0d0a03ec3ff00f901e65bf84a10876001c125805702ce01e405c80ef0682066411e831f05ea024411f81a90bf217fc0d28097006200840c686ac81df12841258057000e2dfc0b38079047a0d04340819901ed02e611e8341063e0bd404881b11a8204ec0ab8585037e046203cc4a1000e2dfc0b3824b00ae024403c8b13023e0ffc131803d1ebe0eaa03cc341063e0bd421d840b036209e4077807901e102460f180b90772024403f40bd817a1b1a0c1c4830f7501e60ab80790a6d03c60ab831f05ea060c0cf80cb00d2034402d8251107200844e681fe80f3055c25f831f07fe2e3c5eb85b7016a07ec078850505b601e2077c157032639c407741b188761a045f985c90aa600040d880f717f609bc16e80f1050d06c65f9855300021dd416986c7017202f42d641a9847a0bd41ba419f85ea0cac0c1846b0336016c0cf82410da614140f5419f82ae0cac35682dd0bee08743d04193865619742fb81ba82af161c2fe87a082a7386c2c4414f971e09945eb40ef8a0a1e8200ac23d029e009c13640078012092c02b82530012092c02b8007017e03bc021801505360ca41538bc302ba12840a9821d17110446116861d09b2149a087c3ff075103be0038015054e0a6c1258057021e02fc1948f5f035203bc2898d7b0a76055c22e827881df092c02b8007002a0a6c194810f017e3d7c0d484a102ba054c34285c303ae0a9c088862701de067c0c98055022a111c0d841d788ea03e46168be5083d06a61ff83a90f620eaa0a9c007002a0a9c14d824b00ae02fc2e1832905fe1ce45f987750ac6054c30d873701de39c40d484da836310fc4c540158496015c003810f017e170c19484a104b2075c13f8043002a06c419485c3017e096423a819b0042103c078841e8363092c02b8bc3058e08fc02f81b084ff0ca42e180bf04b2075c13f810f02ba1a1414083290b8602fc12c828501e21072142c0bf03360a120ebc0bf03ae0694142c29d00410a0614084d705a60b1c142427f8652170c05f8259026a18d417f873917e61dd40a986c704fe0b74143c1e30336008212cc47501f2063414382af083e) (ReplayFast.packedGroup 6 0x1ee339807b00f9007e239801e80fb0cac69d407b8bca3e7a02bc61303e207cc667404b81121cec3c183391dd604f2016c48f1c860ed41af83ef015a0fa200fc67910b9004e2468f84801305045124007800e012c0ae802d00ae012c004801f002629bc23a843f1522201c3308a650e020f1a02bc009003e2a84224847b153e16ec21f8f0f1521012e0168009003e10fc02588571521012e025801f15421124177404b803e249c016801f122229ba016c04b114e007e00f807b001210fc22380ed0186169423a82331e1e2c4200fc07b005a10fc1b286b90e86007c24384a5037e0d9435c8701003e321c35b800900260ffc5a78b8f15fa0c7c0ae88f900ae16fc2d782db1982259a00fc01f16c101ee0168447087e0234049804b00f6232417680090096004c1ff84810ef61e1434c8c8700fa2e3c02b88bd0b7e16bc18f815d05b633044394093809623c202bc3671d6500b602b8d8900ae002400982f9063e11242238ec3163a024c23d83ff171e01c41d7802d03c9024e3ba80910c6a2f5c5c781930b6600f409b80df01c21ab46628367021d015e02b80930e8a00246b785bb087e0252049c009087e02342dd8b8f00f90236025843880af007c004808d00ae0bac21f83650d72024c3808b9305961c4a02bc04b003e22e44608237188a0b8421f870100ae239a046c00900260284046843f0126244434f809f100e02c204fc0a30025024e00f8b03190a2bda046c04b003e002421f844911ce321447b407d8096238203dc01f11e6012e0048007009610fc2238a91015e29da025c07d009600240ac808d090e321c38386fd00f6108c05984a480f7056403e807a811b007c0ac896900fb012c170848901d60514004804b05c23fb437f848900fa0c340098e090156024c19181a50ffa067c5bd407d80960b84244852b01fa03ac5bc801f001201f40588ad5015e3c6c387407d803e00240258b79016202bc591404b82c2012a02bc6ed17ae34dc5c7404b809618f40048447013e015c05a8ade80af002404f8013012211f43d280f50ffa01f456f404b82b2012c21f8afd0012027c0468057015e111c56f4057801224ec55583150bb2111c2dd80a6809710fc004801300962bf404f8091060a02943ba86e30b763ae43fe856307ee3c7426d8af102320dac387404b803e002400984a10d0e2bf40d38156805b151470d4013817200b400980bb0096321c38086b906ca015c37f878701dd012e0258a248177015c025802d0026007c21f8a271496227c5c98a1b0892045c52d85f51b1d012e016815d009600b400980570176039c3c88699190e22f205dc31906ca2e4c35b81410e6902e60ae802c8163007c5a8404b805a057400f802d0026015c02580870e021ae4218405782b200b600f8009005a015c05880bb10d60d9422486b912321c04101890f119a3624119891a80af00b402b8927017602e418c802d003e050c38c878b10ea21ca05dc057005a249c05c8487005a007c05d8161127902ee170814317a502e6016801f12d100b60048489005a02c405c80dd087e02ec1b2815510ae28ea06ec0b9005a02c424480bb12220d942248155144228fc6c48a40817702ec016889a817700b405c80b1091200240b080bb01ba02bc07b82e117a6007c46240f782c2289206ec1610162007c51182e10f522f4a05dc0b116f2289205cc02d003e295a016c057001203dc05c840501ba10fc0168857150900b605c80dd01ee122421f891105e610143188317026200241b280ed08921adc2f18e270f0e0404223874f1f2e07ec1198ab3042e00b405d40b981ee122402b800901720bcc08a83650d721b043a18785034502e600f80b911e5045600f8aa281ef037408a840500ae047407b83cf15150476202891108922d046c48aee822b037400f8b61003e244457f8d891219037606e801f0301037605c84050012037408e8b3b015e007c2238114823b101402b8b79150d037620281610012037408e80af088e2b6a08ec16115d903760b0810302821f5a05cc16100ae007c0258aa3062e122400f82e10bf63822057c09f07fe0702046c1610097007c57f402d853e0c7408e4025823210da00fc007003e00940258aa105ce0024057892702b2229c23a808d003e00b40578927017e2e840e140af803e00240128911087e11244538a9101ba2a7a046ca65087e26240a78a90809700b400f800900960d72012c01f004a29ba016c01f0026015c49380570012007c0168911011a229c21f80dd1521023600f805706b900b600f802500ae29ba00fc009011a10fc1b286c10f0a00b44888b930d3e0ae4610816f003e1c542a981f11dca242c0c189ea803f00b40468b9306160d9435c8701188a244421f8009003e02bc0258b4f12ce201c56940af922e29145b58a54805b0234076843f0012007c012802d00962bf406185a5012b11d47878af0805b10fc004801f004a00b405c8af0805b02341b286b71c4e0094016408d812a0484057813b011a060e004840b03fd04ee09d801f0012012c04a88f0827702bc0048095003e023405cc49f026a18dc05c4121812a009445e40b98bda32645de83b7035a3d22057c0b9012b056405781210c7a002404f801f0496037421f813b012a02d4117413b8306002404f82e10f6a3aac3808707088e1df437e8e41094a169405988671c12)))) (q (q (q (ReplayFast.packedGroup 6 0x18e4310402182c2005401382d3048a090c07d802101fe0244147819900b6015c3f88d1880af059400e818f01f2132406180d100e6015c03f83bb0179030e26481c50249015e0688056817b05144458c3d017a048202bc27101ee03b402b81f480b7059400e85cd0c920104103805b01a201fc22f80c281f3053c0c0810f0d46055a061c165003a192402d80d71e32000e0f1800280b702a40928115023a156c07a402780b6059400e815d0af60c8c0b08015052a0664110821d01fa15dc16e86390c6e009c31d81190f6e16942e680f901a202a407b80ed018504660cf87d7028d03e62d280410f5605144458c11030100561918b6505ea08f414b816116e6059400e811901d206640d280f9043a00542d28d831a7a030c05480d10062177c31c85cb0fb503e60f581a701f20aa20f5c29304c604640b2801d16e60a5c17a8b650cba087400a86150d0100560cc81a5047a09b439580148233046428e82f5052e069413c411985ea0a5c79181f1055206940d387170fbe087407cc23d052e069417a832304de06940ae832303d63c2407c81188187045406180f684c70a5c0d282f5064607ac0d3827904c6228213cc23d064609be0f88f2304de2edc38b85b70d5909c6068826b80ae3b9a0dfc3c30ee61d340df42699a9a04a464f42658ad23342112c2fb04120fc4102417b82f6089212cc539084214fa12acd4f02523282129c99d1b4a2402128ccbd07be31ea127c2e706a900260048afe8387070c1c58397073908066b28d6106f2356a0efcdd11bb60f0c66d409b8c56026c31741c38716070c1c883791969070e65783851be105ce16c879c811f077c047807f0776346a070c8bd11de0804470409581c202540b28ae6812b038412780e103862cd404a840304a22cb424b81731662096412a417383862cd4070809508060944596840b08de05cc0b18b33015e233a04ac1c3166a03840af894904a6058c46782591662025459980af10a6083c59642598d2e03143d38b2c84a703841878497165a375c365878f0ba22cc44298b330cf216ec779424f82be25220e1c0e10386100c12941c381c2093c237849902be12cc4a481c302c6231c46787270e01094e070824f042e2cc42258b08849f094c127425582c6233a129cb2d01c211bc68f840304a3110c584424f965a03c4172824f0eba2522127c15f01c1092624c82cf03ba07845018d3a84031834078410985ca1d72078c24901e200740c98907038103c612480f10ace0804084816310e504262ea8dd71c4e042437f8ba28403058c47740f18492058c4778873061a375c71386cb0dfe1e3c2e888f301e2231c47840f1864e080426082df1116054421580f08493057c120c15901bd08fe00e81c0800b19e4002423b8dfe0d1c15a423988e625d2118c5c31d9d08be2c987e10bb9020e14c823d064a04d404187c30b620684347422d91261c02064c29b047a1bfc0648700833b022c116890a811727ac09b848f045e222c11889c9061a040c04580a700ce27e40ce85e2846304dc33f822f0116029c17a82a504620c1c1a14231826e08bc04580a700ce27e415289eb0206222c33f848f0292178c07488190b86047c138862f0506080a117c163026d08b60af81368117222c076808b13d6085c4fd831b092a08b42f18b8713f108b607e81010c0617d44e042178816125c23786730bda08ec7d286090a2e0b4420b8fc91061022e445821713f6042c04589c0842f222c18d8ecc842704041a941259aa234840928ca48407322c0958d0882a73a240a941ff93f60d4459a41fb854225220fbc88b1d6a233a0f9c103020a24ca0f8c2d7004e09aa0f4c23701da093a0c2c1850591055617d82dd1072319404c815483cb070406f81bb814e30f405d4155858a2dba0a6c493029902b60738e4301d5029e0aa80a702be249a053c02d03ca02b2016c15503ca29bc05388a708de00b4548840b150e124c0dd8aa31a7e299476286c50d723bac70f41bb82aa00b45488771150e100453f83b5019e079405388a70caa07a44de80af154206ec2028a068377029c45385250e5e06ec54f41e9814e229c53f8155092e0d6415b86b6805b055423780a7114e0794537830d019a389c37f802d018a2a8a016c1e514de0c340aa80cd0d921a5424c84b30806100453b8a7f150e1654016857b1326281a0f2c16502a9001e0038b6c813b001c04e401d800e00720f1c0071b1507160038be08387001c73541c1800e2d5a0dfc00707f506ce00383f8835b001c4f441a3800e2d1a0cfc0071249064e003895e8307001c57c4181800e26ea0abc00714f905560038a96829f001c54d4147800e2a720a2c00713e5050600389088277001c4ec4137800e27ba090c00713e104760038976822b001c4d3410f800e229207bc00710f503d6003899481df001c4d240eb800e2cfa073c007149903860038b2e81bf001c47440dd800e2b2a05dc00716a902e60038b58816b001c4fa40b3800e2c5a058c007163502be18d84950e4e1e2c36281b3029a173c0a340ad800e2a5c0b1800714de2a5c45382e50eba3fb454886ff0e02125c20582750e4e2a8c3378aa0814f001c0b18a96814b34a4699837d1a59028e0ee8cf71c8900963008024814301fc01e403f88320eac207803e813f13cc78a409588e619e425940938806250a046c2e701d5) (ReplayFast.packedGroup 6 0x124c01a83570d6e389c3e78553040e062403d853903a20ac4762828d130d00d601381b10006059457e8493065607740d486370f7e03fc00582fb011e00640d28e790146020474186b71c4e3b1456940278006059400582fb03620cac0d486370f7e03fc73c80a301020774047801900be010c0d2893d12660c2474c401998560552009c2e5061203b411b827b0de61bd435c86ed0e0604f44cc81e909de0cc2003cce510d9000e00180dd0032064c08083130026001c075823f092614f4013401982ba004a003c0a700260bd411f800301ba001c152815d03260c4c0b080df05e600d436289bf019a02e45d781a2800f01cc00c81a30176001c11f82f3004d001e00180dd09be02e411f816101be112c0598233012a1a8c09b80390d8a001a01cc23f02c2037c205832105ea1ae43be80350aea33ac1ab86430072116c0fe832105ea3a943e381890682150201cc5530102000c06e8313026208fc3188235041a0b040f68136806b08fc3be86430d720d5c00180dd062604c43188179046a0b040f68893026d006622280ba802708fc0c1800301ba204c00180dd0dfe1c047138013000e064a009c6b9000603740c18309047e056406f855709c22e32003c0911d89000e00380a70006060c17080130326025c02d40038026064c00c80b9092a000c0738317000e058406f823f014e15cc02d4019800e058406f800301ce004c0c980a7007202ec5d78ba70345004e0098019175601fa00cc01901ce001c053818306162e4c1204019800e029c0088183047e056402d80df01fa2e4c0cc86b305721a7c61081b701dd004e05c800702ba05640c180a70e8a037a003c00701be021c0ac8192800f001c0438192800f08fc0978041030618c411e8057026a00d405d89d10346001c07380bf102e04dc009830f017221042f7819901de03ac03a822b091636a411d8cf900a636c2009c041030608fc09a8035017608f402b89d10346001c0738817026e092c13b80790026195442085ef033203bc03a822b1b5238dc5cb8db10a16139c1174013817e08f402b89d10346007405c8685091a196c0758f5f125e33fa003c041030608f402b830b00f2001c2e785ef002602e2003c04103060c2c108823f003a015c06d8113000e02743c48fdb1c6e14642d281cd09d9001e02b80db022604340208183061608fc00e8083026e006411381d90dbe08642bd81cd000d020e3f8852880f308fc3c5878700f1001e00e80410d0a02e4108818301d6001c2c684a318ee020c09b4087808205240b38041030600d405d823f05ce021c3ae81a2810f010400e8057010e02e407980e7080a03aa01ac01d00ae00d2043c2fd026608f41938d131a7e18046a08689052a146410e854d00be06bc0cb818504d901e60bc801905f604da020c01d008101ce0ae819280b7029c02d819300e6058400880df06ca1adc71380ac80e7016c0c9823f014e0bb400e818300f2060c186805701721a143578db30446039a02dc0a702ba060c12083650e8a1ae405c87010086021c05f80e680af016c054818300e602e402b80bb0536029c3a2824080af02a4039801d0d0a016c0c180b902b2037c3a28697014e068c0ad8299022e2e8440380e90196015a02dc0a9047e01cc00e868500b6064a039c073030602a614f807f817600e600e803880e708fc1738073032601fc04bc0fd0a56024624980ea80ff01cc0c9823f003a01e6173832f0eba2e140d14073847e007414481590086037c05f80c7019e039c18583731726154c05383d302f6071201ac03903060704306868900b6064c03980b91a7e00d2039c15901be1a5c0ad81a301d2045c5d080cb0515016e0c182e702921d747f6816703461bfc69f80b91c4e165c0564057813a2e0a01cc0410072029a020c15d02c2064c06f8011052e08f417a81c102f21b140564039838230f4013402f9f02075200ac201071e0e0c6ab401182ca000e0b080390006057411f80df0172311c0c94003833203bc00a819900820a7c008802f000636cc6f081bd037232a41ec8d80800700540088199008200bc2fa83490005010600a801d03c900e600885ef0c0202ec01ac4450345000e05480d7000500460b2801d00220702018c473003900460188011053e00540dd4011802a029c0b2815d00220054018803503320c8c0f1819306ca308435b82350572389c14a80cd01fa068c5fa87a1017100d60b2801d1e020bdc0638e450aa603b436781c080630594013c16101bd004600a832300221ef40b2834305f20b1414a819901de009c0b2815d0062063c0c887111a7e3942018c4c9038a3bb406b80d1014e09ac0ef813a804f0c8c00881a703321ef40d2801506860b1414a816502ba05842bc80fd00623c2423a8d3f02a639440134031806234fc7af80a71832222c0d680ed1a46109468e40318af600c460c8118806305043eb80b4804f035c1ff876500f100460d2833f0021008604a89790ab626aa008c165003a08740b080150042004401380310992066401a8041038a36b46ef81b9037a35fc01c8ca4808300d426480f91a7a37ec0e28d7f1bc605c412681450d9e222a01ac115023a03dc35180f48063008400880970062009c00a8221033215e40cc83230c72015c06b8037006a01041ad405782ca03641ff80ef015214fc33a8e48804f0c8c0ee8c2b0fe2)) (q (ReplayFast.packedGroup 6 0x542e4801d001210040b180310c6a106401685530aca000423683bd001e006c07d402d806200740048303005900be00e8009080200c418186350ad613f47348207094e05ca00ac009003a00c41818015005b12c47344015802a191440040158c8a166c21680910e720ab40d082b280131dbc00a802d003a12ac00480d100620c0c31a840b02e6017c1054015802a00740af8165010e058c0708afb12ca04245a64015801200542e480d1005a0074255802f019600fc22b8d24807f00f42258012802b0024068802d003a12ac017815f010e058c1818c29002a10742e286450412082c0ca80690fc900be7528031060618d400d840f03f100b600e8009006212cc24b802d00e2004c4048046805b007401884b3092e0c0c734856b00861f2c00480d102be0594032808702c605dc39c82b3032a08140ee858d01c2029c0768db50d761ad409680a300e601d403c8daf04a6040c1148a44802b01b403787110026202429f802d024e0052004c087003a00c40af806b09a600bc004841d1052106458c80430c8a016400e8031001210740b285c9163220a40af808702c603643f8808f007e0184009837f014e03b4070408f80620024043806b09a600bc0e4807f84060176093812918fd016600e81650156031c02c8209039e025a004c031010e01ac269802f03920022022c5b30a0100be12c806a8013007402e8009006201ac269808702c60c0c03f802f09aa133c29b8a931f6a026460e402f80d600bc20b85b30fb2096c2888045002500be2068d7104b600ba03fc03117e617240be83630aca105c01785a10139002602e80e9006201ac269801d02be1f2c3b78087060618d424b87711db2102c02f8f470c0619f42d285c90b6605cc2888d170c32181c12d82070416023c1b4816f018e30ac3f8872f1f921b5418380a7043600245128aef076224f202ec05d0ede00c400e83030c6a125c76c840b00be17240b9803b0415017600e815f010e058c1818f090e22047c03085770756172411e805d0b4e01fa051c14302061ea204ec25b03a9025e03a82028123059400e408f8606073c12d856512f9021e7ba801c80d701ac1d9801280ff004c29f806a80eb00740b180e100e601e40808103158e1fa403a8b511c4e304a03cc01d12b225940f980570fd225a203ac1030e9e2d42039c93d02062bc202fced90c8a1dc202ec17d030e14fc789805c800f001c6b68b6680bb0eb40e1801280b704440094053845a3a6a022c26907020952009c01315be008e0b280028027008c0098053016601fc24c866f0e7201141f684011456057c0538945012a2c341708151042601dc03c8b10808b02cc011807f0cde021a011c01300a62c7c515805b128a323c586401380a602cc0228013163a28ac58f830b044e08a417389d3131a058c02e88c88027008c00980b312862c82022c023002602cc3e58b208047014c00980b307da10045158b21012a2c3411382290932274c4c680230cde130423983030fd20cb47348ab7128a15ac2b28077174a01145888b1d0e7220ec05340238166058c46482e500a628ac1858b1f00462c7402ec07500be05f42988ab6804702cc0098b2102c6014c515805d0166052401140538166058c58688c900e6023c04480b300a6100404a408f919201cc75186bd0e4602cc0298401011e0fb403f832b09322c7c04a866f076a0f2433486670aa614542c28c36811f014c1f680b300e6100404a8b0d0ab60d640448e1480f3180455b40538166058c464807f00f201cc171808f0cde014a047c0b3010f12b403f4053963e241c0298fec81071ae43808dbc80ff004c590407980b6251203acb1f052229da039c013164202cc0b180730e02016c4a28dbd119101ce46486b913a6002c1b28a7680bf0a6425c405380a61c02009c0b30f5a02cc0098b1d00ae2c4424b80c50dfe102c13a805d82be251202bc69701e1004e02b8b1f002602ca02bc2e700b6251402b805b128a02cc0b180af1191016e0af80b280a72c443938b1e80270cbc03380a715be19e47d68013170e014c464830f1622057c766894480af1d745884053962a014c464805715c202c4084894680af0594058405382c602c2021c4551ddd010624b8984805b02940168d2f06f234aa016c3830059005600a8d651ab20df46af402d871e349a011c10b156e19cc18580131196008c1138229163e25144c689d30c6205a411a8237005a0a9c2e18362804719cc00988cb1192042c1858499066e1c0435c8f67042e035c08f844d02fd004e46487cb00263dd4200802302162adc1888067008226dc2a88a72808311cc0858ab70b76193c1618d3b1f4a173c588819d044e1e6a011c65115bd004e3288adf1192019c328810b156e0c240af8a2b04ce01ec03e892901a616e42e7862f0556008c0da86f70d96004c48f80cd14e900e624b8002806b057c00140278cba39c4282401980ba33ca005c63703520cac00581b10f7e03fc73c85850ae2009c478800b03620cac0d486370f7e03fc73c85850ae2077417d808f003206940018165004e235c02f8043117a159c1278872804f009c0d88b43004e000c0b281a90c6e0cac3df80ff03ba06c400582fb011e006402f804315de15fc4a74027800605940d4863706561efc07f81dd0362002c17d808f0032069402a819b1cf2028c0408587004e) (ReplayFast.packedGroup 6 0x124c03d809b006a003c011804100661fec19a86ff1c4e130c05583df07c203646ec8e050056000c00c805480830c3424982e3066a1bfc71384c301560f7c13e80d91bb2337c69881ef0056338c6cb40338052010401989ea808300a402080451446271c2028ea515ee03ac64040458926011444b8879045204e2022c7b505ca1aa452240419556011426286b1142100ce17d800500ea2aac022857f159100ae01583a9001d00ae00783a3074a03440158f6900823d7a017c25f043d00ae6f08cdd1bba00bc6e940298052004c6b440299aba00a400780d1199a00ac1d2802f1ad500ae01480d1199a032c674804d1ac500a66a58c8d0056017c1f6806b0132217c6718d45005213c40db8ccd018e33a416a869d1cce00ca031c00f00e214d4009806a80b700e4078401f9fda0c343b04011801e007c0088096803f004c0078011003e0ea2012c2f315f9007e007801f0026034476483b710c606d479f40118a3e003c0318793036a01b413281db09c60ee423280bb036a3d7c091856100d6004402d806f0049004605d80a500c23504008868280db14442718793076e218c69c4063801e018c06880bb00d5018e0078511097602ec05281b500da136c70d85490a8a018c2b08583103901b627a84f301ed01560e982b2807f004c05f80b901dd00f61d5803e80670e84019802b192500de2658be8804f0854013401f89e601fa00cc01f00323d4c047401f8136006400f8037006a07ea01bc0191ea6007c00780930a6a00d401b861f01620154036806f01a2107420b846501c600f42c6406d8c4a003c29a80131dda1d6419e827280ab21a448188fd0d4623ea01bc013006e379a00fc00f0126008c00c857b003e026c02a81ff015207da02ac06d092a0152036cb6101161c24321401f8af6023457e809b00da31240b540198a1a007c04f800f0a6a030c00c80a100de3b4c05186288143003c00980190756030c00785350026105c69e806980c23d7a00cc00f0a1a14bc232840b081e103426d81e100d200643f8806308ca004c20780690755006600980d900320eaa034c0d10196028201ec069007902a624a87c8812307cc563810112b1018601c80b480b7029428b815280b30b946de875d109e1c045a7877d136101560458bd2808b0114458405180462bf404686ce806f188c067400f9e36004c01f800f0a26072c028853b006e3102028c0551eb101260458334808f091c21a811a8027004c05e8f1b01ae016a009c0d7017a02cc054804700263c6c7a34013817a33bc009404786da004a022c105020221ba01fc0590121003e007803f0091003e0228047001e37c2022cdf5008a37f2024c04900c237ba001c051000503de399800280f301e4001408f811e000a03dc07b000503d63a8800281e708c400140f187aa000a021c04300050106020800281df3d9c00140ed8882000a075c2490005024e0498002815f02bc001401f803e000a073c7270005039668f800281bf180c00140dd8ee2000a06dc10b0005035676c800281a71f2c00140cf9de6000a066ced70005030e2378002817f126400140bd8806000a05dc3fd000502e63398002816b12cc00140b38962000a058c4af000502b62558002815312a400140a588e2000a03ec07d0b21028e001846f10b1027636180028137058c001409981322e046464099825604a468540979006000a03fc0d10f25016602c8047001e32aa028c3fd08e212cc068845f1cdd004e03f8051002637ca048c091195a01446f7409180260114659401d8b92007203cc77d0e7601e2047c67918b902364e4818d0129022e17282e3111502261938b7c810f09746de407f9962011465b407d800a11a203dc04309ed01e6393888a80ef27244fd89eb0d2e27da03ac23d05f63a940ee81a90ef20c8c27d820480db0bcc178888a80d303fc651406786ee06ca032c37706c1004e1ca801280c30e4c009405f8722004a02cc39b002501461c4801280930e1c00940478702004a022c37b002500fe1cc8012804b126c012403189260392017c38f037d00b623b8044803b08e400e402180ce007200dc31b0d5d005e00b818a800f256400a88e1158e001c5784015842e000a007c38d0025001e00184990ce604041898277029200540078fa700fa01ec08f80d3000e029c033800b01163d9c06a8401012a132412b80890042332a003c1010626001a007c01505ca000c24c8673005a00bc4c0800f1ece006c1b280a6805f000c24c8673005e3d9c20182170026110c522402f802a000c24c8673001e08a41098f670036029a016c1010626052435b86b91c4e1c04762814b0926094c1998a3c8037000c339824905f619cc2e1840301aa026c1308204802b000c24c867300363d9c1f6840101aa085c04a802d014e019c15385c31a020052016c003093204041898b671d9a173c52280771675006e001867302020c4c03e807b01a6006c00380a680370a9c2e0862e802b003c52a808d092628f2007c003001e089c10b819c801f0b941098c5102a2029c37f87011c4e1ae4721813f01d2000c1188b3a801b179c42d40098a1e05d2002c00901ae007400484030026058c007800509621ce4024836f1b42005c00680fb00fd001600e84970012100c1818005081631640178f1b002610cc2b68110801f007400480310606014400e80090952))) (q (q (ReplayFast.packedGroup 5 0x404a809b13d627ec03c801d13f1003e004800f002601c414c80d90156017400f401181060022001c003001200e433b400d9b7a0022001c00d0caa008c00980c3002201dc0028683000601a401e4011800202544a08008801b003400482e5002603b41868b93014e02bc0048be7061a2b4c5a1829b0d52006c52a400d80120b943ae8009061a0b945c98be7014e2b1c0108b4f01920cd2004c09b006a21cc0068005001200d40008011018a1c0435c809506b2242a008c013001a034c01a8968801b00d40068009000202544b389690d461d1448580a70022018c48089a1101a154c1e28081002e1de448b401785f600d4009894d04521c0402980e7010a071c0488d48802300d44b480090186008c009868312ca018402b8958801b00241728035018600040118013017e039404a896712ca1a8c61e890b014e002c0f38917066a155c74c83730e0216940408553078a33ac0b6896d0312009448082291b85002601a8023127900060008023005a2bf40048233001d00260008023013622f2000c001002e154c052809b006a003c0098873005a23c4173800901ca075c479887d17ce00440d585668013026c478803510e6008c07080d50b4a18fc4634001805a002405f863705ca005c2a98001006a004c3498967061a1d746de8b4f0dfe03545de8e27168613e42a3814d174a03f406f400980120b94009869300561d745a74009801203440144009801e016c011868303ae0024008800f046626aa004c00f00b600e401180350026132c01e806b06d21a0c004800d0c3e011a014c00f00b6005c011801300e21a0c271846500520ea41b381da805b005c0078013005a0994210800301a21914433402b814a004c01583d101a200ca015c00f002e00d4009803300e2240c008802b0b5e00dc3084033801e3d7c04b402f8136235a00bc013001e1e4c068806b0842033430b80a51c36026c07b8e770c3e3a8412d85b70b3200ec00b80df1f6900ae268801100f900a627983a500120272012c01301ca022200cc2e50049000e0098043006a0104007802b0006004c1d280d10032025401480328033004c007802b074a01ec1518019167500ae0098035005600bc02180f4808300bc07a40339c02337c1e18df2805f03746874029801e00a402784270032019c7748064803301ec01a802f00322562017c02300f600a401a8072803300a409480330926049c080807b0136003c00c8071197a036465b80ab07ba030c5e78087016a02fc4734019806601ec04d80230032318465e8c631bba34d470080cb1a060f94706802f0ff60acc155873101b62d42019c0d1018e094465b4019861a) (ReplayFast.packedGroup 4 0x1e001809b004622f401088f1001200e400a87ef11e5000e00481310002008c00180070206123c006809515de2bfc1da86330636083c76686c50d96029c35c86d90f1e0d6420389c9000a2bf42e885e315f603a40618106801b000400480070206000c0118013012a2bbc06180e501a62bec57e8c3d0d46029c4e4800b144a390c01886c5080e15d2003c023000e0034009800315e2034c00c8afd002a2bec57780090186102c2ba804b187a1b144e480a71c86002c5124007801a02fc00180090002008c0098ae315ca124c00a80d315d22bf461e8a6b000e039c3628e431d8a287c554800b1a8201440748026801b0034056800300120004011809515de2bc457f83b5056e1adc1ac89c9000a02bc57e400d8006008c00980dd15e1001e00980ee8007000c004830d0046026c01a8b93014e004470f80e9001a1bfc7138dd7001e03cc5a880db000d003e0008009061a02545c980a7000600441ac800d0e021bfc7138dd7002e0014011800f02da2d845a780bf0016102c060400f80060004004830d012a2e4c053801106b2003438086ff1c4e375c00b8e830102387c0748005044a06243be82e50026003c03a801b16a22d344d18b4f00b2291405f832716fa25ec1148efe80370014011801300361a0c06e401b8072180443b8640802f)) (q (ReplayFast.packedGroup 2 0x374205868304ea001437f8048800f0024001809b004622f41868007014e00fc479800d00721e9c755400d8136000c01188bd000e029c170800d0011001e001809b004622f4004802111e20b9c003800d8eba2382003c0010006026c01188bd004223c400480950262005400388f3080e12544638555005d) (q (ReplayFast.packedGroup 1 0x26c00988bd012a001c47780e1000a034c47888c711861bfc38080a71c4e01e400580b71135001600380030136008c07088f3007222f4004830d0026) (ReplayFast.packedGroup 0 0xc00480010046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28385 : (runProg 6 (evenMask 217) (s28385,get4 s28385 0) p28385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h56 h64 h72 h76 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s28385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1139,Z5512,Z1139,Z1139⟩,⟨(R u72 Z2071 72),Z6384,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3044,(R Z7775 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z247,Z5087,Z247,Z247⟩,⟨(R (R Z1384 u19 19) u28 28),Z5623,(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨Z2382,(R Z6754 u98 98),Z2382,Z2382⟩,(R Z3311 u120 120)⟩,⟨⟨(R u12 Z518 12),(R (R Z5204 u56 56) u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1534 93),Z5750,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),Z7150,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩,⟨⟨Z922,(R (R Z5336 u56 56) u120 120),Z922,Z922⟩,⟨(R u44 Z1823 44),Z6010,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2807,(R (R Z7521 u28 28) u64 64),Z2807,Z2807⟩,Z3876⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4600,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u83 Z1193 83),(R Z5534 u103 103),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6502 u28 28),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,Z3091⟩,⟨⟨(R u72 Z289 72),(R Z5119 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1448,(R (R Z5648 u56 56) u120 120),Z1448,Z1448⟩,⟨Z2435,(R Z6831 u28 28),Z2435,Z2435⟩,Z3357⟩,⟨⟨(R Z562 u76 76),Z5238,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2649 u56 56),(R Z7243 u28 28),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3649⟩,⟨⟨(R u83 Z971 83),Z5403,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1850,Z6078,Z1850,Z1850⟩,⟨(R u113 Z2939 113),(R Z7545 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4180⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4648 u103 103),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1287 93),(R Z5564 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2250 44),(R Z6562 u98 98),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z340,Z5147,Z340,Z340⟩,⟨(R u29 Z1483 29),(R Z5685 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2502 49),Z6876,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3458⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5271,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u80 Z1651 80),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2680 u120 120),Z7314,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3758⟩,⟨⟨(R u83 Z1017 83),(R (R Z5450 u56 56) u120 120),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1936,Z6156,Z1936,Z1936⟩,⟨Z2987,(R Z7661 u88 88),Z2987,Z2987⟩,Z4257⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4724,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,Z5588,Z1347,Z1347⟩,⟨(R u109 Z2320 109),(R Z6626 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3246⟩,⟨⟨(R u65 Z440 65),(R (R Z5179 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1501 29),Z5716,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),(R Z7015 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3542⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5304,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1787,(R (R Z5871 u56 56) u120 120),Z1787,Z1787⟩,⟨(R Z2757 u56 56),Z7364,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3816⟩,⟨⟨(R u93 Z1077 93),(R Z5482 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,Z6262,Z1987,Z1987⟩,⟨Z3023,(R (R Z7722 u28 28) u64 64),Z3023,Z3023⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4557 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1144 u88 88),Z5518,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2107 u42 42),(R (R Z6450 u28 28) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3049,Z7810,Z3049,Z3049⟩⟩,⟨⟨Z267,Z5096,Z267,Z267⟩,⟨(R u83 Z1394 83),(R Z5629 u103 103),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u45 Z2386 45),(R Z6767 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3316 u120 120)⟩,⟨⟨Z531,Z5217,Z531,Z531⟩,⟨(R u29 Z1554 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),(R Z7177 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3619⟩,⟨⟨Z927,(R Z5374 u103 103),Z927,Z927⟩,⟨(R u44 Z1827 44),(R Z6026 u64 64),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7527 u98 98),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4612,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1206,Z5545,Z1206,Z1206⟩,⟨(R u44 Z2199 44),(R Z6518 u28 28),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3100⟩,⟨⟨Z298,Z5125,Z298,Z298⟩,⟨Z1457,Z5654,Z1457,Z1457⟩,⟨(R u80 Z2470 80),(R (R Z6838 u28 28) u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3375⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5248,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1593 93),(R Z5794 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2654 u56 56),(R Z7249 u98 98),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3684⟩,⟨⟨(R u83 Z981 83),Z5411,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6094,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2967 u42 42),(R (R Z7634 u28 28) u88 88),(R Z2967 u42 42),(R Z2967 u42 42)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4684,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1304 u81 81),Z5575,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6572,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3199⟩,⟨⟨(R u72 Z383 72),(R (R Z5153 u56 56) u120 120),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1487 93),Z5696,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z6918,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩,⟨⟨Z724,(R (R Z5281 u56 56) u120 120),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5854,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),(R Z7335 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3764⟩,⟨⟨(R u83 Z1024 83),(R (R Z5460 u56 56) u120 120),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R Z1948 u46 46),(R Z6192 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u106 Z2991 106),(R Z7680 u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z4313⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5057,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1353,Z5597,Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z6662,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3261⟩,⟨⟨Z459,(R (R Z5183 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 Z1505 29),Z5722,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),(R Z7067 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5309 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z5962,Z1800,Z1800⟩,⟨Z2777,(R Z7376 u64 64),Z2777,Z2777⟩,Z3842⟩,⟨⟨Z1095,Z5494,Z1095,Z1095⟩,⟨Z1999,(R Z6290 u64 64),Z1999,Z1999⟩,⟨Z3029,(R (R Z7729 u28 28) u64 64),Z3029,Z3029⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z5526,Z1148,Z1148⟩,⟨(R u109 Z2121 109),(R Z6474 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u44 Z3060 44),Z7844,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u72 Z277 72),Z5103,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u83 Z1403 83),(R (R Z5639 u56 56) u120 120),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u45 Z2396 45),Z6798,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3320⟩,⟨⟨Z554,Z5225,Z554,Z554⟩,⟨(R u29 Z1564 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2604 113),(R Z7205 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩,⟨⟨(R Z931 u81 81),(R Z5382 u103 103),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1831,Z6046,Z1831,Z1831⟩,⟨Z2893,Z7534,Z2893,Z2893⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5551 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2235,(R Z6534 u98 98),Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z322 u8 8),Z5132,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1464 u76 76),Z5660,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u80 Z2481 80),(R (R Z6847 u64 64) u98 98),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3427⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5253,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5811 u56 56) u120 120),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2669,(R Z7264 u64 64),Z2669,Z2669⟩,Z3697⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R (R Z5427 u56 56) u120 120),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R Z1869 u108 108),(R Z6122 u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2976,(R (R Z7641 u28 28) u88 88),Z2976,Z2976⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4696 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1330 u28 28),Z5580,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6590,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3208⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5163,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1491 93),(R (R Z5702 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),(R Z6949 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩,⟨⟨Z750,(R Z5289 u103 103),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5859 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2731,(R Z7348 u28 28),Z2731,Z2731⟩,Z3793⟩,⟨⟨Z1031,Z5467,Z1031,Z1031⟩,⟨(R Z1972 u98 98),Z6210,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z3005,(R (R Z7692 u28 28) u98 98),Z3005,Z3005⟩,Z4336⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5068,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1357,Z5607,Z1357,Z1357⟩,⟨(R u109 Z2357 109),Z6682,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3294⟩,⟨⟨(R u106 Z495 106),(R (R Z5188 u56 56) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1509 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),Z7087,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3572⟩,⟨⟨Z894,Z5318,Z894,Z894⟩,⟨(R Z1814 u103 103),(R Z5986 u28 28),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2781 u120 120),(R Z7503 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3854⟩,⟨⟨Z1108,Z5500,Z1108,Z1108⟩,⟨Z2032,(R Z6360 u28 28),Z2032,Z2032⟩,⟨Z3033,(R Z7735 u98 98),Z3033,Z3033⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4580,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1170 u19 19),Z5530,(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z6494 u28 28) u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,Z3083⟩,⟨⟨(R u72 Z285 72),Z5110,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1441,Z5644,Z1441,Z1441⟩,⟨(R u109 Z2411 109),(R Z6820 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3339⟩,⟨⟨Z558,Z5232,Z558,Z558⟩,⟨(R u29 Z1568 29),Z5781,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z7233 u88 88),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3642⟩,⟨⟨(R u83 Z967 83),(R Z5391 u103 103),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u44 Z1835 44),(R Z6058 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2921 113),Z7540,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1261 29),Z5558,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2239 u108 108),(R Z6546 u98 98),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u72 Z329 72),Z5137,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1473 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2493 49),Z6857,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5260 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5823 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2676 u120 120),(R Z7309 u28 28),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3735⟩,⟨⟨Z1002,Z5434,Z1002,Z1002⟩,⟨(R u109 Z1906 109),Z6138,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2983,(R (R Z7646 u88 88) u98 98),Z2983,Z2983⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4716 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1341,Z5584,Z1341,Z1341⟩,⟨(R u109 Z2316 109),Z6606,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5169 u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1496 93),Z5706,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),Z6957,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3524⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5299 u56 56) u120 120),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1736 u42 42),(R (R Z5865 u56 56) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2752,(R Z7354 u98 98),Z2752,Z2752⟩,Z3800⟩,⟨⟨(R u29 Z1044 29),Z5476,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1976 u98 98),(R Z6246 u88 88),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3018,(R (R Z7704 u28 28) u64 64),Z3018,Z3018⟩,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5082,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,Z5615,Z1376,Z1376⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6746,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3302⟩,⟨⟨(R u106 Z505 106),Z5192,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1530 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2553 113),(R (R Z7107 u28 28) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3589⟩,⟨⟨Z907,(R (R Z5323 u56 56) u120 120),Z907,Z907⟩,⟨Z1819,Z5994,Z1819,Z1819⟩,⟨(R Z2786 u120 120),(R Z7513 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3868⟩,⟨⟨Z1119,(R (R Z5504 u56 56) u120 120),Z1119,Z1119⟩,⟨(R (R Z2055 u8 8) u56 56),Z6370,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3038,(R (R Z7747 u64 64) u98 98),Z3038,Z3038⟩,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4551,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1140,Z5515,Z1140,Z1140⟩,⟨(R u72 Z2074 72),Z6386,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3045,Z7789,Z3045,Z3045⟩⟩,⟨⟨Z255,Z5088,Z255,Z255⟩,⟨(R (R Z1385 u19 19) u28 28),Z5624,(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨(R u45 Z2383 45),Z6755,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u12 Z519 12),Z5206,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1535 93),Z5751,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),(R Z7151 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3616⟩,⟨⟨Z923,(R (R Z5348 u56 56) u120 120),Z923,Z923⟩,⟨Z1824,Z6014,Z1824,Z1824⟩,⟨(R Z2810 u56 56),(R Z7522 u98 98),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3878⟩⟩,⟨⟨⟨Z35,(R (R Z4605 u56 56) u120 120),Z35,Z35⟩,⟨(R Z1198 u88 88),Z5536,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,(R Z6510 u28 28),Z2189,Z2189⟩,Z3093⟩,⟨⟨Z290,Z5121,Z290,Z290⟩,⟨Z1450,(R (R Z5649 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u44 Z2440 44),(R Z6833 u28 28),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3359⟩,⟨⟨(R Z563 u76 76),(R Z5239 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1590 93),Z5787,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2651 u56 56),(R Z7246 u28 28),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3675⟩,⟨⟨(R u83 Z972 83),(R (R Z5404 u56 56) u120 120),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1851,Z6082,Z1851,Z1851⟩,⟨Z2942,(R Z7556 u64 64),Z2942,Z2942⟩,Z4187⟩⟩,⟨⟨⟨Z88,(R (R Z4679 u56 56) u120 120),Z88,Z88⟩,⟨(R u93 Z1292 93),(R Z5565 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z6566 u64 64) u98 98),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z343,Z5148,Z343,Z343⟩,⟨(R u93 Z1484 93),(R Z5686 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2503 49),Z6887,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3460⟩,⟨⟨(R u80 Z708 80),Z5272,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1654 u88 88),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2682 49),Z7316,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩,⟨⟨(R u83 Z1018 83),Z5451,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1937,Z6162,Z1937,Z1937⟩,⟨(R u106 Z2988 106),(R Z7664 u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4265⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4727,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1348,Z5593,Z1348,Z1348⟩,⟨(R u109 Z2321 109),(R Z6628 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3258⟩,⟨⟨(R u65 Z441 65),Z5180,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),(R Z5717 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),Z7029,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3546⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5306,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1788,Z5872,Z1788,Z1788⟩,⟨Z2768,(R Z7369 u64 64),Z2768,Z2768⟩,Z3818⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1990,Z6270,Z1990,Z1990⟩,⟨Z3024,(R Z7724 u28 28),Z3024,Z3024⟩,(R (R Z4407 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4559 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),Z5519,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6454 u88 88) u98 98),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3051,(R Z7811 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z5098 u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u83 Z1395 83),(R Z5630 u103 103),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u45 Z2393 45),(R Z6768 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3317⟩,⟨⟨Z538,(R (R Z5218 u56 56) u120 120),Z538,Z538⟩,⟨(R u29 Z1555 29),(R Z5762 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2589 49),(R Z7187 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3620⟩,⟨⟨Z928,Z5376,Z928,Z928⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7529 u98 98),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1212,(R (R Z5547 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2203,(R Z6524 u28 28),Z2203,Z2203⟩,(R Z3101 u108 108)⟩,⟨⟨Z300,Z5126,Z300,Z300⟩,⟨(R Z1460 u76 76),Z5657,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u80 Z2471 80),(R Z6839 u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3382⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5249,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1594 93),(R Z5795 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2662,(R Z7251 u98 98),Z2662,Z2662⟩,Z3689⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R (R Z5413 u56 56) u120 120),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6106,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2970 u42 42),(R (R Z7637 u28 28) u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4687,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,Z5576,Z1307,Z1307⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6578,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3205⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5155,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1488 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z6927,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩,⟨⟨(R Z745 u16 16),Z5284,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5856,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2719 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3765⟩,⟨⟨(R u83 Z1025 83),Z5463,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1953,(R Z6194 u98 98),Z1953,Z1953⟩,⟨(R u106 Z2992 106),(R (R Z7688 u28 28) u98 98),(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4316⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5059,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1354,Z5599,Z1354,Z1354⟩,⟨(R u109 Z2326 109),Z6666,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩,⟨⟨(R u12 Z460 12),Z5184,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1506 29),Z5724,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),(R Z7084 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5310,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1811,Z5966,Z1811,Z1811⟩,⟨Z2778,(R Z7387 u64 64),Z2778,Z2778⟩,Z3845⟩,⟨⟨Z1098,(R (R Z5495 u56 56) u120 120),Z1098,Z1098⟩,⟨Z2001,(R Z6354 u88 88),Z2001,Z2001⟩,⟨Z3030,(R (R Z7731 u28 28) u64 64),Z3030,Z3030⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1151,Z5527,Z1151,Z1151⟩,⟨(R u109 Z2122 109),(R Z6476 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u44 Z3066 44),Z7846,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z282,Z5106,Z282,Z282⟩,⟨(R u83 Z1406 83),Z5640,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u45 Z2397 45),(R Z6805 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3328⟩,⟨⟨Z555,Z5229,Z555,Z555⟩,⟨(R u29 Z1565 29),Z5776,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z7206,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3637⟩,⟨⟨(R Z932 u81 81),Z5384,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u44 Z1832 44),Z6048,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2895 49),Z7535,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4627 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5555 u56 56) u120 120),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2236 u108 108),(R Z6536 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z323 u8 8),Z5133,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1465 u76 76),(R Z5664 u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R Z2482 u108 108),Z6848,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3433⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5254 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5812 u56 56) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2670,Z7266,Z2670,Z2670⟩,Z3704⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z5429,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6126 u28 28),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u106 Z2978 106),(R (R (R Z7642 u28 28) u64 64) u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4711 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1333 u28 28),(R (R Z5581 u56 56) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2313 109),Z6594,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3209⟩,⟨⟨(R u72 Z392 72),Z5164,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1493 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),Z6950,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩,⟨⟨(R u80 Z755 80),(R Z5290 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1733 u42 42),Z5860,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2734,(R Z7351 u28 28),Z2734,Z2734⟩,Z3794⟩,⟨⟨Z1035,(R (R Z5469 u56 56) u120 120),Z1035,Z1035⟩,⟨(R Z1973 u98 98),Z6214,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z3006,(R (R (R Z7696 u28 28) u64 64) u98 98),Z3006,Z3006⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5069 u56 56) u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1358,Z5608,Z1358,Z1358⟩,⟨(R u109 Z2358 109),Z6684,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3296⟩,⟨⟨Z502,(R (R Z5189 u56 56) u120 120),Z502,Z502⟩,⟨(R u29 Z1510 29),Z5740,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2549 113),Z7089,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3574⟩,⟨⟨Z897,(R Z5319 u103 103),Z897,Z897⟩,⟨Z1815,(R Z5988 u28 28),Z1815,Z1815⟩,⟨(R Z2782 u120 120),(R Z7504 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3855⟩,⟨⟨Z1111,Z5501,Z1111,Z1111⟩,⟨Z2035,(R Z6362 u98 98),Z2035,Z2035⟩,⟨Z3034,(R (R Z7740 u64 64) u98 98),Z3034,Z3034⟩,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4588,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z5531,Z1172,Z1172⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6496 u28 28) u98 98),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3085⟩,⟨⟨(R u72 Z286 72),(R (R Z5111 u56 56) u120 120),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1443,Z5645,Z1443,Z1443⟩,⟨(R u109 Z2420 109),(R Z6823 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3351⟩,⟨⟨(R Z559 u76 76),Z5233,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1569 29),Z5782,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2615 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3644⟩,⟨⟨(R u83 Z968 83),(R Z5392 u103 103),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨(R u44 Z1836 44),(R Z6062 u98 98),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2927 113),Z7542,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4640 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1278,(R Z5560 u103 103),Z1278,Z1278⟩,⟨(R Z2240 u108 108),(R Z6550 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z331 72),Z5142,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1475 29),Z5679,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2496 49),Z6859,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3454⟩,⟨⟨Z671,Z5262,Z671,Z671⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z5824 u56 56) u103 103) u120 120),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2677 u120 120),(R Z7310 u98 98),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3739⟩,⟨⟨Z1005,Z5438,Z1005,Z1005⟩,⟨(R u109 Z1917 109),Z6146,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u106 Z2984 106),(R Z7652 u88 88),(R u106 Z2984 106),(R u106 Z2984 106)⟩,Z4251⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R Z4719 u56 56) u120 120),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1342,Z5585,Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z6610,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z406,(R Z5170 u103 103),Z406,Z406⟩,⟨(R u93 Z1497 93),(R Z5709 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6987 u28 28),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3528⟩,⟨⟨(R u80 Z807 80),Z5300,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1737 u42 42),Z5867,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2754,(R Z7356 u98 98),Z2754,Z2754⟩,Z3810⟩,⟨⟨Z1065,(R (R Z5477 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1980,(R Z6250 u28 28),Z1980,Z1980⟩,⟨Z3020,(R Z7707 u28 28),Z3020,Z3020⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5083,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1381 u19 19) u28 28),(R Z5617 u103 103),(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u109 Z2363 109),(R Z6747 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3303⟩,⟨⟨(R Z506 u76 76),Z5193,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z5747 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3591⟩,⟨⟨Z908,Z5330,Z908,Z908⟩,⟨(R u44 Z1820 44),Z5996,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2787,(R Z7514 u28 28),Z2787,Z2787⟩,Z3873⟩,⟨⟨Z1120,(R (R Z5505 u56 56) u120 120),Z1120,Z1120⟩,⟨(R (R Z2056 u8 8) u56 56),Z6372,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3041,(R Z7761 u98 98),Z3041,Z3041⟩,(R (R Z4539 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4552,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1142 u88 88),Z5516,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6394,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3046,(R Z7793 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z256,Z5093,Z256,Z256⟩,⟨(R u83 Z1388 83),(R Z5626 u103 103),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u45 Z2384 45),Z6756,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u12 Z522 12),(R Z5214 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1536 93),Z5752,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2578 49),Z7165,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3617⟩,⟨⟨Z924,Z5358,Z924,Z924⟩,⟨Z1825,Z6018,Z1825,Z1825⟩,⟨Z2828,(R Z7523 u98 98),Z2828,Z2828⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4607 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1202,(R (R Z5538 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u44 Z2197 44),(R Z6512 u28 28),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3096⟩,⟨⟨Z291,Z5122,Z291,Z291⟩,⟨Z1452,Z5651,Z1452,Z1452⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6834 u28 28),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3372⟩,⟨⟨(R u12 Z567 12),Z5242,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1591 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2652,(R (R Z7247 u28 28) u64 64),Z2652,Z2652⟩,Z3680⟩,⟨⟨(R u83 Z979 83),(R (R Z5408 u56 56) u120 120),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1854,Z6084,Z1854,Z1854⟩,⟨Z2946,Z7559,Z2946,Z2946⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4680 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z6568 u64 64) u98 98),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3195⟩,⟨⟨(R Z352 u103 103),(R Z5149 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1485 93),Z5693,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z6903,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩,⟨⟨(R u80 Z709 80),(R (R Z5273 u56 56) u120 120),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),(R Z7319 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3762⟩,⟨⟨(R u83 Z1019 83),Z5453,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1940,(R Z6186 u88 88),Z1940,Z1940⟩,⟨(R u106 Z2989 106),(R (R Z7666 u64 64) u88 88),(R u106 Z2989 106),(R u106 Z2989 106)⟩,Z4273⟩⟩,⟨⟨⟨Z141,Z4731,Z141,Z141⟩,⟨Z1349,(R (R Z5594 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u109 Z2322 109),Z6654,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3259⟩,⟨⟨(R u65 Z446 65),Z5181,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),Z5719,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),Z7039,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3547⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5307 u56 56) u120 120),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1789,Z5954,Z1789,Z1789⟩,⟨Z2769,Z7371,Z2769,Z2769⟩,Z3823⟩,⟨⟨(R u93 Z1083 93),(R Z5485 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1996,Z6274,Z1996,Z1996⟩,⟨Z3026,(R Z7725 u28 28),Z3026,Z3026⟩,(R (R Z4408 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4560 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,Z5520,Z1146,Z1146⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6458 u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3052,(R Z7814 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z275 72),Z5099,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1396,(R Z5631 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2394 45),(R Z6778 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3318⟩,⟨⟨Z550,Z5222,Z550,Z550⟩,⟨(R u29 Z1556 29),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2602 113),(R Z7203 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩,⟨⟨Z929,(R (R Z5378 u56 56) u120 120),Z929,Z929⟩,⟨(R u44 Z1829 44),Z6034,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7531,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1222 u8 8),Z5548,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2209,(R Z6526 u28 28),Z2209,Z2209⟩,(R Z3102 u108 108)⟩,⟨⟨Z320,Z5127,Z320,Z320⟩,⟨(R Z1462 u76 76),Z5658,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u80 Z2476 80),(R Z6840 u98 98),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3384⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5250 u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1595 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2664,Z7257,Z2664,Z2664⟩,Z3690⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5422,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1867 u98 98),Z6114,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2973,(R (R Z7638 u28 28) u88 88),Z2973,Z2973⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4691,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,(R (R Z5577 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6582,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,Z3206⟩,⟨⟨(R u72 Z386 72),(R Z5157 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1489 93),Z5699,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),(R Z6931 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩,⟨⟨(R Z747 u16 16),(R Z5286 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5857 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2720 113),(R Z7344 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3771⟩,⟨⟨Z1029,Z5464,Z1029,Z1029⟩,⟨Z1966,Z6198,Z1966,Z1966⟩,⟨Z2994,(R (R Z7689 u28 28) u98 98),Z2994,Z2994⟩,Z4332⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5065 u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1355,Z5602,Z1355,Z1355⟩,⟨(R u109 Z2328 109),(R Z6670 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3291⟩,⟨⟨(R u12 Z471 12),Z5186,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1507 29),(R Z5726 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),(R Z7085 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5313,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1812 u103 103),Z5974,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2779,Z7390,Z2779,Z2779⟩,Z3850⟩,⟨⟨Z1105,Z5496,Z1105,Z1105⟩,⟨Z2030,(R Z6356 u88 88),Z2030,Z2030⟩,⟨Z3031,(R (R Z7732 u28 28) u64 64),Z3031,Z3031⟩,(R (R Z4455 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4575 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,(R (R Z5528 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u109 Z2128 109),(R Z6478 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3079⟩,⟨⟨Z283,(R Z5107 u103 103),Z283,Z283⟩,⟨Z1409,Z5642,Z1409,Z1409⟩,⟨(R u45 Z2398 45),(R (R Z6818 u28 28) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3335⟩,⟨⟨Z556,Z5230,Z556,Z556⟩,⟨(R u29 Z1566 29),Z5778,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2612 113),Z7207,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩,⟨⟨(R Z933 u81 81),Z5385,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u44 Z1833 44),(R Z6054 u88 88),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2901 49),Z7537,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4143⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4628 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1254,Z5556,Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R Z6538 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z325 u8 8),(R (R Z5134 u56 56) u120 120),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1468 29),Z5666,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),Z6850,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5255,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5813 u56 56) u120 120),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2674,(R Z7271 u64 64),Z2674,Z2674⟩,Z3729⟩,⟨⟨Z989,Z5430,Z989,Z989⟩,⟨(R u45 Z1873 45),(R Z6130 u98 98),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2979,(R (R Z7643 u88 88) u98 98),Z2979,Z2979⟩,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R (R Z4712 u56 56) u120 120),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1335,(R (R Z5582 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u109 Z2314 109),(R Z6598 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3211⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5167 u103 103),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),Z6951,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩,⟨⟨(R u80 Z756 80),(R Z5291 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1734 u42 42),(R (R Z5863 u56 56) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2742,(R (R Z7352 u28 28) u64 64),Z2742,Z2742⟩,Z3795⟩,⟨⟨(R Z1041 u88 88),(R Z5473 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1974,Z6218,Z1974,Z1974⟩,⟨Z3009,(R Z7697 u28 28),Z3009,Z3009⟩,Z4347⟩⟩,⟨⟨⟨Z194,Z5074,Z194,Z194⟩,⟨Z1359,Z5611,Z1359,Z1359⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6694,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3297⟩,⟨⟨(R u106 Z503 106),Z5190,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1527 93),Z5741,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),Z7091,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3575⟩,⟨⟨Z905,Z5321,Z905,Z905⟩,⟨(R Z1817 u103 103),(R Z5990 u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2783 u120 120),(R (R Z7511 u64 64) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3861⟩,⟨⟨Z1114,Z5502,Z1114,Z1114⟩,⟨Z2041,Z6366,Z2041,Z2041⟩,⟨Z3035,(R Z7742 u98 98),Z3035,Z3035⟩,(R (R Z4499 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4592 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u83 Z1187 83),Z5532,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6498 u28 28),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3087⟩,⟨⟨(R u72 Z287 72),Z5113,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1444,Z5646,Z1444,Z1444⟩,⟨(R u109 Z2421 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3352⟩,⟨⟨(R Z560 u76 76),Z5234,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1580 93),(R (R Z5783 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z7239 u28 28),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3645⟩,⟨⟨(R u83 Z969 83),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1837,Z6066,Z1837,Z1837⟩,⟨(R u113 Z2928 113),Z7543,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4643 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2241,(R Z6554 u98 98),Z2241,Z2241⟩,Z3158⟩,⟨⟨(R u72 Z332 72),(R (R Z5144 u56 56) u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1476 29),(R Z5682 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2497 49),(R Z6862 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3455⟩,⟨⟨(R Z692 u16 16),(R (R Z5264 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u80 Z1644 80),(R Z5825 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2678,Z7311,Z2678,Z2678⟩,Z3741⟩,⟨⟨Z1008,(R (R Z5439 u56 56) u120 120),Z1008,Z1008⟩,⟨(R Z1920 u103 103),Z6150,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2985,(R Z7654 u88 88),Z2985,Z2985⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4720 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,Z5586,Z1344,Z1344⟩,⟨(R u109 Z2318 109),Z6614,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3242⟩,⟨⟨(R u1 Z408 1),(R Z5171 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1499 93),Z5711,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R (R Z6991 u28 28) u64 64),Z2522,Z2522⟩,Z3531⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5301,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1765,(R (R Z5869 u56 56) u120 120),Z1765,Z1765⟩,⟨(R Z2755 u56 56),(R (R Z7361 u64 64) u98 98),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3811⟩,⟨⟨(R u93 Z1070 93),Z5479,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1983,(R Z6254 u98 98),Z1983,Z1983⟩,⟨Z3021,(R (R Z7711 u28 28) u64 64),Z3021,Z3021⟩,Z4367⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5084 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1382 u19 19) u28 28),Z5620,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨(R u109 Z2364 109),(R Z6752 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3306⟩,⟨⟨Z512,Z5199,Z512,Z512⟩,⟨(R u93 Z1532 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2557 113),(R Z7124 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩,⟨⟨Z920,Z5331,Z920,Z920⟩,⟨Z1821,Z5998,Z1821,Z1821⟩,⟨Z2801,(R Z7516 u28 28),Z2801,Z2801⟩,Z3874⟩,⟨⟨Z1127,Z5507,Z1127,Z1127⟩,⟨Z2067,Z6378,Z2067,Z2067⟩,⟨Z3042,Z7770,Z3042,Z3042⟩,(R (R Z4540 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4556,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1143 u88 88),(R (R Z5517 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2083,(R Z6398 u64 64),Z2083,Z2083⟩,⟨Z3047,Z7803,Z3047,Z3047⟩⟩,⟨⟨Z265,(R Z5094 u103 103),Z265,Z265⟩,⟨(R u83 Z1391 83),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u45 Z2385 45),(R Z6763 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3315 u120 120)⟩,⟨⟨Z525,Z5216,Z525,Z525⟩,⟨Z1553,(R Z5753 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2586 49),(R Z7176 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3618⟩,⟨⟨Z926,(R (R Z5359 u56 56) u120 120),Z926,Z926⟩,⟨(R u44 Z1826 44),Z6022,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2831,(R Z7525 u98 98),Z2831,Z2831⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4608 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1203,Z5541,Z1203,Z1203⟩,⟨(R u44 Z2198 44),(R Z6514 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3099 u108 108)⟩,⟨⟨Z292,(R (R Z5123 u56 56) u120 120),Z292,Z292⟩,⟨Z1454,Z5652,Z1454,Z1454⟩,⟨Z2469,(R Z6835 u28 28),Z2469,Z2469⟩,Z3373⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z5243 u56 56) u120 120),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1592 93),(R Z5793 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2653 u56 56),(R Z7248 u98 98),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3682⟩,⟨⟨(R u83 Z980 83),Z5410,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1863,Z6086,Z1863,Z1863⟩,⟨Z2959,(R (R (R Z7633 u28 28) u88 88) u98 98),Z2959,Z2959⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4683,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1299 93),Z5574,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6570,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3198⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5152,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1486 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R Z6905 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩,⟨⟨Z722,Z5276,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5853 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2713 113),(R (R Z7332 u28 28) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩,⟨⟨(R u83 Z1023 83),Z5458,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1943,(R Z6190 u28 28),Z1943,Z1943⟩,⟨Z2990,(R (R Z7677 u64 64) u88 88),Z2990,Z2990⟩,(R Z4284 u103 103)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4732,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1350,Z5595,Z1350,Z1350⟩,⟨(R u109 Z2323 109),Z6658,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3260⟩,⟨⟨Z455,Z5182,Z455,Z455⟩,⟨(R u29 Z1504 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),Z7054,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3550⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5308 u56 56) u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1799,Z5958,Z1799,Z1799⟩,⟨Z2770,Z7373,Z2770,Z2770⟩,Z3830⟩,⟨⟨(R u93 Z1088 93),(R Z5487 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1998,Z6278,Z1998,Z1998⟩,⟨Z3028,(R (R Z7726 u28 28) u64 64),Z3028,Z3028⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4565,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),Z5523,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6470 u88 88),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u44 Z3055 44),Z7835,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u72 Z276 72),Z5100,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u83 Z1400 83),Z5638,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u45 Z2395 45),(R Z6795 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩,⟨⟨Z551,Z5224,Z551,Z551⟩,⟨(R u29 Z1557 29),(R Z5767 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2603 113),(R Z7204 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩,⟨⟨(R Z930 u81 81),Z5379,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1830,Z6038,Z1830,Z1830⟩,⟨(R (R Z2838 u103 103) u120 120),Z7533,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5550,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2231,(R (R Z6530 u28 28) u64 64),Z2231,Z2231⟩,(R Z3104 u108 108)⟩,⟨⟨(R Z321 u8 8),(R Z5130 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1463 u76 76),(R (R Z5659 u56 56) u120 120),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u80 Z2477 80),(R Z6842 u98 98),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3385⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5252,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,(R (R Z5807 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2668,Z7259,Z2668,Z2668⟩,Z3691⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z5423 u103 103),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6116,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u106 Z2975 106),(R (R Z7639 u28 28) u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4695 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1328 u28 28),Z5578,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2305 45),Z6586,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3207⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z5161 u56 56) u120 120),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1490 93),Z5701,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),(R Z6948 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5288 u56 56) u103 103) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5858 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2726 113),(R Z7345 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3773⟩,⟨⟨Z1030,(R Z5465 u103 103),Z1030,Z1030⟩,⟨(R Z1971 u98 98),Z6202,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2999,(R (R Z7691 u28 28) u98 98),Z2999,Z2999⟩,Z4333⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5067,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1356,(R (R Z5604 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6674,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3293⟩,⟨⟨(R u106 Z492 106),(R (R Z5187 u56 56) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1508 29),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),Z7086,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3566⟩,⟨⟨Z883,Z5317,Z883,Z883⟩,⟨(R Z1813 u103 103),(R Z5982 u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2780,(R (R Z7501 u28 28) u88 88),Z2780,Z2780⟩,Z3852⟩,⟨⟨Z1107,(R (R Z5499 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2031,(R Z6358 u28 28),Z2031,Z2031⟩,⟨Z3032,(R Z7733 u98 98),Z3032,Z3032⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4576 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,Z5529,Z1164,Z1164⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z6490 u64 64) u88 88),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,Z3080⟩,⟨⟨(R u72 Z284 72),Z5109,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1440,(R (R Z5643 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2409 109),(R (R Z6819 u88 88) u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3337⟩,⟨⟨Z557,(R (R Z5231 u56 56) u120 120),Z557,Z557⟩,⟨(R u29 Z1567 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2613 113),Z7209,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩,⟨⟨(R Z934 u81 81),Z5389,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1834,(R Z6056 u88 88),Z1834,Z1834⟩,⟨(R u49 Z2907 49),(R Z7538 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4147⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),Z5557,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),(R Z6540 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u72 Z328 72),Z5135,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1469 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2491 49),(R Z6855 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5257,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5816,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2675 u120 120),Z7285,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3733⟩,⟨⟨Z1001,Z5433,Z1001,Z1001⟩,⟨(R u109 Z1905 109),Z6134,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u106 Z2982 106),(R (R Z7644 u88 88) u98 98),(R u106 Z2982 106),(R u106 Z2982 106)⟩,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4715 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1336,(R (R Z5583 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u109 Z2315 109),(R Z6600 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1495 93),Z5705,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2516 113),Z6956,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3512⟩,⟨⟨Z776,Z5298,Z776,Z776⟩,⟨Z1735,(R (R Z5864 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2751,(R Z7353 u98 98),Z2751,Z2751⟩,Z3799⟩,⟨⟨Z1042,Z5475,Z1042,Z1042⟩,⟨(R Z1975 u98 98),Z6238,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3012,(R Z7699 u28 28),Z3012,Z3012⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5080 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,(R (R Z5613 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6700 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3300⟩,⟨⟨(R u106 Z504 106),Z5191,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1528 93),Z5742,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2552 113),Z7093,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3578⟩,⟨⟨Z906,Z5322,Z906,Z906⟩,⟨Z1818,(R Z5992 u98 98),Z1818,Z1818⟩,⟨(R Z2784 u120 120),(R (R Z7512 u28 28) u98 98),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3866⟩,⟨⟨Z1117,(R (R Z5503 u56 56) u120 120),Z1117,Z1117⟩,⟨(R (R Z2053 u8 8) u56 56),Z6368,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3037,(R Z7743 u98 98),Z3037,Z3037⟩,Z4511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1192 83),Z5533,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6500 u28 28),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3089⟩,⟨⟨(R u72 Z288 72),Z5114,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1446,(R (R Z5647 u56 56) u120 120),Z1446,Z1446⟩,⟨(R u109 Z2424 109),(R Z6830 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3353⟩,⟨⟨(R Z561 u76 76),Z5237,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1581 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z7240 u28 28),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3647⟩,⟨⟨(R u83 Z970 83),(R Z5395 u103 103),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R u44 Z1838 44),Z6070,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2934 113),Z7544,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4647 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R Z5563 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6558 u98 98),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u72 Z334 72),Z5145,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1477 29),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2498 49),(R Z6873 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3456⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5265,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u80 Z1648 80),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2679 u120 120),Z7312,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3756⟩,⟨⟨(R (R Z1010 u19 19) u28 28),Z5448,(R (R Z1010 u19 19) u28 28),(R (R Z1010 u19 19) u28 28)⟩,⟨Z1924,Z6154,Z1924,Z1924⟩,⟨(R u106 Z2986 106),(R (R Z7659 u64 64) u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4256⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4723,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1345,Z5587,Z1345,Z1345⟩,⟨(R u109 Z2319 109),Z6622,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3245⟩,⟨⟨(R u65 Z434 65),Z5178,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,(R (R Z5713 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R Z7008 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3536⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5303 u56 56) u120 120),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1770,(R (R Z5870 u56 56) u120 120),Z1770,Z1770⟩,⟨(R Z2756 u56 56),Z7362,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3813⟩,⟨⟨(R u93 Z1076 93),Z5480,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1984,Z6258,Z1984,Z1984⟩,⟨Z3022,(R Z7718 u28 28),Z3022,Z3022⟩,Z4369⟩⟩,⟨⟨⟨Z244,Z5086,Z244,Z244⟩,⟨(R Z1383 u28 28),(R (R Z5621 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2365 109),(R Z6753 u28 28),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3309⟩,⟨⟨(R u12 Z513 12),Z5203,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1533 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2575,(R (R Z7127 u28 28) u64 64),Z2575,Z2575⟩,Z3614⟩,⟨⟨Z921,Z5335,Z921,Z921⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨Z2804,(R Z7517 u28 28),Z2804,Z2804⟩,Z3875⟩,⟨⟨Z1128,Z5508,Z1128,Z1128⟩,⟨(R u72 Z2069 72),Z6382,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3043,Z7771,Z3043,Z3043⟩,Z4543⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28385 ok28385)
