import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s19315 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12080513076) (lf 90119) (lf 90119)) (node (lf 97318390243469) (lf 8560081960708442816524) (lf 97318390243469) (lf 97318390243469)) (lf 1761367) (lf 3195149)) (node (node (lf 7453250302387237781643) (lf 138546787385420) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 8560118009296671146032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 843811) (lf 3539291)) (node (node (lf 100615582834823) (lf 1044920335768289302) (lf 100615582834823) (lf 100615582834823)) (lf 1548467) (lf 9224444023324234301610) (lf 13087719478)) (node (node (lf 125906229436549) (lf 140754334285892) (lf 125906229436549) (lf 125906229436549)) (lf 581699) (lf 1144050111280234678) (lf 139648178307096))) (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 8560081966206000955414) (lf 61026049777679) (lf 61026049777679)) (lf 53332287348809) (lf 3260709)) (node (node (lf 148437156880394) (lf 882790748243132424) (lf 148437156880394) (lf 148437156880394)) (node (lf 93694038668630720082395158) (lf 1153056756349190192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8929278100447367282850) (lf 3441009)) (node (node (lf 48929945346057) (lf 792724804284579878) (lf 48929945346057) (lf 48929945346057)) (lf 4362575917) (lf 13503521126143666995246) (lf 1597552)) (node (node (lf 8486322024707295297670) (lf 1108013062084804712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15503777927) (lf 1040507) (lf 10469605404))) (node (node (node (lf 13221798021) (lf 139652339056726) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 8707691955289546227748) (lf 35737416622125) (lf 35737416622125)) (lf 1810643) (lf 3424565)) (node (node (lf 96766553849992) (lf 738675560435449868) (lf 96766553849992) (lf 96766553849992)) (node (lf 31339772813337) (lf 9076861041537218084932) (lf 31339772813337) (lf 31339772813337)) (lf 1892455) (lf 3441021)) (node (node (lf 972878684850667656) (lf 891809493645049904) (lf 972878684850667656) (lf 972878684850667656)) (lf 12684992669) (lf 1657386792662138928) (lf 107213927350316)) (node (node (lf 7046733833) (lf 9002749773083725561864) (lf 7046733833) (lf 7046733833)) (lf 59928551661581) (lf 9335178535360133824700) (lf 85768350040092))) (node (node (node (lf 11208351879) (lf 819750796135940142) (lf 11208351879) (lf 11208351879)) (node (lf 7717953587) (lf 9076590809066900946982) (lf 7717953587) (lf 7717953587)) (lf 6510321693) (lf 3195205)) (node (node (lf 86321931657349) (lf 1130534357884059662) (lf 86321931657349) (lf 86321931657349)) (lf 101717107974297) (lf 15503777959) (lf 13087506460)) (node (node (lf 6510092317) (lf 1130522266074546232) (lf 6510092317) (lf 6510092317)) (lf 4362543153) (lf 16980549861) (lf 138551552344176)) (node (node (lf 1417261) (lf 8560117987306438590472) (lf 1417261) (lf 1417261)) (lf 1990867) (lf 17249059008) (lf 98967723868206)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214403126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 1153049057351761932) (lf 130303739076749) (lf 130303739076749)) (lf 65426780905495) (lf 3162383)) (node (node (lf 9887797112474035109892) (lf 698136016694919176) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101716973625493) (lf 7305793455477668479024) (lf 101716973625493) (lf 101716973625493)) (lf 1990885) (lf 3440993)) (node (node (lf 819738705199775878) (lf 1130494776941264932) (lf 819738705199775878) (lf 819738705199775878)) (lf 1564851) (lf 62129722466349) (lf 1335368)) (node (node (lf 1026919682161262724) (lf 1130531063107223622) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1630403) (lf 7986913369) (lf 810731503327019032))) (node (node (node (lf 2483134469) (lf 786504) (lf 2483134469) (lf 2483134469)) (node (lf 105015240155303) (lf 9076861016248450646038) (lf 105015240155303) (lf 105015240155303)) (lf 5973401625) (lf 3326247)) (node (node (lf 1171591) (lf 1044920334828765192) (lf 1171591) (lf 1171591)) (node (lf 105015777091751) (lf 8560262128882793775160) (lf 105015777091751) (lf 105015777091751)) (lf 7852564517) (lf 3539313)) (node (node (lf 48932092846089) (lf 1130511269750145062) (lf 48932092846089) (lf 48932092846089)) (lf 4094074909) (lf 17114718439) (lf 17046986878)) (node (node (lf 7046750245) (lf 1108015261108060268) (lf 7046750245) (lf 7046750245)) (lf 40136939708425) (lf 2056427) (lf 138548935098396))) (node (node (node (lf 1543577607) (lf 16912449648) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446959) (lf 8560262117887677497380) (lf 62126769446959) (lf 62126769446959)) (lf 1827027) (lf 3424567)) (node (node (lf 1220629) (lf 1130512367516958732) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 9076861042636729712710) (lf 3825655833) (lf 3825655833)) (lf 7449927751) (lf 3359103)) (node (node (lf 1269907) (lf 1044931880975925296) (lf 1269907) (lf 1269907)) (lf 4362592303) (lf 16577880275) (lf 819750800632234030)) (node (node (lf 7046897673) (lf 8560036922513145774088) (lf 7046897673) (lf 7046897673)) (lf 12249124504285601153036) (lf 14093884496544902398014) (lf 1134992876326748188))) (node (node (node (lf 13356032135) (lf 95665028595758) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 9076626837863919976486) (lf 16308936883) (lf 16308936883)) (lf 2072797) (lf 3162439)) (node (node (lf 10268876933) (lf 882790749048438804) (lf 10268876933) (lf 10268876933)) (lf 864792845495992472) (lf 860233) (lf 107212853313564)) (node (node (lf 158336117375000) (lf 1130537659237564472) (lf 158336117375000) (lf 158336117375000)) (lf 141300197744817) (lf 2023543) (lf 702645112269930520)) (node (node (lf 59926672416781) (lf 7969876220142187741192) (lf 59926672416781) (lf 59926672416781)) (lf 16443449555) (lf 3219847) (lf 11677564974)))) (node (node (node (node (lf 1138823) (lf 12214730806) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 1153049057485979662) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 119311441649815) (lf 3277077)) (node (node (lf 10537246853) (lf 1130485978969063432) (lf 10537246853) (lf 10537246853)) (node (lf 9002857885867424759972) (lf 8560181059691454447664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1990887) (lf 3539297)) (node (node (lf 963870385950048390) (lf 882795697320525860) (lf 963870385950048390) (lf 963870385950048390)) (lf 1466539) (lf 138554371817700) (lf 14362001475)) (node (node (lf 3691307015) (lf 1130531064315183192) (lf 3691307015) (lf 3691307015)) (lf 97926681079912863791333380) (lf 7852597337) (lf 963853888912949272))) (node (node (node (lf 10000343173) (lf 14362001484) (lf 10000343173) (lf 10000343173)) (node (lf 7010555477762724118670) (lf 9002758795676143108132) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14564384921) (lf 3391789)) (node (node (lf 9597722761) (lf 1071941932593037320) (lf 9597722761) (lf 9597722761)) (node (lf 135801968418983) (lf 1153049060304551992) (lf 135801968418983) (lf 135801968418983)) (lf 15638241477) (lf 3424633)) (node (node (lf 119309428007063) (lf 1044926383417786406) (lf 119309428007063) (lf 119309428007063)) (lf 8389107741) (lf 1144045712696983726) (lf 878297596391964716)) (node (node (lf 3825524745) (lf 1130538762373087342) (lf 3825524745) (lf 3825524745)) (lf 57730333745221) (lf 14020088513050138345532) (lf 6715398554930970476572))) (node (node (node (lf 2617368583) (lf 810742497369554988) (lf 2617368583) (lf 2617368583)) (node (lf 7583834161) (lf 9076861023945032040484) (lf 7583834161) (lf 7583834161)) (lf 2056403) (lf 3350935)) (node (node (lf 29139004465157) (lf 1071941932861472780) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825639449) (lf 1153051262549065832) (lf 3825639449) (lf 3825639449)) (lf 16577798375) (lf 3473791)) (node (node (lf 85837127663780156267462668) (lf 1130534360165761072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 8523341871) (lf 2007157) (lf 1144021519816441908)) (node (node (lf 3154485291) (lf 6789194527430081380360) (lf 3154485291) (lf 3154485291)) (lf 1958087) (lf 141304358887647) (lf 105564659515436))) (node (node (node (lf 4899151881) (lf 864790090944610356) (lf 4899151881) (lf 4899151881)) (node (lf 1482805) (lf 7969885243834116915238) (lf 1482805) (lf 1482805)) (lf 6510338135) (lf 3342663)) (node (node (lf 6641530511650192507012) (lf 1130531059751780372) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 516157) (lf 15638249700) (lf 13087637548)) (node (node (lf 1368227) (lf 1130522266879852612) (lf 1368227) (lf 1368227)) (lf 141300197695665) (lf 69826975031351) (lf 100065759117336)) (node (node (lf 90673421184014633310388236) (lf 8560181037701221892104) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 16443449493) (lf 3449251) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 12885524544) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 8560262109091584475156) (lf 26941189316623) (lf 26941189316623)) (lf 9076770979996205891734) (lf 3391773)) (node (node (lf 774704907278172292) (lf 792718755695558664) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 1153049059767681072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1925315) (lf 3211631)) (node (node (lf 1677910025) (lf 1130531060825522212) (lf 1677910025) (lf 1677910025)) (lf 2056363) (lf 1135037413930598572) (lf 1597536)) (node (node (lf 819750800901554310) (lf 1130533264412213352) (lf 819750800901554310) (lf 819750800901554310)) (lf 12027664485213765386246) (lf 1693418338862694456) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 17046683724) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715618958) (lf 8560081973902582349860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1007711) (lf 3359023)) (node (node (lf 11879424137) (lf 1107970729612066824) (lf 11879424137) (lf 11879424137)) (node (lf 9076653869361651925142) (lf 8560181070686570725444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906676901) (lf 3219847)) (node (node (lf 119309428007049) (lf 140748629434406) (lf 119309428007049) (lf 119309428007049)) (lf 16980123837) (lf 62129722695729) (lf 94568939323436)) (node (node (lf 3288637449) (lf 6493992579054663139336) (lf 3288637449) (lf 3288637449)) (lf 1663051) (lf 141304224653533) (lf 819740899189112860))) (node (node (node (lf 10134560903) (lf 94565516804140) (lf 10134560903) (lf 10134560903)) (node (lf 12953460909) (lf 1153056755543883812) (lf 12953460909) (lf 12953460909)) (lf 9224371956932425629850) (lf 3473729)) (node (node (lf 99516071190675) (lf 1130512367651176462) (lf 99516071190675) (lf 99516071190675)) (node (lf 532537) (lf 1153056760107286632) (lf 532537) (lf 532537)) (lf 16040911047) (lf 10201096216)) (node (node (lf 990895282651873420) (lf 1130511270958104632) (lf 990895282651873420) (lf 990895282651873420)) (lf 12819292335) (lf 13724936101522781798452) (lf 138546787221571)) (node (node (lf 11611234443) (lf 9002803816279254106120) (lf 11611234443) (lf 11611234443)) (lf 16040681671) (lf 9408965512754617893054) (lf 11543511084))) (node (node (node (lf 83572078723204) (lf 1135007169977778230) (lf 83572078723204) (lf 83572078723204)) (node (lf 64325255864357) (lf 1153049059096592422) (lf 64325255864357) (lf 64325255864357)) (lf 17114587351) (lf 3359063)) (node (node (lf 84023517546404981246148614) (lf 747682760361295894) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 516139) (lf 16040960235) (lf 12080930868)) (node (node (lf 3557138469) (lf 1071964473856475204) (lf 3557138469) (lf 3557138469)) (lf 1153027620231119024) (lf 140204310323383) (lf 117657945423896)) (node (node (lf 97318390292645) (lf 1153049057083326472) (lf 97318390292645) (lf 97318390292645)) (lf 1098999269854691476) (lf 3178761) (lf 12080185396))))) (node (node (node (node (node (lf 155659) (lf 138550545711156) (lf 155659) (lf 155659)) (node (lf 130304007577765) (lf 9002803818478277361676) (lf 130304007577765) (lf 130304007577765)) (lf 65426915254343) (lf 3244301)) (node (node (lf 1155085) (lf 1144031961552781398) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 8781478938181588418608) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 106994141370981130044981282) (lf 3318163)) (node (node (lf 118207768879239) (lf 1130531059885998102) (lf 118207768879239) (lf 118207768879239)) (lf 1548459) (lf 1941613) (lf 12886237248)) (node (node (lf 810742502000967812) (lf 972886381565771846) (lf 810742502000967812) (lf 810742502000967812)) (lf 614467) (lf 1112522164304265398) (lf 774702706307989528))) (node (node (node (lf 872488965) (lf 139650862661696) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122169894) (lf 8560117995003019984918) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6510288983) (lf 3309861)) (node (node (lf 148437156880390) (lf 891797947497889800) (lf 148437156880390) (lf 148437156880390)) (node (lf 93696104730989123407855654) (lf 7305793459875714990136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7047258181) (lf 3457393)) (node (node (lf 1677893641) (lf 1130500274633703462) (lf 1677893641) (lf 1677893641)) (lf 4362575901) (lf 17114718443) (lf 16912769148)) (node (node (lf 3288653861) (lf 1130538761970434152) (lf 3288653861) (lf 3288653861)) (lf 1035945575395639430) (lf 2072827) (lf 117658213859356))) (node (node (node (lf 7231862348606289805445) (lf 917600) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62125695688749) (lf 1153022670682914852) (lf 62125695688749) (lf 62125695688749)) (lf 1810635) (lf 3506485)) (node (node (lf 1204243) (lf 747682759690207244) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 1153051260133146692) (lf 3825655861) (lf 3825655861)) (lf 7047274567) (lf 3473789)) (node (node (lf 972878684850651272) (lf 1130512369932877872) (lf 972878684850651272) (lf 972878684850651272)) (lf 16980091053) (lf 1657386792527921200) (lf 1135001675037114412)) (node (node (lf 3825606665) (lf 1153011673687425032) (lf 3825606665) (lf 3825606665)) (lf 12249124504285601153092) (lf 2089087) (lf 1134992876326453276))) (node (node (node (lf 13355835527) (lf 819750797209681966) (lf 13355835527) (lf 13355835527)) (node (lf 7717969971) (lf 1153018272770555942) (lf 7717969971) (lf 7717969971)) (lf 8389369933) (lf 3227973)) (node (node (lf 99516339658901) (lf 1130538755930636302) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719513) (lf 7584161865) (lf 878296495806578716)) (node (node (lf 6510092313) (lf 1044936279022436408) (lf 6510092313) (lf 6510092313)) (lf 11806208975238779568176) (lf 16980549813) (lf 139651063988336)) (node (node (lf 24741897609229) (lf 8707691939896383438856) (lf 24741897609229) (lf 24741897609229)) (lf 1728659) (lf 17249042624) (lf 100067235512366)))) (node (node (node (node (lf 1106053) (lf 12214435894) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 9076861010750892507148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 103367511432038939215151174) (lf 3211535)) (node (node (lf 9887797121270128132100) (lf 1130481580922486792) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025317) (lf 7969876242132420296752) (lf 134702591025317) (lf 134702591025317)) (lf 1876163) (lf 3473761)) (node (node (lf 963853893275631750) (lf 792723704772952100) (lf 963853893275631750) (lf 963853893275631750)) (lf 1564843) (lf 68726792233005) (lf 1597512)) (node (node (lf 8412526040113556504708) (lf 1062958374113345606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1663171) (lf 7986815065) (lf 819738701508034584))) (node (node (node (lf 4630618117) (lf 917576) (lf 4630618117) (lf 4630618117)) (node (lf 97318524477583) (lf 6494001601647080685604) (lf 97318524477583) (lf 97318524477583)) (lf 6510288969) (lf 3424553)) (node (node (lf 1433743) (lf 1130531058946473992) (lf 1433743) (lf 1433743)) (node (lf 105015777091735) (lf 8707908139066776682552) (lf 105015777091735) (lf 105015777091735)) (lf 6778560549) (lf 3277173)) (node (node (lf 101715094462613) (lf 891803996086911014) (lf 101715094462613) (lf 101715094462613)) (lf 8389107765) (lf 140203773452463) (lf 17046683715)) (node (node (lf 3825606695) (lf 1130538762238869612) (lf 3825606695) (lf 3825606695)) (lf 57730333745223) (lf 2072701) (lf 139648446742556))) (node (node (node (lf 2617319431) (lf 17046683760) (lf 2617319431) (lf 2617319431)) (node (lf 4362477613) (lf 1153040262869221412) (lf 4362477613) (lf 4362477613)) (lf 2056415) (lf 3359035)) (node (node (lf 29138736029715) (lf 1044920335097200652) (lf 29138736029715) (lf 29138736029715)) (node (lf 466999) (lf 1153051260267364422) (lf 466999) (lf 466999)) (lf 7986798663) (lf 3383707)) (node (node (lf 1269899) (lf 1130531061630828592) (lf 1269899) (lf 1269899)) (lf 8523358271) (lf 16577880243) (lf 878301994975412276)) (node (node (lf 10920940896786848202788) (lf 8707610875103090622472) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 100344827939107644646129676) (lf 14093884496544365527102) (lf 95669054717996))) (node (node (node (lf 7305658333200028598407) (lf 1135002771931267118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 1153022670817132582) (lf 12282388627) (lf 12282388627)) (lf 1810589) (lf 3211591)) (node (node (lf 12147957909) (lf 891797948303196180) (lf 12147957909) (lf 12147957909)) (lf 101717040857240) (lf 15638249700) (lf 107212853608476)) (node (node (lf 303139) (lf 891820488761327684) (lf 303139) (lf 303139)) (lf 106115557171377) (lf 8523800663) (lf 94568200896536)) (node (node (lf 59926403915789) (lf 8560172030501967134728) (lf 59926403915789) (lf 59926403915789)) (lf 16443482329) (lf 3260675) (lf 117659421818926)))) (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 9076861011850404134926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9076798002144061571270) (lf 3162391)) (node (node (lf 11610988677) (lf 738675560167014408) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424759956) (lf 8560262124484747264048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1892547) (lf 3195235)) (node (node (lf 1253401) (lf 891802896575283236) (lf 1253401) (lf 1253401)) (lf 1466523) (lf 1135037413930598572) (lf 14362894422)) (node (node (lf 6912663591) (lf 1130534362850115672) (lf 6912663591) (lf 6912663591)) (lf 11953940559313576148996) (lf 7047159865) (lf 83570400493592))) (node (node (node (lf 11074084997) (lf 786508) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715651750) (lf 1153012775078117412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564376728) (lf 3440941)) (node (node (lf 11879440521) (lf 1130534357481406472) (lf 11879440521) (lf 11879440521)) (node (lf 135801968320663) (lf 9076861034940148318264) (lf 135801968320663) (lf 135801968320663)) (lf 15638241445) (lf 3449251)) (node (node (lf 101715094446217) (lf 1130531060959739942) (lf 101715094446217) (lf 101715094446217)) (lf 12953559221) (lf 62129856946281) (lf 810742501865848876)) (node (node (lf 7046897703) (lf 140754334679156) (lf 7046897703) (lf 7046897703)) (lf 48933166948361) (lf 114852565098911132447113276) (lf 783712102170083356))) (node (node (node (lf 4764852231) (lf 864785692898099244) (lf 4764852231) (lf 4764852231)) (node (lf 106114751783085) (lf 1153051257985663012) (lf 106114751783085) (lf 106114751783085)) (lf 1728667) (lf 3375425)) (node (node (lf 10182836929063844724740) (lf 738675560569667598) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 466997) (lf 1153052362060709992) (lf 466997) (lf 466997)) (lf 15638257863) (lf 3506559)) (node (node (lf 846763051944411276) (lf 1107982275759226928) (lf 846763051944411276) (lf 846763051944411276)) (lf 12953575607) (lf 7852679221) (lf 107214598438966)) (node (node (lf 3020251147) (lf 7231916385199915925512) (lf 3020251147) (lf 3020251147)) (lf 1630351) (lf 9445881521099734106302) (lf 11543314476))) (node (node (node (lf 9740205143286557491204) (lf 1135006070466150452) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339638579237) (lf 8560181054193896308774) (lf 31339638579237) (lf 31339638579237)) (lf 8523620447) (lf 3391821)) (node (node (lf 1237015) (lf 1062934734143586324) (lf 1237015) (lf 1237015)) (lf 499763) (lf 1908966) (lf 11678277678)) (node (node (lf 1400995) (lf 1044942876092203076) (lf 1400995) (lf 1400995)) (lf 869299194305118384) (lf 140204310421719) (lf 105563317338136)) (node (node (lf 90673421238059478307651596) (lf 1153030365385375752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 16443285653) (lf 3482023) (lf 139649654702126)))) (node (node (node (node (lf 1597579) (lf 117660629778496) (lf 1597579) (lf 1597579)) (node (lf 61026184060967) (lf 1153049057888632852) (lf 61026184060967) (lf 61026184060967)) (lf 9076798002144061472918) (lf 3473693)) (node (node (lf 1171471) (lf 1130500272620437512) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 9076861030542101807152) (lf 1499191) (lf 1499191)) (lf 1925283) (lf 3285391)) (node (node (lf 3825410071) (lf 1062939682415673380) (lf 3825410071) (lf 3825410071)) (lf 2056347) (lf 138554371768492) (lf 917539)) (node (node (lf 1035927981531652258) (lf 1071984265065775208) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12027736542807803314182) (lf 1693418338057388088) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 14362083414) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 9002803831672416895012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 778267) (lf 3457327)) (node (node (lf 1155209) (lf 1130538755527983112) (lf 1155209) (lf 1155209)) (node (lf 9076653868811560468630) (lf 1153030369411907652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16443547845) (lf 3375485)) (node (node (lf 828746454143238280) (lf 828759098861748272) (lf 828746454143238280) (lf 828746454143238280)) (lf 12685058221) (lf 1657386792662171752) (lf 94568939356204)) (node (node (lf 7046832165) (lf 6789140484234552836104) (lf 7046832165) (lf 7046832165)) (lf 5167996939) (lf 9445872513900345131196) (lf 9297978754052024352796))) (node (node (node (lf 11208302727) (lf 94565516967980) (lf 11208302727) (lf 11208302727)) (node (lf 105564995961004) (lf 6789194543922755797030) (lf 105564995961004) (lf 105564995961004)) (lf 1810525) (lf 3522881)) (node (node (lf 10268876947) (lf 1044920335231418382) (lf 10268876947) (lf 10268876947)) (node (lf 4362543129) (lf 9076870070726705397868) (lf 4362543129) (lf 4362543129)) (lf 16040911015) (lf 13087473688)) (node (node (lf 8117414155484147122316) (lf 891813891691561016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 17114325175) (lf 16980549875) (lf 138551552344140)) (node (node (lf 15772000427) (lf 1153018270757289992) (lf 15772000427) (lf 15772000427)) (lf 16040648847) (lf 141304359002305) (lf 11543642156))) (node (node (node (lf 1006739467) (lf 1144014369366736950) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 9076861025044543668262) (lf 64324987297813) (lf 64324987297813)) (lf 2089183) (lf 3391835)) (node (node (lf 10256777044238889312262) (lf 792718756635082774) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 417835) (lf 15906726059) (lf 12080144436)) (node (node (lf 88255274414894044026257412) (lf 1130534361507938372) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1153027620096901296) (lf 140204310192311) (lf 10201333784)) (node (node (lf 130303739125925) (lf 9076861008551869251592) (lf 130303739125925) (lf 130303739125925)) (lf 1098997070428668052) (lf 3211529) (lf 12080218164))))) (node (node (node (node (node (lf 286731) (lf 139650057355316) (lf 286731) (lf 286731)) (node (lf 103915460010125) (lf 8560262104693537964044) (lf 103915460010125) (lf 103915460010125)) (lf 48934106488855) (lf 3260685)) (node (node (lf 42334217805837) (lf 138546787516512) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 9076626843361478115376) (lf 101716973740197) (lf 101716973740197)) (lf 1892581) (lf 3375457)) (node (node (lf 118209782161559) (lf 1062934734277804054) (lf 118209782161559) (lf 118209782161559)) (lf 1548443) (lf 68727060930637) (lf 12885450816)) (node (node (lf 1026919682631049378) (lf 1130522267014070342) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 680003) (lf 1144050110474928310) (lf 783709904489005080))) (node (node (node (lf 2483101701) (lf 622664) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 8560262110191096102934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 53332287348761) (lf 3211559)) (node (node (lf 1171595) (lf 972862740790706184) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 8560172056890246201400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315693637) (lf 3482023)) (node (node (lf 48929945329673) (lf 828753601303609382) (lf 48929945329673) (lf 48929945329673)) (lf 8389140541) (lf 140203773485231) (lf 16912449603)) (node (node (lf 3825524773) (lf 140754334580840) (lf 3825524773) (lf 3825524773)) (lf 48933166964805) (lf 2089211) (lf 10469769244))) (node (node (node (lf 1105927) (lf 16912449632) (lf 1105927) (lf 1105927)) (node (lf 4362477615) (lf 7969876235535350530084) (lf 4362477615) (lf 4362477615)) (lf 2056413) (lf 3359031)) (node (node (lf 1543675923) (lf 792718755963994124) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 8560262136579375169606) (lf 4362543159) (lf 4362543159)) (lf 7047274535) (lf 3506557)) (node (node (lf 237595) (lf 972874286937866288) (lf 237595) (lf 237595)) (lf 16980091037) (lf 7986913395) (lf 1135014320024813612)) (node (node (lf 7046897713) (lf 6494001586253917896712) (lf 7046897713) (lf 7046897713)) (lf 12249052438445024641036) (lf 14093884496544902529118) (lf 85769423945756))) (node (node (node (lf 11208417415) (lf 864786792409727022) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 8560118003799113007142) (lf 12282405043) (lf 12282405043)) (lf 6241755165) (lf 3260741)) (node (node (lf 10537345173) (lf 792718756500865044) (lf 10537345173) (lf 10537345173)) (lf 106115288703129) (lf 925801) (lf 878297595318222876)) (node (node (lf 158333969596440) (lf 1130531062167699512) (lf 158333969596440) (lf 158333969596440)) (lf 106115691389105) (lf 16443547829) (lf 85772107743256)) (node (node (lf 26941055082509) (lf 1153022668803866632) (lf 26941055082509) (lf 26941055082509)) (lf 14430134419) (lf 3162371) (lf 105564793733166)))) (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 9076536752677232869390) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 103367511432038939215151126) (lf 3244303)) (node (node (lf 10537246859) (lf 698139315229851656) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025301) (lf 8560172052492199690288) (lf 134702591025301) (lf 134702591025301)) (lf 1876131) (lf 3490145)) (node (node (lf 963870386017198226) (lf 1130500274499485732) (lf 963870386017198226) (lf 963870386017198226)) (lf 1564827) (lf 139104127639725) (lf 622659)) (node (node (lf 1368103) (lf 140754334302278) (lf 1368103) (lf 1368103)) (lf 1728707) (lf 7986815033) (lf 819738702581776408))) (node (node (node (lf 4630683653) (lf 16912449608) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 6789149506826970382372) (lf 131403519221927) (lf 131403519221927)) (lf 6510288921) (lf 3457321)) (node (node (lf 11745222795) (lf 1062934733338279944) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 8781695115361749106744) (lf 101717107859607) (lf 101717107859607)) (lf 15906709733) (lf 3252619)) (node (node (lf 101715094462601) (lf 1130512369261789222) (lf 101715094462601) (lf 101715094462601)) (lf 4094009373) (lf 16040911023) (lf 17047249022)) (node (node (lf 3288653833) (lf 140754334613612) (lf 3288653833) (lf 3288653833)) (lf 48933166964745) (lf 14020088513050675347516) (lf 774704902915325980))) (node (node (node (lf 4764803079) (lf 139654889193596) (lf 4764803079) (lf 4764803079)) (node (lf 7583703085) (lf 8707908128071660404772) (lf 7583703085) (lf 7583703085)) (lf 1826971) (lf 3391803)) (node (node (lf 29139004465171) (lf 1130531059214909452) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655833) (lf 9076861052532334362712) (lf 3825655833) (lf 3825655833)) (lf 6912794663) (lf 3408255)) (node (node (lf 1286173) (lf 1062946276330831899) (lf 1286173) (lf 1286173)) (lf 4228309039) (lf 16309182643) (lf 98966986162228)) (node (node (lf 10920940896786848202760) (lf 9002758780282980319240) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 12249124504285601103884) (lf 141304358953199) (lf 98967589650476))) (node (node (node (lf 1122313) (lf 1144009971320225838) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 7969876236634862157862) (lf 16308953267) (lf 16308953267)) (lf 16980353181) (lf 3227975)) (node (node (lf 10537312389) (lf 1130512368053829652) (lf 10537312389) (lf 10537312389)) (lf 105565532897432) (lf 15638249700) (lf 11544059948)) (node (node (lf 319523) (lf 1130512371275055172) (lf 319523) (lf 319523)) (lf 141300197728441) (lf 8523800631) (lf 95667712540696)) (node (node (lf 90671650296583557193433100) (lf 1153029265873731592) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 16443449541) (lf 3326211) (lf 11677728814)))) (node (node (node (node (lf 1335431) (lf 139650191573046) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 8560081965106489327636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8191327264458147414166) (lf 3277079)) (node (node (lf 11611119757) (lf 747682759421771784) (lf 11611119757) (lf 11611119757)) (node (lf 9002839869819446395028) (lf 8707908134668730171440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1892515) (lf 3228003)) (node (node (lf 1677910037) (lf 972867689868099620) (lf 1677910037) (lf 1677910037)) (lf 2056371) (lf 130307833233580) (lf 1335392)) (node (node (lf 88859811120685952352403462) (lf 1130538760896692312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125357547602052) (lf 1693418338862825560) (lf 94568469331996))) (node (node (node (lf 13221568645) (lf 917580) (lf 13221568645) (lf 13221568645)) (node (lf 8781442908838841073806) (lf 6789194542823244169252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 761931) (lf 3457325)) (node (node (lf 1171593) (lf 1098963530357309448) (lf 1171593) (lf 1171593)) (node (lf 7010591510958326464662) (lf 1153051259327840312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16443613413) (lf 3506553)) (node (node (lf 119307280490633) (lf 1062940781927301158) (lf 119307280490633) (lf 119307280490633)) (lf 12953559213) (lf 62129856946225) (lf 878300894926897196)) (node (node (lf 7046750217) (lf 140754334695542) (lf 7046750217) (lf 7046750217)) (lf 57729259970569) (lf 141304224719085) (lf 783712103512260636))) (node (node (node (lf 4765048839) (lf 94563100852268) (lf 4765048839) (lf 4765048839)) (node (lf 11879702701) (lf 1153052357497307172) (lf 11879702701) (lf 11879702701)) (lf 2056395) (lf 3408193)) (node (node (lf 10182836931263069331460) (lf 1130500273023090702) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825639449) (lf 9076897090125446414440) (lf 3825639449) (lf 3825639449)) (lf 15638257831) (lf 3539327)) (node (node (lf 990878240020267148) (lf 140754334122032) (lf 990878240020267148) (lf 990878240020267148)) (lf 12953575599) (lf 8389566517) (lf 6443073603)) (node (node (lf 7181017131) (lf 7305703361494888349704) (lf 7181017131) (lf 7181017131)) (lf 1958111) (lf 9445881521099733975230) (lf 11543347244))) (node (node (node (lf 10268778631) (lf 963870382258569270) (lf 10268778631) (lf 10268778631)) (node (lf 64325255864371) (lf 8560262118987189125158) (lf 64325255864371) (lf 64325255864371)) (lf 8523604055) (lf 3457357)) (node (node (lf 47832447000599) (lf 1071941933398343700) (lf 47832447000599) (lf 47832447000599)) (lf 499755) (lf 1908964) (lf 11677491246)) (node (node (lf 1466531) (lf 1130531062973005892) (lf 1466531) (lf 1466531)) (lf 1153027620231151800) (lf 140204310421687) (lf 10201137176)) (node (node (lf 90673421238057828838834188) (lf 8560262102494514708488) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1098999269854691524) (lf 3514795) (lf 100067638165556)))) (node (node (node (node (lf 1597587) (lf 12885688384) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 9076861015148939018260) (lf 61026184060943) (lf 61026184060943)) (lf 9076798001593970114710) (lf 3490077)) (node (node (lf 1215997189164187654) (lf 828747552714588168) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424767508519) (lf 1153051258790969392) (lf 65424767508519) (lf 65424767508519)) (lf 1990851) (lf 3375473)) (node (node (lf 5972893719) (lf 1071946881670430756) (lf 5972893719) (lf 5972893719)) (lf 9224227824150015983770) (lf 1957999) (lf 1335408)) (node (node (lf 1035923583015338118) (lf 1130534363923857512) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 98531217821732469624815622) (lf 1693417238545760312) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 14362214486) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 1153018272636338212) (lf 1450033) (lf 1450033)) (lf 680011) (lf 3375413)) (node (node (lf 1450125) (lf 140747891343368) (lf 1450125) (lf 1450125)) (node (lf 1515577) (lf 8560262135479863541828) (lf 1515577) (lf 1515577)) (lf 16443547813) (lf 3391869)) (node (node (lf 972861642219094152) (lf 882802294390292528) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685058205) (lf 13577312605488510992432) (lf 107213927055404)) (node (node (lf 3825508361) (lf 8560027915313891016712) (lf 3825508361) (lf 3825508361)) (lf 1925323) (lf 9445872513900345000124) (lf 864776896805077020))) (node (node (node (lf 13355786375) (lf 1135001672419639340) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 8560081975002093977638) (lf 1466419) (lf 1466419)) (lf 6510321741) (lf 3547567)) (node (node (lf 10537312403) (lf 1130531059349127182) (lf 10537312403) (lf 10537312403)) (node (lf 466969) (lf 9076897092324469669996) (lf 466969) (lf 466969)) (lf 16577781959) (lf 10940022812)) (node (node (lf 4362313753) (lf 1130512370469748792) (lf 4362313753) (lf 4362313753)) (lf 17114325167) (lf 139104664576181) (lf 138546787385411)) (node (node (lf 11745452171) (lf 7231952413996934955016) (lf 11745452171) (lf 11745452171)) (lf 1071978770662473870) (lf 17249059068) (lf 138550008840236))) (node (node (node (lf 9597722763) (lf 105560633245760) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 1153055656166457382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510338137) (lf 3473755)) (node (node (lf 100615582834835) (lf 882790749182656534) (lf 100615582834835) (lf 100615582834835)) (lf 94905178124558540946620442) (lf 16040943787) (lf 12215148598)) (node (node (lf 99517413499013) (lf 1130537660042870852) (lf 99517413499013) (lf 99517413499013)) (lf 1597507) (lf 1144050111280365782) (lf 10201464856)) (node (node (lf 130303739125901) (lf 1153056753664835592) (lf 130303739125901) (lf 130303739125901)) (lf 1098999269451923604) (lf 3326217) (lf 117659824472116))))) (node (node (node (node (node (lf 286739) (lf 105565330604086) (lf 286739) (lf 286739)) (node (lf 130304812884133) (lf 8707908114877520871436) (lf 130304812884133) (lf 130304812884133)) (lf 65426915254295) (lf 3293453)) (node (node (lf 9887652997285959254020) (lf 698134917183275016) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916265447589) (lf 1153022671488221232) (lf 103916265447589) (lf 103916265447589)) (lf 1925349) (lf 3408225)) (node (node (lf 118209782145159) (lf 747687708499165220) (lf 118209782145159) (lf 118209782145159)) (lf 2056381) (lf 68727060930605) (lf 13087801408)) (node (node (lf 1026915284114751620) (lf 1044943975603830854) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1614019) (lf 7986913385) (lf 810731502253277208))) (node (node (node (lf 1409392645) (lf 14362001480) (lf 1409392645) (lf 1409392645)) (node (lf 97318524510375) (lf 1153049058022850582) (lf 97318524510375) (lf 97318524510375)) (lf 5973401673) (lf 3227943)) (node (node (lf 11745222791) (lf 1130522262853320712) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 8560181064089500958776) (lf 101717107957927) (lf 101717107957927)) (lf 7852564549) (lf 3506545)) (node (node (lf 48932092846101) (lf 882796796832153638) (lf 48932092846101) (lf 48932092846101)) (lf 4094074925) (lf 16040943791) (lf 16913031292)) (node (node (lf 2617548809) (lf 1071986464089030764) (lf 2617548809) (lf 2617548809)) (lf 57729259987013) (lf 2056435) (lf 10469900316))) (node (node (node (lf 1006706695) (lf 17046683744) (lf 1006706695) (lf 1006706695)) (node (lf 7583703087) (lf 7969885242734605287460) (lf 7583703087) (lf 7583703087)) (lf 1810587) (lf 3408183)) (node (node (lf 7748434236364146507923) (lf 882790748511567884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 1153049061244076102) (lf 4362543159) (lf 4362543159)) (lf 7986864231) (lf 3539325)) (node (node (lf 1286299) (lf 1130522265537675312) (lf 1286299) (lf 1286299)) (lf 4362592311) (lf 16577896691) (lf 1144021519279570988)) (node (node (lf 7046832137) (lf 6789149491433807593480) (lf 7046832137) (lf 7046832137)) (lf 12249124496039062568972) (lf 14093884496544902529086) (lf 1144000075715575836))) (node (node (node (lf 13355901063) (lf 95663954690094) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 8707691956389057855526) (lf 12148170899) (lf 12148170899)) (lf 8389369885) (lf 3342661)) (node (node (lf 99516071190661) (lf 828747553519894548) (lf 99516071190661) (lf 99516071190661)) (lf 105565532897460) (lf 7584161865) (lf 878307490923020316)) (node (node (lf 158336117080088) (lf 1071957876786708536) (lf 158336117080088) (lf 158336117080088)) (lf 141300197744825) (lf 1135041812513980596) (lf 6346382606463792283672)) (node (node (lf 59926672416805) (lf 7305793433487435923464) (lf 59926672416805) (lf 59926672416805)) (lf 16309182611) (lf 3195139) (lf 11677532206)))) (node (node (node (node (lf 1597573) (lf 12214599734) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 8560262105793049591822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 135804250415303) (lf 3260687)) (node (node (lf 11610988683) (lf 698140414741495816) (lf 11610988683) (lf 11610988683)) (node (lf 6936804533563976614036) (lf 7969885249331675054128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1925351) (lf 3514795)) (node (node (lf 963870386017198214) (lf 828752501791981604) (lf 963870386017198214) (lf 963870386017198214)) (lf 2056383) (lf 139104127590573) (lf 1597516)) (node (node (lf 3691372583) (lf 1044953871208480856) (lf 3691372583) (lf 3691372583)) (lf 1613893) (lf 7986683961) (lf 864774697781821464))) (node (node (node (lf 9463472261) (lf 17046683720) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 8560036937906308562980) (lf 131403384938639) (lf 131403384938639)) (lf 5973286937) (lf 3375405)) (node (node (lf 11745222791) (lf 1130533257969762312) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 9076843020541638803512) (lf 135802102669479) (lf 135802102669479)) (lf 16443580645) (lf 3408249)) (node (node (lf 119307280507017) (lf 1130522264866586662) (lf 119307280507017) (lf 119307280507017)) (lf 8389107757) (lf 17114718383) (lf 783720904101576748)) (node (node (lf 7046832167) (lf 1130537662861443182) (lf 7046832167) (lf 7046832167)) (lf 57729259986953) (lf 14020088513050675216444) (lf 774704904257503260))) (node (node (node (lf 1543626759) (lf 783720900679024684) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446957) (lf 1153049058962374692) (lf 62126769446957) (lf 62126769446957)) (lf 1728715) (lf 3522875)) (node (node (lf 29139004497941) (lf 1062934733606715404) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 9076861061328427384936) (lf 4362543157) (lf 4362543157)) (lf 16040927463) (lf 3441023)) (node (node (lf 1946329101) (lf 1062946279485440048) (lf 1946329101) (lf 1946329101)) (lf 8523341879) (lf 9224480056519836713138) (lf 107214464221236)) (node (node (lf 1400875) (lf 1153012773199069192) (lf 1400875) (lf 1400875)) (lf 1958091) (lf 141304358953183) (lf 100067101294636))) (node (node (node (lf 4899020807) (lf 819754094670823476) (lf 4899020807) (lf 4899020807)) (node (lf 8929043885775664726162) (lf 8560172046994641551398) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1826911) (lf 3260743)) (node (node (lf 12147990677) (lf 1044920335634071572) (lf 12147990677) (lf 12147990677)) (lf 105565532881048) (lf 15638249700) (lf 11543273516)) (node (node (lf 1351843) (lf 972885282054144068) (lf 1351843) (lf 1351843)) (lf 141300197728433) (lf 7986667575) (lf 98966247473176)) (node (node (lf 90673421238059478307651620) (lf 7969885227341442498568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564237461) (lf 3416479) (lf 11677859886)))) (node (node (node (node (lf 1597575) (lf 12885491776) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 8781442893991406600212) (lf 1433647) (lf 1433647)) (lf 9076798002144061571222) (lf 3375389)) (node (node (lf 95118293049477) (lf 1130494775062216712) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 9076843016143592292400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1990891) (lf 3342691)) (node (node (lf 13745439023113) (lf 1044925283906158628) (lf 13745439023113) (lf 13745439023113)) (lf 1400987) (lf 138554371817644) (lf 786499)) (node (node (lf 100617059360903) (lf 1062977065811017832) (lf 100617059360903) (lf 100617059360903)) (lf 1630279) (lf 1693418338862825528) (lf 95667980976156))) (node (node (node (lf 10000375941) (lf 16912449612) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651726) (lf 7969786163542802956324) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 778315) (lf 3506477)) (node (node (lf 1450127) (lf 1130537656016338952) (lf 1450127) (lf 1450127)) (node (lf 9076653869361651925158) (lf 7969885260326791331908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906676933) (lf 3187075)) (node (node (lf 119309428007061) (lf 1071947981182058534) (lf 119309428007061) (lf 119309428007061)) (lf 12953559197) (lf 62129856913457) (lf 878301994438541356)) (node (node (lf 3825606693) (lf 6125057697579801018376) (lf 3825606693) (lf 3825606693)) (lf 57730333745161) (lf 141304224719069) (lf 810733701276532764))) (node (node (node (lf 9597689991) (lf 94564443062316) (lf 9597689991) (lf 9597689991)) (node (lf 12953460911) (lf 1153055656032239652) (lf 12953460911) (lf 12953460911)) (lf 1663131) (lf 3440961)) (node (node (lf 86321931657363) (lf 828747553117241358) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543129) (lf 1153055660595642472) (lf 4362543129) (lf 4362543129)) (lf 16577847527) (lf 10939990040)) (node (node (lf 990895282651873428) (lf 882806692436803640) (lf 990895282651873428) (lf 990895282651873428)) (lf 17114341567) (lf 7852564533) (lf 13087146060)) (node (node (lf 11745468587) (lf 8560081958509419560968) (lf 11745468587) (lf 11745468587)) (lf 1958031) (lf 9445881521099197104318) (lf 117659287601196))) (node (node (node (lf 10268778629) (lf 100063075106870) (lf 10268778629) (lf 10268778629)) (node (lf 29140480991253) (lf 8707908129171172032550) (lf 29140480991253) (lf 29140480991253)) (lf 1827031) (lf 3490125)) (node (node (lf 10256777027746147745798) (lf 738675561106538518) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 516147) (lf 7449976939) (lf 13087653934)) (node (node (lf 1351717) (lf 1062957274601717828) (lf 1351717) (lf 1351717)) (lf 1153027620231151792) (lf 140204310323415) (lf 10201169944)) (node (node (lf 90673421238059478307602444) (lf 8707908112678497615880) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 990910679371776148) (lf 3547567) (lf 105565196386356)))) (node (node (node (node (lf 7158066364012550996100) (lf 12885819456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 6789149499130388987926) (lf 61026049810471) (lf 61026049810471)) (lf 1777753) (lf 3277089)) (node (node (lf 1215997189164187654) (lf 1130504670667014152) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424633159703) (lf 1153052358302613552) (lf 65424633159703) (lf 65424633159703)) (lf 1990819) (lf 3408241)) (node (node (lf 31337759301641) (lf 140754334023716) (lf 31337759301641) (lf 31337759301641)) (lf 4362575925) (lf 69826572574767) (lf 917571)) (node (node (lf 1035927981061849222) (lf 1130537662458789992) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14430036103) (lf 1024123) (lf 10469572636))) (node (node (node (lf 13221666949) (lf 138552827412566) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 8560118002699601379364) (lf 3288719405) (lf 3288719405)) (lf 104576584825608356753915930) (lf 3391797)) (node (node (lf 1450121) (lf 140754333794312) (lf 1450121) (lf 1450121)) (node (lf 35737953558581) (lf 1153049061109858372) (lf 35737953558581) (lf 35737953558581)) (lf 15369543845) (lf 3416479)) (node (node (lf 972878684850667668) (lf 1130511270421233712) (lf 972878684850667668) (lf 972878684850667668)) (lf 16980091061) (lf 1657386792662171696) (lf 94568939651116)) (node (node (lf 7046897701) (lf 8707601867903835865096) (lf 7046897701) (lf 7046897701)) (lf 1663115) (lf 9445872513899808129212) (lf 963856087936204828))) (node (node (node (lf 10134610055) (lf 7896026214343152943150) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 9002803832771928522790) (lf 3691421747) (lf 3691421747)) (lf 8389402717) (lf 3178821)) (node (node (lf 12147925139) (lf 1062934733740933134) (lf 12147925139) (lf 12147925139)) (lf 106115288719541) (lf 16577781927) (lf 10469531676)) (node (node (lf 6509797401) (lf 972878684984377400) (lf 6509797401) (lf 6509797401)) (lf 1581121) (lf 16443662517) (lf 138549404860528)) (node (node (lf 8633859947400709554314) (lf 7305739390291907379208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1761491) (lf 141304291885248) (lf 139649520484396))) (node (node (node (lf 11476770955) (lf 7516979276) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 1153056755678101542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1585320401457348696) (lf 3490139)) (node (node (lf 118207768879251) (lf 1130512368188047382) (lf 118207768879251) (lf 118207768879251)) (lf 1564861) (lf 15772246187) (lf 12214362166)) (node (node (lf 125906229502117) (lf 1130538759554515012) (lf 125906229502117) (lf 125906229502117)) (lf 565315) (lf 1144050111280365750) (lf 138548666662936)) (node (node (lf 103915728511141) (lf 9002749775282748817420) (lf 103915728511141) (lf 103915728511141)) (lf 1098999269854576788) (lf 3178765) (lf 12080382004))))))
set_option maxRecDepth 524288 in
private def p19315 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12a60b584a88bd3167c2f44697865e2c1a34ac38116f910d62cf84348d1f168c5a9468d88ea2bb22d9c59f0b6505ee0b5817a82a305140a8419582da06522e3c5a10b8d17262d085c88b8b16842e246838b3e2c12340c59f163916be2cf85ae8b63167c2d845cb8b42172a33fc3b117211936347864c8cef1a3c34646518d1e19da2f6c6510bd917f632885fc8c0f1a0c30346758d4a19d2316c6a50c59190635986408c571acc31545eb8d7e17aa17ec6bf05f919ce35f86728c8b1b2c322461f8d36187a300c6b90c01179635b85e489071a5c241467d8d2a120a21fc681087d19ee33e843e8c9b19fc21f45eb8cf610fa17ec64d05f900262f580088bcb179400445ed8bda00225b7c14716dd132602984c896f70e245bd4403875a100a5b8c16f16e10f862d383e096970d545a545bf8b4a16fa5a3c065168d08a60338228818f0524063454f8b4e153a0efc17303bd17562d285d48baf16942eb419d82e206720cdc1710335054e0a3815282ab051c0aa415b828e056a0c5c16f031506260b78188830b05bc0c2418782de061a0ccc171033114062d485008b7b168c2de45bb8b4616ea1d1c389074509be0ba826e830705bc0c145c18b46170257bc33115ed0e561c38394856701941594b8d88f62e325c1c06517052d461ad8b50834301a40d04b3b870e2cea10ac01f09260672107c20f0606085230ac6150d36183a5ccc07b013d2e460168b90971712dc5c54b0386b22c0a314c6510c512cde153831c8113053c04442b382e20acc59b4b97889e10725cac217013d2e4e0b882af09be066a0cfc171033e0674153822696c305c45b0439386fe0e4a593c171164d02b6056801e97230dfc2518392964f0ab45934b6189be2d825c6c52f1691192e099864a8c131adc30446ad826a192e01880788c1b11ec1c544418d96192c17e40f7823a03da1ffcb8d09910e6603985fd0ca219c41c0839887f705c4593439d87f611041ff40038006027207bc053070210141ce80f70cda000c356860d01392e3e1cd8b8d813e2ddc33646138d6e184a5c5c38700760e525c4c493092a007a264c4c90735100e02684028d271ae43498482821f134c08746618cc201ca5c3c4ad09d92e1627c851496c30abc0cf466196c219825c1c4d5168d2e060b8819e88070e04265840307392dfe1ef841c968b125c298441b86fe129c1c944198832112420d466f88622d1207bc381073a03dc14c866e96fb132c204839c825f04bc02c807896f7137402e83a296f312bc2784b778d5a1832084c00d0016042214cc69b0c290a5614c830105292c9e0348b2696eb039423583f896670d74599410f896213aa086c10f0026043228dc16f0072060a28bc51b090e145a5b9c6c30c6b1a9431a4b71897e062a5b7c46b02a92db61ac82b496d7121c2984159828e11ac0ac458588ee11622c0c5810922161206ec0dd16cd0f361aa83cc8cbb1b54327c2fd0cba193a5b4c2a50d9e1926359864896cf11ac56f46ab828e0562310c17303b2007a2acc35506e50f861f0854e87370e041cd44a9895205ec2ac86210d361aaa5b2c26506392d8e0b884db09412d8635c85fa8cd319a435b85f896bf075c118454d8a9a11622a4c4a10b4e152422c4b5d86920d8a5adc6c10d6316642f8c5f10d610e461bf839096b31adc33445ad8b3e16b21f4c3e908b12d5e48b81a312612d5626784ea96a7158c2de4b518b4a11e42bd85d4969f15842ad84a095db16842b585c4886b0cbc28585b0879b075c1298236878f0f1c21a83cc8bd3118c2828aec8b7f0d5c2eb45478b4616f42df8547096a12821bdc16f006612f4145818886f30dec17f83788bcf00242f485e6969b2b9c3424b4b84a62c525a4c35d0bb12d1e0b88b4684530e241144b47855a067a5a2c3df082d2d0e0b884d503392d06136831c967f099415b45d98b4a176259ec38702de010400f4b3b897e01041ca422988220e8a040c14b0101089e114822706392ce61e983d1046d2cde26f819e966b0d040ab40ed81da037400f40e981b603a400f415788d6055a599c5a508f614bc2eb41a182e213840d04b31866e0dda597c6630c071ab43014b2d86720dda590c1471641184634d86109657168c2df4b298d721982593c4e1033d19e63658678964b07bc34386318d7e18c2591cae90d0d2c7e0a38b1e96430cdc0ac4b1f88da2c7a2e9c5a50ba52c7e1a28158963b155419585ae963713940bc8a38963313e428946a38d4614fa364c6c90d9618f235ec1d7046513d626884ea89e713cc24284f48bdf1af428385ef0d3e150a351c6c90d961a722f9c5f30d452c161968b04962f2b9c35d4b15866a0dca586c32916192c4e1728ae4962305cc0ba831c961f075c108454189ca150257bc59f15ed2c362cf84670aaa16ba30cc6bf0c312c2e57e83628c7f1afc31f438b87160e3422c4b09850a2c02575caeb0a852c1e28381f2960b119c28385b096070994580c1d706760c7257fc59f059e15541b185ad15fb2ba432a4afb8f3e1dd43fc8af9867a038c56f4af788ce16ba57ac0eb0285196e36a83630bef17dc32d4af38da218ee352863a95e31a7431cc6cb0c712bbe1ef83f895db14fc2d88aeb8d3e2ba635f86bc95cf1b2c3644ae586660dca571c33b0419187617c81f28beb17d430e4ae1868a11b40abc14701ca055a56fc14702ad) (ReplayFast.packedGroup 6 0x18400f4b9b8a3e1a8a5a9c6c50cee11fa351c6a30b952bbe283868315cb2dcc0f74add86a21f9a56dc33915652b3e3668ae90d012b36188820c959303bc56f47c98a161f22560c5f10d9d2ace12b8a9b86aa0dda53dc355046d29462b885c8854b03d41524a29869e28762b685c8940f293428d8a06942713540cd4a0b89d220aa4fdc6510d8926ae25e818493532c342aa86cb8d8217c42ce466b8d8619d41e44601812a1aaa2fdc4b709fb082c0ed8510899312d42b384970a21121e1a982df15c90ffe01e8182872712cc0c242ed830a060c242800b03390aae1a982e306e907fe0ff831c845f018411741f9888218bc0f940f7897e01040c3401181ee27ec0fc8a7b002206d4567401181ee27ec0fc8a7b0022069c528401185da00420fcc0f713f600440fc8a9b05562b3c0dc8392833f00f40cf439394a20bb62598b54855703dc4fd81f9038e2a6a116c26f091206220ffc4fd03bd07e6008822d09b6066c0fc84870a6211ec1ad85d50d96004411684db033a002c0cd80f713f626ac4d481c903822acc52882a706e207fc577825a83f3004411684db033a002c0cd80f713f626ac4d481f9159e07240e08ab314a20aa41538b5283f32d54008419f8966047e144818881e3099415c401195b600443658021001603dc4fd81b50392071c0e08a7b15662a6c5288041007a00e45608a1d14160ed40788ac9009a047c51482ad0332085c1158a1300f60ffa08fc0f713f6045c56680b7142503c625180f713f60ed40e48ab3036a29ec5d18b27142628a4023811700e60e4c2fd401195b603dc4fd89ab1352004450580f1023e29442798acf036a07240e383af14f62acc54d8bab1591047e07b89fb03821b2a078c0f713f62b740788acf023e29440d381bd14f62acc5c181191451047e07b89fb135626a42598189030e0cec08f8a29055629ec0d881ad15662a6c0fc819e855701945cd419f823e28a408989ab13520a1418e836505560bb208fc0f713f6047c08b8ab305122872078c0f713f62b740898023135626a40da81c9038e070453d8ab3153629440cf801300d201940308ac91452284c08b807b0992287433582890c02060c07881e1029a021a0cfc1ff033e12140c48187050a07e4113831d0552066256ec0f713f6008c4d589a9173e2b2456e8a13008e01cc2fc860917522b3c0da81c9038e070453d8ab3153629445d5c06909c2067c0ffc1ff050e060a5d4c0f713f601ec023860514a2069c53d8069172a2d0a5d3c4b309dd2b765d18add159d2e8e03180f713f606d40e38a7b153608ac5d0c4e103392e7e07b89fb135626a45668a1315ba2b3c0da81c9038e070453d8ab315362944030822b0332067415382a9090a2d4e0c48187050e2bbe0fc831c95bb2b7405b8a9a95bb03dc4fd89ab135206b40dc8a7b14a201845cd4acd804608060238acc802303dc4fd801114a206e405e8a9a81172ddc045401181ee27ec56e8ab3002229ec0da81ad04012b7607b89fb03860724100ca9b159e08045d2401181ee27ec4d589a900222a6c0e38acf0966081626a84ec8023081410081870a3612142438285033e089c008819b03be0aa418e4acd899219a63348072840b0a1c10240f7817602fc54d80f700b629ec0d786cb89e62b3a07bc0f70d962acc09c80b514262b345148a0b017e2a6c3258079143a00cc08a802914a12b3607b80bf153604bc0198b9f14a11b2e05f8a9b0d9606dc52846cb8d9602fc54d89ab13522e9c0d58a7a8d972b3c05f81c51535059625e818881ef26ac4d48acd02ca294401980f700ba1b2c5678add14f60fec57784e1033a2c0c5d14aef8d962b3c0b28a5100662b345d0818895bb1b2c5a98ace8f7f0cec58746cb81ee059452886058966164626984f0899b03ac577441981fe031a07bc605159205945288acd01ee0e9459d8ac081ef26a44d5816514a22e9c53d80330966062405f8a9b01ee284c02b80b100f22b74505859106762b240b28a51159a0a240968a1d02a628a420c814f080a1efa07bcac9135226ac0b28a51174e29ec2668033159a02fc54d821901ee06ac5148ab300b21b2a5d3c03300b62e6a5d2c4b3030d16460b28a5100662b340c384b3097a16445674ba3830e2e8625e859095bb06ac559460595ba2b3a0b2c0b5017e2a6c0b28b9f145116161ef858482cb284c0bb8acd017e2a6c05d8a0b041e079408e8029143a1dac09981b7156500a603d81e50052013c0a780870bfe1814304861f013a09140b24b9f8376068c0db8acf14f62e0c5594205840a060a56ecadd15992e761f180c695bb02fc54d81c503762b725cdc4d509662e465c0819d03122c0c0c34b7d897e0622332c4bf030d1846019818281ab1994308814f01a92d4e56681a903662b765288ab306f616462c88adc8d4b178c2ee83670bb108be11786a483fb0b8c1b9407f83fa13ec03f4b2f84ca0a3a30ac3f305210f8613683e081f7022c30a80fa8147123c288407f80fe077a045c04f014500ae252807b005607a40458b2f07212ca62678b86963b0d6c18e4b0782c620a251ac2ff05751ade35b8a3f145a06bc51a4b0580b2042a1c9cb2907251e46211842d0f212bb626c83a28d9704b403c46bf896e0e5235cc08d003d1ade35b81b3038a28aa35bca39035628ba359c22d0d4b136c0ce40098c22002234dc4e10745)) (q (ReplayFast.packedGroup 6 0x16840a284610bd507de0ee823683e307dc17a81f097eb10c45fa4b9788ee2e5c1ee4c0188e6208a5ffc6cf17fb17c45e44be3868a16f2335c4630cd62f8a5f0c46d17c12b7e2368ade97ef0c841208bf697f712f40c540e388da038a11cc52f046b08e4185823497f303945b74a0d867a283221ac45d16a610d25fbc1d103e52c6e2bd8b1a97eb03941fb4bf386ba175a071c0e315bf0d1456f4bf18a3a06341aa823297df137c0cd4bed88be1a025d7c6cd15d22eba5f5c3e5018d2fa60bc82d309ca209c1b88a3e8c5f18e43174be786722caa5f2c33702ad2e6e19982e506e92d9e030819895a713945694b4583a2063c1114b1b820a0ae2500c4e5049a209c0c1851b007a28040a78a1495ff13941268a9895f71b0c27285f30a852b761ab85db06e92b561718a1c94970c9c0bc82d305050efe1df8080943b0d5412b8372941b038c0a94a078972061a417c355140d12462488b44905b118c2d841f983a207e2413c24d163519762d0856d04be19742e44825832e0baa404c24317351fe65ad8af68fcf110431781ee8fa701940cc4791947a2a74358c4b9030909de13b8150805b00b4415461d8a0e0cbc2aa85ad0d821b0c32086350c391a3619b8b66805b00b4414465f879210dc23f461d849a05e40f783db85f609fa016c02d105a0f6c3e986198a0e16de197845f0b62106e361840b8be60f1e1268bda8777147c2e3428d84be0b0c13f402d8c3a205c1ed87d3067200b4193832d0ff21e7c2368ac884f70614050c4bd09721702016c825105200b4343861d102e0ce41ed87d308d202843cf815715922b7c3ba87f9051a20bc2ed8b2b0b7a12d41f8818504f50a3622e8473085a11fa13dc42d02f2292a050c469005a1b341ed87d315f6187440b833902be1dd405087e703a209ec59585bd0556140c2a88809069a0a341ab882f08e62872146c37706ea08f45f28aff03e509ee3f385db105620bc28482430a3e11cc56e86a281430ce455982570bb607f44178bd7101100b61ed87d315f6187440b83390c3218c4339828d0bb620a4415882f08ba14241e383c9071e0ee421e83bb17be1f9c1aa85b70d6211a4205879f02a2057c064802d08361dd4055825707fa0e7432f837303fa2c4c1ef81390c1220242c087f90182028428d856d04f62832205c469105211cc30e88170672168c0a381570b0a1e44413843308fe15ac1fa8685089202ac57386790d1a102c28e839707b91ac61ed87d315f60a3430e88171052117441585090ce60f241dc863117be1f9c2db83c7071e176c30c86b0940f095c58946b18c3a205c417882b0672168c23486b10f3e05440af80c90eea095c1fe81fd07be20242c084f30ada139456a46b188e61ac22dbc61d102e20a42ed882f08e60ce42d185510b6e16d4503879f0d63051c56f80e50b0a2b243ba8791104e1fe423f856b05aa1ac43444a078c3a205c1aa882b07b61f4c0af877504ae2c4c3fc84f302f213945034bdf83a2090c0f9428d87b61f4c146850910550a3630e881706720a3423485bc851b0f6c3e9861d102e0ce43188afb17be18fc2a88be50eea0a34236882902be1e7a146c3db0fa62bec30e881706720a344144afb8106021458f879e851b154431f86310c3a205c1ed87d317be0af45f2877502be1e7c56f80c9051a2bec3fc4be5857a0aac17288090ff2097c0bc827e97bf0de41ba823d06aa2f7c0f94afb95f60a0411e825f06ee0d4c4044be38a16118c2d94be1868a2caa5eac46308692c1e1908afb0caa0d8c17c82f703e60a0457fc6410c652bee318863f17a9187641481610f3e2c1c08983db0fa611ac072815715f605541a28083105a209422f86810a161b0c31a824b0642187457f4bdf83a21f9a5eac1f305f60a021edc3db17aa2c1e5838774814b0efc0524b6d832e2db25eac3db1052058459a879e977711d45dd4bc58ad62ea61a585c887b720ac41483db105e205c19a8bdf0f3e057c3ba825903fa20242398bc506aa1f9c28f8ba909e613943844ba9869e0af41728ba90ff12f1640b8bdf0f3e0f6c417882902be1dd412c8473066a07f4404834f0ada172436786490d9a16840a2837316260af43fc84f30652097c27282fd05462f140e7818d17a907f61a981fc97ab02ac1184bc58fce091c0c78a9717262972556c55517891c2614d818f059629945e18aac87b720a440b835717be1e7c19a870b0e12057c230877504b20ddc1b98b131056176c15e87f9105a155434084e50d8217c45ea8597083e108c2b4882708f20f7c3528413082e0f6c096810301fe2f340604bdf902e11ac19a860097bb11fc33b86b497b713942a14bd98a3e17a25ebc47314512f5615e859d141713945054bd3868202540a980d701c218042218075003e18845dc80b301012f360498bcc97a3075c12a80ab0a5e0d7411b4bcf8a3e172a5e6c08f003d0296052808096172c2c2d74bcb8a0a27ee1b18afd0b610f0e4fd83c2979313942cd4bc781e604f25e2c25f17670cac5d944bb89760e525e1c4db03352f062b685c91582165a5dfc1a714b92ef60cb80a704612eee2b585c8977302540a98211041603845dbc4b903112ed61238a9897670a0432086c10b5d2a6e19a825315352ec604a8b1e975f2bdc5d6c0eb0aa20a4a5d5c18f05452ea612f856d031e0a8c32486cf14512e8e0758292973f) (ReplayFast.packedGroup 6 0x5240a58b3d134d0f062568515091e13aa1c8c03d07f908be000822f072212b45c24391800208bc0298089115213e40d681b9038624c448b896302e2136c25c8c0d11ea003c250422f8002014c0448317060a082c25583c1119612e41c8822f09b606b4498422f87a2261c02685911342132c0d68931045e067446d821709a916460d681c312622d844b144d580f62e3a1e0c4cf00020c1418b83c1041512ae0298001060a0c5c10588a9099e0f0625c84ec8723052c0a48b3d07a20e445aa88a88723302c1d48b55130d014e000831702920c140a5805307220f0459e820b09550f061e884b1076a0ebc1e044b191460e9c45043918112071c1c884a501110e460298089062e0524186814b167a0e4445083a711460f4c11b81af17422252029c089038e014a255c4b71709014e45e808900a600040d788950956071444e44ab889a2d8445c86a50b6a161c45a4053800222f444383d11146130c02988b909f2161c45a84b50b6a1442029c4f909ae17341eb85311112085c03d8053171d12960dd889287830f444b54391838e0222091c4f916c5022627989490112048c2c9893a824713cc4a480010112048c1e0802c824702242798949072224845b0812287830ec435f893c872306a40da890b00662262091c58b12a504260e0890a811313cc4a4894501120e444a08109113200d40914109804207040e483af036a0134485893b124200f45b088e512a60424089813111f619a434a4109809a008408488fb0d2a045c334439189e625241c883c111310e4604484f3129200cc48581a907210f060da839192420606270819d062e0c3459c417b82fa082a0b5c04d009601244a08921164e23ea044c14b0292022400f8389128213cc4a480010d7e048e49e83a70059032e0e481c11276047c485408989e625240b78171121606a4490402b8292052c5c440018e5e00ac000893d008200d448588990382069c4a48921010f12c41024001805623144a7872f060a0c5c10884a50782021c0f5890b007a0e3c22384530002061425e83fc800300cc44c818100020ed41d489490b222502000c03d11ca00cc44c80210722198c33386030bfa032c03980010111032e01e88e50066048c44c4087805623144a78305062e084439f402b8e5e0c1418b82110056233c39d897710aa22b40198c0709aa021c05a88de810f262c019891b095605ac01888f306fe00840a3807b00a6053c04380770bfe181c3b385e50c46032c0bd44d587a200ac3978855115a00cc26a891a8053045401444d5862e0c340d181bb126a265c26a88c3033921560158855038e265a42ac1b9123612cc0d6820512691cee02080350e76246a39fc3c10fa900ae182831704221cbc39f802b10aa0f5c0604855918207a40a380350062215442c88e9029e01dc3b381a3036e06ec08a892712ae25cc5c188fc90ab00d401881e9078223441e083d110aa23ac1d3893711dd23064438035006600c446081bb119624de2678b79126d00ae015873f038e232c26788cb03722e9c460402b8e7e1cbc27989790056071c1eb88da8057071c01589730082269e0dc891680570ea4015497987a2071c4c34937888e114c1fe491d98060ff2015c3c1005523d6189845316c2300c2a7473f862e0c3439f88c3815608da42cc859008200d44494859914200cc4884109855a042239fc73f10b2230c4498c09038e067426a89169187216439f8c09037206ec0ce84d51151216639f8859118206ec0d188cb1686230a42cc72f060a0c5c108873f11ea301c01a853510b2269c4884859806a06ec0d18859078225cc5a1892690b314d442c48f5923a06ec0d1893691a3051c602473f8e5e0c1418b82110292051c0a58b3d007a1cfc4bc88d111ea0f040f48c05829e1eb249bc9371686266a39fc14b02922cf43978033060a0c5c108873f110e06b4461819d09aa071c465473f8a6a07a439f89a78782216239fc8a1035a249c0ce84d5038e25ca398c40f05711cbe1828317042230343988305062e08440a4830d02963014603872f046605c4378801e8e7706e4456472f980e05240a5872f18221cec4d3821b126a08560b882148e771cec1e081490296305400f848d0e7e0e546094c15870e1d04609c53512f1304639781490296233c46885350436230c0b88741003d301e6088c07119d30460f281e91235301618283170422253c60888c48e630c1418b82110e62253c4628c051823242c0f5814902961cec1e0893d070e007c2468394981f069c44c4c05860a0c5c1088c0c8e630c1418b8211180a0f5c186873104621cc40a4814b181e07a439782470e821cfc00f4c0d8292052c6064c0f9186068c0d788c1174a232a606c18702de122c00f473b8292052c39d873d003d302660481a303722252604c907035a224a5abcb57037606bc4834c05860a0c5c10887310292052c49a8c05003e05bc6044c05860a0c5c1088731126a3014604c1a312351cc60a4814b02e2007c24587311812061c48d4c098916136c0dd84ef132d1cc639881e70e7a302460681bb119530362458b549813122c1c383c11812302e5aa89729813079c29c87408e63122c1c3873103d21cf41e0818712211cc60c388c08e5f05240a587310e5e007a603c1e71181301624581868d1f11a419f868e98070a2c0c245eb963e00dc56f42f588e6))) (q (q (ReplayFast.packedGroup 6 0x2e4c10b809f0c162ddc2f3866d0902180c59d897280e713cc08784f511f625044a4816b0382130c485839b09720354338802b118a17f4005802300e6032c08b88e4821f043c0e481c71275043e265894881ab00e42ff406f98122484607890a800713cc0014021891e1452001c001000612e41018021180601bc0318041008f00f41ce4003804201bc01780fb000622a406a80471149035601780fb000622a4005806903ca00b2023cb610b1622e2001c06f004200bc07d80d50d2a011c4c7800300d2261c20283ad122e009409080490731000e0378021005e03ec06a8695008e245c012898f02420124226845316c2268420b80030bf201cc1d6869b130d000e203812100922d6430486130806261c25583fb042e08ac14d86e3000603e206ac149089a114c03282b3055a2c9c2098110808f01bc0e08915076e00b2010c02f0042011c0878668808f22742f288a8804300bc302806f02ee12e40318203007a00e40058021008206143598271016e011c42c889d111a221c45488a5024e035433f4047805e1814186837b008e04944c78963119625cc1d9812900f601cc10085f9130e18245ca84aa824b011c26a81c911ce255c4af81250cc219fa302c605115222540d9889c86f7259c0e4899a861b236c0e488d681f7199c33188a880df199430380bd00de12e40318203007a13cc0c2814b02922cf40a3802d00e203ec0da81c909ce0ed41d7892712ae0dec4b583fb05c21da207dc02d0296052459e844708a625cc1d48987061a24744b1406f8cca181c05b802f08ae1134279810f0cce19a4359802d00de01c450580fb07b91996303800b00c61afc279866700d200b433283a9075e25ca371c8db0382234a34ac901038223da332c9870382244a302c6050cc919a64b181c1121d043e0e4810e8ccf199c49881a7122d199e0da81c1120d19964b181b51249198e44a81a911250c361868313057a07240d8893109c20fec03482290e620e8a07dcb27095613841fd80691202085c11583a30536236c20080fa8c47261c1d489728c0f00b401784f309d222a2302c1c9036224c22f2c1bf0392224a087c8a9037a245a043c057010d00be05f859300ea164c02e805708ae11341ee8b29061a00bc18283730b26051c016803500ba016c2f28605021e046c3bd876502c21dca302c96312b60e9c4ab45ff897208240c345e580b2164e05d802a845f1c1c37081610e31043e47c81ab034a23ec03588f6816302c40df81b3120d02c648781a91249021e05880b3005501ae0198062805f01ac005802f017e00aa035c035017602fc015805b00ba01ac25c81890512043a035c4f316ae00b44a4892100d60e9c043410f806a111c229822e810f261c0d4891280d724440d4897280c7080c5034001800200b403588df00c6015c043406b805a0004035890500b2019c043c8ad13160ebc2f2406b8136021c49a85ff12ee00040058317060a0c3403588ad017602fc4a78231042208643328c070f9501ae04380f30002026c036806b0bfe25dc0878592810f00b42ff8977000201a402d898b115a0ebc04389968bff00b430388ad076a0ea44cb898b0c0a000400b800b0bfe24d40d3891a8c0f000402e898b074e179627989968003179400084f3132e05240a580bf115a00b41da8977167a070448d45e589e6265c18b8149060a051c0a580bb017a22b401683b512ee2cf401d85e48c070ea41cd4099828e052c04c45ff8292052c0b88069003d179610680988b2724d40da89968b23119c19885b089eb25241d7894089ab0ed41db896e895701a45d041818c6a1962069c0d31242071c49840d3835a06d44a440538056002c029888900c212ac182831701a608440c0889881a712ac01580531112018c030805f095a225444c8317061a2ca44588233043613d406944ab8056014c4448061112a22640d788a883cb1afc25840d3911e2254451844d061a0c4c22988b905761074204829f10bd002600480d283032e946044135896222a2029c09b018100ae0008053006a00aa044c13501120e9c1d88982826b25ac4b983ab12dd02262558986806b12dc01a83948057164c04481e500a600ac01981350b2602240168b5703021352015c1350112052c0a4801f09160e242c9802b00a50dee4638957029e0a24474402b835e07140158079005a13540c48591074e249c1bd89568b2324ac1bd895a89ab06ec2c883a712250dee1708b80826b014c1bd84d502690dee2c9808903cb05bc0b88b56826b164c46580530112000418b8149060a051c0a5837b07ae236c09a85ff0416245c2f281e511de1b8c018801e8bff0c5c0a48147061a052c25c8033031200ac00f86eb048e094437286e70462121c5c045e596ae245c26d81b70052258c5a38900826b05240a5814f11de00c400f8389130e00c44b98079026a00b4255c3a5131d0dee2c98053011200041bd85e5062e0c3411b84aa8bcb02d402944ab80a6115c22680b517420f721bdc44708a624c45ab81ab097200cc0c4896306f612aa2c9c0530002115c22684ad09de133c26980b507b916464b981bb122113560a4814b070e00d400f44ab85120ff2117c37b07f9014e044805309e622a42558317045e0c341e98237035a2e8449844ab80a613cc25589868997070c4b144ab80a613cc45484ab12e60ea401644ab8112) (ReplayFast.packedGroup 6 0x744284862e8f23100c1a9879104b22cc23c8c35308060cdc59882b10f2223ee05e8b1e8f231e440bc87d891eb025412c815316620c2c1058809842200f45db479189ea145c529440388061ffa2ddc24d0a3e2d12111c1d10445100e4238843080623d42dd8a9b101e1fb4123851f101116ee42184030f220ce42dd88f90fb123d647a87fe8c5f18bc0f748f785c60de2430c44710c2000247ac8f7067223d247cc179049a28f247bc843080623d419a87918fb205e4126879091eb100c1a983768f2313d43c848f388d22d3c2de4403908e1e9420182591086095c19c85bb0fb21fb40bc851f09ca29544778a4e880708f412c825710861f643f6884502f2074420148ef96aa133c5b548eb88d608aa158c51b07fe054a153c31d054e08c2113c2b1044d07fe0ff880e91d312b458c48e789c600b244ac4bd0acd0dee235837a83ff22543bd4019803209ac0ff42e984120ba23c7c09701c2054a3c3c78f0f0d239623c8bf28a97152c1374475831e0b2c23a8baa91bf06642478065027523060a287a490132a7c0c78808910b0bfc0ab488195fa2d72358cac10b3509e60da8a6283c70c9c0f1827904e623022ddc9ab0d6216ea43fc17704f9217619285b0815f2b9c057843b1451152626e854890b7074419382fc89eb13d4440885d0a12221227ac85b0a0a13d242dc87f10b5235e1a1831c91a70d6c23d88cf0a461762468c50d0a1e104a467c47b0942104c29485d89197032413e48c784be09fa462c5dd153502be12f80ae91870cac20340d181ea0342441c08302ee1b34441820a815f16842b680ae90db15ec5c6478f859e0b543c748618a062f9a30ec35b0c39154e2a985570905134e26984a08f0f21c416d87868bdb2164430834f10d903461a7857116d20482066c0cd01a217b2460c64f0d8e16b245ec47b020a15ec33748b9841622b625c88ac916b065c11848b184d60c72456c033031122a65868b171775220e0e782fc90f70704558404180822df20b2c211041a00e40b2454f8ac6153a01bc039006e0a3a371c8830dc621ea441c56d0ade220a20bc525082d22965738ba891470c840f948a18c6207ca2a7c33f0a9e170244ec88900660a3a44cc1b3139d21fe285887e912b03d441d4893896a144a0fbc17302e208ca056c0ad03ed0ef61de8584911f2dcc2d6488d88f21762444c28f10ea061a0facb7303e914b625c85128a4f149c29684a0910f1e2c032823083ef08d40fb8197003d12c62d384b08f171e2c11b42a58ade0a9243cc3df17160ff243ac28f097a0a4a2d9c32f03e62dcc2d9454f852212e42a740af869a2b9c32280af088110f60e881ec881b10f4206422586a2147c112486b89c6150a42cc34d06a221ea42bc1bf14b921561a88846905b271c4db81bf13911cee39d8a39177e275a39dc73b036a070451548099786298a3c5c52d170208c23b4c10116d9114e2d1833b08a60834223828b0b810eee1a683ba8ecf0dc4347473f93b6298c0d38a3c8e7726e40d489c48e5f0b2c16e878a8cdb1344336857e8dd7070c0e381ad14c91b9e2ee83788dcb14bc11d46e38ad621d2359c52f171a137c261469b939e276c0d789f8856b099415a469595ce0482164c18f0592296a330c661139d19fe2768b5509a2174a338c351177519b624484ec89ab076c26a466994d6273c0de8a328923135c248857e80a705fc029466797862fbc2e9466580b62e02134c35d04d11136235844c8cc701945cb4661938606a44fc45fd8bfa21e22d7c3250b5d18762bd85d88c270c8c19087ae877715b41dd40af815e171a295c309024909a6295852504d1182e26784a08a030ef429185008c130b8413281248c0f17042a885968bff11a419f85fe8c0715a45c6460184ba04922ffc5630b8117f60c7886a8bf3141c0e881ee8baf11ec2eb421f88620f7c5ba40af85f6087c15140ad815e02b22f3c14904ce2c022f2c0eb051d16d6032819c8af303ac14a457581b2007a2a7c291052600f40c344f58a0e215a26ac3bd0a0109a619d8b01162209a4250429781aa0a5a209c5790825130e11984c3046d132e1a3880e898701845c044b184d20c72252c489090a160a229c33b08a5123e02d81988903075c19d80011612082a23ac2fb0445115e0be820e88a70834142c28506391136077815a882f14ac25044138aea1282104c33d0411101e282882c880b0d44404440386622bba1edc34f17810e6e0878bd287330d445e7438186b62c6a1bdc3df17e90c4e169861c8047008c2584121869e0482186c33915b908ae1a08600841311ac564404d89720132100c46d17c50796034869a82d701045b8412987b607b2093cb3b1716082a092c33f01d6158c149412188ea2942087c095141904262f18b32804f0cf40ab400980f6009c00440d384922d72065c25906ed01f61a5851f04921a8a039c233046e01f45cf405386762b34148404d807208240c5402f8b6a1772011c3af076a25aa001c1610ec90006000800309e600bc069804d01aa00ac03484f3005e013406a802b01a60184011404d809a04244a4404d838e269a011c02f08ae113401183dc805f13cc0178053113222a406a84a4804713e4279831308a6034c26d810f168e01cc0e381b9130e236c48089170702013425c80d50056232c00b800b004601ec5b1818905120a2c477854f018a)) (q (ReplayFast.packedGroup 6 0x22e09786ad018d001e0038b3b12e901a601a82108097012c003800512ea112c1c4816f088a16a422a831b097e15244d1857d126601040348991011616244cf408b851606c44b240698096001c0028975097e0ffc26c830702de112c1c484450b52115418d854900820c541f783ed0526112c2d186a51349012e00283b7071216a422a831b089611142d1816f0096147403484bf0a92022c2c685870b16225435289b28117112c1c4816f088a16a422a831b097e152402083070b460c544ca83ef07da0a4c35289b480d3169c2d2897100d213744bf40698b1a161c4ac889512f9012e1cb853307a20e242d484550636112c222816f12f612fc2a483ed1362161c4d74045800e13a44554005871216a42d3816f008a12841d0816f0b4e16a41c4804509421364260844b088a115418d85490afa00141d883b509460dfc0258897117622cc1e9888b044201a40b6852d081222bc27b85210d321a4c2a288b70366225444f4069835e226a025c16f071215f418c831508a200cc0c3804b025e1ab4063801f179a0292025c0bf128e06bc49740498d5a04e41494045800a0ec41da84bd0972128c1bf83d300920114033806900ba224444b88a7115e22dc44584c507a222cc27b8221009625a445d404b82da151414f84830c520652024c4bd071e11142288391090a0e8c1e984bd0972012445388b7081e161c45d404987120c6422a830702de02ec03c80bf0102084400f8419030500160038319060e0c3c00288ab009212e44cc83d1016a02ec05f899d11ba23344a58b39042207a429a821d109d0126003800511560174019838902de15f40c4893302da09c403c811306fe0c6422a80b501762374466808100a2007c2ba80c3001223c2003c16f0966134a002c3b306fe26442708895133e129c0258005120625a44d183fb12660a7c18c830f07a20f4c4ce823b11ba08843f1400592d20c3c18a829b057607941e983d1080226740b7857d0972266427b89691346131c46e84ab042e240c44a899f0a8a0014045867c800b237425582171206012418a8005000e027c307829901f2044c08b88f105120ae2025c969134622544cf8545094e0dfc033822908222c9c57684c107a624cc4ce88dd02da012c11087310536065431286270d262ddc27b899901aa2e64466473182620432270c9650e6208a4270894e8e63259418783150e62253e0d889328e630fec39881e48afb16a42d38389129d137e2d385a509be15f24b4c5a70b4a137626e840f0af922562d385a305162252269c5a90b4e0e24269458b8b0e162c1f689689303168c2d285dc881316a42d184088a6726144b8899309b20ffa296c5a90b4614cc4578409840614b210dc29f0812086a42fc981075222fa10dc21b10bd218e001877b0a6f20740ae87a4853b0c641878233062a0adc4bf892912b224fc4bd829d0a6e086c43149a193420e9c1d58970934326141d8896c8b1716342c5896087ff16a42d3816f070e12fc25043cd866e054a134c5a504d10ae61fd84ab07fe0d641e682ef057119a633481b1034a270a062c0c50011056619b8158932f119c23f8b2315ed034612f80d0931f1394165859c93170b94589898786f2260e1ab85dc92f309941708ba28b5f2d6c2d74977849e0d8a2ddc2cf0b7525ce2ed8b50928b25141da83af151125be18b80010a060c14108407383ee01ca094c32702511c2610b87088cbb0d3c32e496b86822ee2370c6e102be1b6a4b3c7ab02be1e02029c4af00a5258e3b8815f0f35257e216876a8daf058c36b495b8f3604843d54957900e048441146dd8dba1c0a143c17d050d106606c841892a71c1c0b086e08f2311cc2388840882b11dc20a444988921e424a7c4e1094125264ee83a713bd251654683a91521250655283a9154d24ee49b89e9127627d2487c9d713a60e9c4ea488988e62ea22acc16f1281113623685c084cf0ccc2ac40df801a099c06f8888867b0cf422646eb8dd6243a49bc937157a0ea4562494182e6083249ec93713d224ee1d389ee926f0ebc1da8ab6926b140c000492b895e12cc14849278be2166a375c6eb124e06bc0e289c6924f1bac4e481ab13c115961fb83f90aca0e5220cc3e308312496104800292431f5c41f850b106110661338418923b23d40b084230f45246e075813c87d7117c230845d0f850fa61f583e88dbb058436e491788e21f5a48ac81902c21e82001c0030ee6057c3ce400382c6000a2bac0310aea01e2489c2d912090a1e0738042850b0a1c14249118b4a099458e482d9222245448981a9038220b248ac911039206cc4164913937606d451649119222244c0d281bd1059244e53281a713c1244651f8a2f036226f2487c90f14b629740e489c4921f243c4eb81b313a1243e0da81b11501018613380d9018d017e02f80610569242e22f845d106d241e1a382a2920b0b2c40349018e1e1bc45ea872691fb0d345d548f58846206a3c8c44f07b919ae2f8865b885a166a317c471086917b6285832f0cd5160e24e84930b0516ee1a5865b1775100e20187fe81970d5c065440388060d5c06588430b760ce43ec8313108916ee201847b0b7e148c29488430e2a1c643ec831311e62112065c3350195088e11f822288071ffc4238403066e23d43c8884308060cdc55985ed0fb209343ec87ed101e20cc0bc83270b76) (q (ReplayFast.packedGroup 6 0xd941b5825703bd0c3e0dc81a303762722182ca5b03522a0202bc47f00ae00b215cc2e316950a6651e822f949e06bc519421b95422b640dd8a588433124c00b8b8115ae29f40d48a5681ab0e1c1c680e501a902664f6821913e500ae2ed8b2c804702642d28029083e008c015821b05321c64117814717c211ac1c5846f0e4e117c0974299805602642e8829908d2178a14cc5a50716051c117421b80461264245851484330e9c4fc419f8de2141c393402b805602640118029033e176c3938719083e00bc21886f10e1e18bc389419f8046122c04c8357033e17540158029092613ac297848b003a005c007801b005e10c42c18187042a23dc17180bf1059067e23d8098805700ac04c409d8ec22bfc3a240238132008c015c1470b4a067a011c02304b208ba011c72101321c64249848b09d6008c2d280290712007424e838712a600b4017833506ae0dcc58981fd027209bc022831d03ae091c37b40238926122c1c48017070e00ac05d84eb005a008c04e4135848e1502097c29908fd01e603c8726813b188c09a409989320f542458719013202742ef8511005a254c393821d04322cd403c409d813a08ba04cc499092614c400b800f06aa095c0978447060a0c5c000802b143a0aa4281809908a605942e0412f89261264298802907aa04bc38c821b083e0aa419a8337053211fc37084310f210aa62ee8ab28437086c2d18194853b11cc39642998d0e2ba4480428b800a0c641838253041900ce129803284530cdc1b9421d8db6058c38341df8932006c1bb831d04b2077a10dc45b02d2051c1c542198926122c1c4838715862b2c1d384ef15a1071633a868a833f11ac306419588be11743ad416d85be0dd20b4c46108ba1ba20b3c48b093a08242b3415b89ca2b42097c5a308d20e2a061c0c31282278208fc5db0805046e249848b002e003c50e8373033a096427681871059045e1a2856681f30d140ad40d588d60ff2062c0950679030e4a483af076a2a8a05aca3b146206b44e0409f864a2c2a04ec5a3028e11b41c5408b89ca196a044cb4d08fd01e603c87570a161d0203cc5050a0e1cf2014c02d0052015e215871880ab0b94133403386aa2d7a017c6e10e3100a6249848b09e200bc0148005001e005c249848b07120e1c0448b9100662af40d78a6c8067015c0078017070e00cc05a80bb005200142458493071202245c8802f00f20624138811306fa0e9c53a8a05141e05b402a81ab155204b41448a25018a2862019c00f0052001400b848b09260e1c1c48089172200bc56281af14e100be02b8389070e022c01780bf151d00a6249848b071200a401984f1158900ce1c48029148e015c05f80328053015c1c38029011600be05f8a93074e2a2a014c493091613c402b800f002e0e1c05a80bb047a01e4249809d149228140d181b714ea2aa45c0819d025a0b8c10b802912a600ba04ec3a70376291202bc3870712015c03d808b8926122c275407b926e0eb41db83b3157101a623c845880bb0e941d589ea80af122c2498057070e0e2449e84eb13e9015e2458493071201741d2805680bb0e1c1c484930916279c4f483ab09d627aa02cc3b113e1015e1d884eb13e1014623383c30b21013e12b848680970ccc1bb404985522cda010c485004101164a2890e806b0cbc283845f0b6100ce0dd8a8e80630de41b983390bb900be0898a0f00f62894027809d0c1e187c0b38169029e0d8450c8133155100a602d8a0f005201e4018802f05fe054a014ca051526283403b803312d6060c52481b71552192c0968a1900522892019c30303ae054c1588133149206dc554402f80b628145078a93006600c45248a1902a606dc014830315522894156878a801300f408f4007930226b2002c02d000e2cec002898110bd001600289811319001e0038033017e02ec04f4007800e015c02c805b000a0c641838035017602fc0228009074e00bc03480f6805f24a40d7893e80130014003805700b6016401a80bb017e005c2d484550b4e112c0b78009005e240a004c44b0b5211542d3816f001200bc4994009808a0c3c18c82310b52169c225831508a205bc00488dd11aa12cc25084d1099e0aec20e88e304362382004c5a90b4e05bc00482190442252c4a884b30c150026187831904620024024894a8013111418386ab0f2e01244668009029e0a244784049889616a422a85a702de00ba022c445060e1aac18783190462236449688ff1192250c10c87970eda053c08d81af11da25740cf8988805f12cc01784a0806b01d4003402f899e0f72004c93303562592003c033000a0c641838007070e122c2498187031202ec05f821100122684277899113120e944ba400980f20c3c24980bf16260c1c2d28315027201240178b79134a00241d3895d038a250a004c387127e25641b08706800f0c6422a8007017602d40404007806601e4089800506320c1c187831508a205bc00f80c3011602fc05d80b5013e09c42ba80c7025a03f444e878b0422237c01a8007128e25840d5892e800f001c49688c911b225b4476816d00a20dfc0044007874a24a449f81ab12b100160258045017e00140258045000e00cc02e807907120c6422a830f062a11440b780bb07a202d411b80810956007c04f85750832031c5bd812d16760a7204fc319060e060c0c484b90421) (ReplayFast.packedGroup 6 0x1b5c38a4173817e0ecc24a848d02e205bc05b84ef105a0dc41d885e10b4a05cc0d783a504b506be1b481af04b50ece24a848d02e205bc05f84ef030d069e3348a6b1486069c4f241a5834a29e21d6cab114d606a452143a7865e2f542858ae4830f061c3308a33036a293a0b9c17102e60d7437243a5828e0d0458843a18d3e14fa04fc2cf013d011e07b8046871715ac5dd84290d610e1e24b851486eb117c2aa8b5b0d010a9e1a2844c82930524182896e854b0d640eb8231032e168c1a182a5060a052445842a58686168c1ac81d712de2d041c540ad86b202b214cc10f12d507ee00281fa850b10c41d0426f88d20e1a0f5c473178901761d6805c81a30b0406841e78486079a00ec3530039078e0f581e284330d6415341f7869a11d200cc149003102b60fb80ac842b0d74359421386b60dd20f4c2cd0549079e19785f880a712b402941bb800a0a120d1c47901f70ce41ab85db04de01e202fc6ed00be05cc0b7823d02360ec202fc335047a017c07d41958b46235a0bac35d0639046e1a0819481f7126c24683a6816305c414c808714c606a454c4087834606ec53c405f892a12340b8816f00be13b4043836906ce046a043c49500be123427685db0672168c24d817102e605d40b7831d037203ec12b8371010e14c4058899b11b624c411086f283730edc00a405f8672168c0b9817500be1c7456d83570e520d5c1a9849b092a14c42468171093e05bc2bf84ed037215b452c8a7f03522b620dcc7490a3e2b4a0d7c2ff02e605bc0d780bd042506be1b483b1093612345d8851080df15645c3806e81f311cc2e540b588da03e200ac01506ae1ca424f801506ae0d4c24a857f016a0d5410c856d02e229840c786f2816b00541a986fc802b0f7400a806f82e205bc037894b121a06a4491406f82e205bc0d782151231005605a817302ea0ce418e817102de01bc00a8592816b123424f83f1016a1bb40f383330ace05bc0f480bb037107a639185070765079e05a8173002a05d42c9831c837306e40f581e9147506e64ff81e7140502d61f881b907fa0ccc05a817102de0e9439f81e7138606b451943fd86ee06e60b9817503720c740b7817100dd06e61b683ee816b123424f856702e205bc05a81b914be069c4ec43f1892a1234278800116220ccc1f7836d07e20ff43a1848d093e159c2aa873909d22b5a1fec179053305c40b7829887e30ccc37c43ef82e205bc1f6c11b07bb125424684ea876f05cc0ba83350ab224d418e43b38e9a15543af43b18dba1c520dcc1b9034627321d5c6c30d8e18d42fb88a305f20d8a1d3c5110ab10e9639985550e850e862b184cc824708dc0918230873701744f3429384ca0b841494397863e16ea1c8c24116b909be13785d4871b15dc2b9822a80af075c02b438b83ae008c12a805784622c3c02b820a8713155416785ae840f02e441641fb83f6081c18e43878ac621e42ff426f89ae2cac27c826e800f001c479437d800e23421bac007119d0dbe00388d2815b001c0564365800e149a18dc007082d09a600382688633001c2094073800e01ca091c007024503a600380e881db001c0764305800e2f3215cc00707350a76003862084df001c2a3422b800e128200fc007003d087641b832f0fa9003e00787d883e326040f8421b90b6195210ac1bb04290866379823f0dd906be0d780050376242210ac1a3126507c610a8005123e06ec0f88954842b13cc4d241f1800a247c27980bf134a070445f405f90c20c7201bc00706b2075c1328b030bce052c4b78037003e017c45a41df86ae223208bc31106060a3a014c0290fb103560bc81f08123001c04886b880af001c25c8122805f245441940298f2a05843e8400f8f2a057c3b540078e32003c0038952801f0824007848b093a055c08b80d48047075c12a8236802f02241cc400f8e320874003c057000e096419a835706e6008c249848b001e00bc00b8b130dee1c840c484ed048e1cec09c802880af008c38c829d00ad008e0038023036e005c01740578e42015c3428ae70429015e38c81df00ad085639683990ded077e003871908b6118422e822b0dd104be1a9812e803b0b7c59f401b88e60e6200bc0070046124c00b835504a6075c15c84c2802f007400b800f003608520dbc35504a61af20cac0950415059e0448bd6805f001c475802e80f3176c2df4007800e01e4017412f85be03c2003c46b036e0e1c1c6800702ce0fd2003c147000e11ac1c581b70e320654237841f025d06de23583370932122c28a85c115be0fc401441878cc2069c0e08a7882d307240df89c282371adc08d81b70376068c532411b860a069442b409d8d02108c5a9407980f202741b8836906de02fc08d409d802e0074007801b00f2095c10a80bf0916061c003849309da007424e882d01f60b8c172826f03bd01e603c88f706f20b94249848b09da003c0c3849d02d202742b382190aaa1d3c57f8734833f0d5c2e9416980f223dc1bc82e502d2124c24584ed001e061c24e833906ee0d5c2bf821b0ada1d1c3b188f90ea105a6007848b030e1d4c39b88f90e9501e638c8be5033e01e42398bd70da619dc0b4805680f301e42ed872c862f02ac11a419f80f20ce40fe870080f31c2c245849309de1264289872109ce067c54a824d0de1001e24c85a30916146403c800683bf))))) (q (q (q (ReplayFast.packedGroup 6 0x99a0ddcb4b03ae0d54129896f066a06ea0f1c59f03c50eae19083aa806f0cec01b42e986921fa2116c50510b908ae23685e104590716284822a80fb07140b180030eee1db403e877f08521e04174847317aa0edc21a86bb0b1e2292214c77f05ea1dc416383b705d323ac3b5407d8eee1db45d8876b05d21e04239877d0a1201f2174c76d05d21dc45d8876b048207441908b1f01061ddc16383910efa195428488a087230c841c843b7864a0eda20ec5f701a50a2e19782430bd107161458003038a0bd46008773103220842168435077b23ac3e841c58516000c58f8adf011a0ba460081c50fca2064411845d08fe1a145738399103d071620f83df01da041c0e242e997622c7c1a285a308ee0d6c2bd861d003202441cf810716fd0a2e145877310c6201c16685e31032208440f850511d6145c1748ab485171dcc4318b1f17621f9440c80830fa210b422e881f0a12090c1de847f086e0f24339869f05150ef634585f3051721ac40b422d97c2080425a83bd0a2908ae121853e841b201c0c5c42d02cf11cc0b3403d831600f401c80b483870d5412981d7066a0a2c106822d063906ae0d58a8714d606b44f241ab8456070c0d5416d86a605b2156c1a108ee12ac5c982ad08390ef62d483bc824f2cec093820c882f071c0d68a78882b05a44fc4043825a04ac02183f0882703a40a141bb8376082a14ec5a308d21612034c5a500d1031e18880c705390fce23c861c875b1afc1f985c08353298c54c81a9147906961d681a5036606fc5194319863203844f281b514d506960d28a4e8147121405143e189fa083a0d0c1a116ce2f0c0cc8bef0cc506ae0d589ce850b084425c820a84d311a4142421388f21434287826904262d2202fc5c107c2017a0bac5a503ae05d21d8c10708f20ec2208c26900e5087e1bd84bb043d0c161ef841481c3038418c4099860a0262040c4430101103e22e845f04de20da1f8c10307e107de2b681f688130b2c47e41df97862fbc0ef43ff89222a0a1fec51d0ad2077a1f8c0ff003d0fbe2168088870f12241c3404d97f60134153405f8a1e143402f41b783ae06da1f6c4c902c90f762fb83d9858e034a149c33b05250f161a0878e87872dcc34b42158ad20dba02ac25300a906de2978215036d0ece272818f0cfe29e2070c1c91131025e070809707990e3e2d38b4080a301442a940cd80a203321c6c05109050e16271859a87070e3c1e2426d85aa0dd20fdc0c90d19015e587820b00ae09b40fd43778ada203204fc555013d00ae1ab802a85eb0d6c2bd836e82ab15444bc405180a2055438b815f02c211840a2838507061c1439586d90b4211cc17a864d0d9a1b145eb86ff06ee1c945868af70df61544199897886ef055438b815f0db2058438280510e560e141c182f50d9a2f5c37f82e30672287437a801b0e3d01460aa871702c21c141bb846f00a20ebc392405182aa1c7c028870c86ef0e340aa871702c21c141ab815f0db211840a28385070619ec21f864d0c6a1b141bb8725161a2bdc37d855105ca20bc58985790dea09640bb871f03ce1bba1bbc38d02aa1c5c0b0870506ae057c36c81450bb60ce45cd8adb06ee0aac37d86f504b21bfc194825f0dde0d340e8864e871b055438b81610e0a0d5c0af86d90b3e1c942ed833915b60aac33386f50dfe063c49c437f8672176c2de436f88f60f0a0aac71702aa1b7a179c4d109da12bc25682a6838b0e7c20a4155838a1c9457082f302a907160aa81c505e710b436c41c58e1a071459a86ee838b142c1c641558dbe1c5c0e282f302aa039436c42f38766117c1bf838302b2020c04a836e838b0bcc38b86df0e4a2c7c041847306fe0e0c386845d03890f2e041815885e70bcc38b43b18af60f6430e426f81de09bc05a42f38dbe0f2c39283b10dbe0bcc23681a30e550bce36f870502c60d1417943d987b210721d8c3b10e210ed623680fa82ab11ac22f88eb02aa020c1da43cb8e1a1c7c282838d11d61bba1e1c5e30ba90ede5ea824111010ec61d886de81f711ec07d43b187622b845fc83b707861d6422e875c8787117c2318754820303f40808090876f1c940418095076b0dfc1c1836f8dde0dbc38643b18db21b7c38b83b10767058c38243b188e20dfc1c1870d08d611745908083038b11fc0e283c4875f11a407d43a584b2121a1c6c37f0706118c1e18bd48703140c2a882a685e7055c36c41e985e607a21bec26505c20e021b7cbd50a161b0c33a83ca80a30dfc1c18050802b095400a43658a0a1642028c50500a10c6e1998b64852f17fc2b1829686332ac44fc81b114f10c161828abf07522b1a182c3b5075e2aea15cc32112ed0a9622f8acf17ad08ae4ed81b114c5005600a82a4829300540a440fb802a03ea0d1c0150345084e00a838c806f005401b4091802a0242003c015000d06e600a837c835f00541094173802a0dba0b8c01506c905be00a831a8267005418c40e9802a03a2076c01501d902c600a830480df005415c405f802a08aa00fc01f002b017c0378015035d01be0b983ee80bf05cc0b8816f07da005402f8132802b05cc24a8015066a01bc058413382661c0a058c0b102e60d9c0dc413382e605c40b7813307ba1cea099c13306be178c058413386be04cc56f83b080bf017c1258702816305cc1ee80b086d3178c54e41af8e06) (ReplayFast.packedGroup 6 0x1ea2106c32b080d05be0af87a2809b04843cd401980f21ddc0b1801900f2206200cc0790eee083400c835504ae08a415e8079106a06ec3ea804d107200ac41b80350d8217c427286030cb5013600c8079041a06ec3ea835504ae2cc441a85c30bba2b7c064816f041a2c7c2d1801900f206ec3ea883506aa095c1148337028e103c1f9826f0ff601340538825020e0864188882705e60aea0b7c473085a11fc0b786870d16121c31f85f30ff6292c1c083c6841b01e4034416f8316202a03ec66b0d1101e603c800300fa05bc3be87730032083458f8bb101061dac284824f088a12543ba86a710d508363be87730efe178c19288e50a3a14942f4820d049e1daa0b7c07d00f211743c0816f000600642228213053905be3b98781069611cc3bf816f0ed62f5435d86c715ce17dc444877d0572163c21a416f8ee611cc22e81e10efa08b436280030cee124203cc07d003205bc23c84110efe14bc03c441180fa1df4208876b0a1216da208c01917a205ba14ec1670ee105be03e801902de104403e877d0032113414e826e889b01f43b58765010a111428484950d4e0f1a208c78108e61174208844508fd10463428ae717ae08743b8416f80fa05bc3b5877f0f0211cc222843482df231400c407180e205ba1e6cbd708161b42142c5dd166108ae1ac8b6480fb058c03e420d8682025412a8b0f0a220d040eb8095050901f6115807d100e0f3422e8019085a0b3440f820d10462f440848b8d0fa22c7c2b4802d0a12020c27184950d6a166a115c16304560f3403e8019085a084c22e85e316a2300423f43bd85ee09f2115c163045502d646580b484571a1c1e6807d15d200641158213104108ae5ea83bc80af0d640a3834103ae025412a80570045084e0a380ab10da0054115407386860d7412a81d70bce084c223800112de140c0498ae30b8201cc0bf855d02dd084e1ae825503ae084c3df8ae3012605fc20843cd80fa000a1e5c3c708dd09be12b8355045209bc175407d80fa0a741e58018853b00641aa825716620f340a383f3032e029c11a83cf05390f3600c886d0bb906ee12b81d703760f321f9c33702b2037404841bb812a06ea1e5c25706aa08a410482ea80fb01f400c825702be1e9c3d483b900561eaa1dcc42d08ba11cc0c5847f0f361a2c2f980ab002a1e541d7c509078d08e62f384530a06143c0008481096202c40538122843b02ac00a41a382be1eaa03ec5ab0032095c03e8bd1085a057c007848917aa1b1424a80ab171a08e44368083018215dc332407d8b5600642ee8a9b085a057c00787ab08e610d2038c0b10509006603e80710346120c00c87e9106a20dc47587d5043a141c01a86c30c6a0f2a0d1c01900d31ddc0af87a0803301c403e80190eda057c3cb806909061fc2034c14707be11ac10488eb02b201a43f087cb01060ee40d1401980e211e403e83af00310a2e196808503f714240fd40198032117403e828b0efe1df4282820911d605643b7876b010615540e882430b650fbe34f8bda87970f2c5ef428b8efe1d943be836504a714140e2c6c30be6091c5ed41a38aaa17b200cc07108f201f40af8019034600ac03c897308da09643d3851d0f361e540e28af10445006603e807104a6082403e80710032094c23a8849100623ac1d687dd064e0f2c0fdc4950c6e2f7a00cc07d00e2094c00c820903f5088e1a6822283f711741458505085a23ac0fd8bd50d8a0ec61e5849483f71f3c0fd87cc8517204440081fb859a097c2aa81fb176500661f98337028e0d5c2d288eb00320f7c235815900d20ec4048425382be1ea43d3850504a60a2c11e82590f2a2bec5ea428b8f361e9c0ef824709ca063c2798a5c84a70fcc28e828b001e0964243832b048e17a2038c07107de094c3f443ef80e220e2111c18f0445094e038848d106901c603887f300e21db403887ef02be1e5c1f78bb10f96142458f8083028e11cc22e825308fe1a1c33983c907720a721f7c07108e61fc41f787cb04a610d21f7c07102be23ac3cb407180e21e04239845d07de006c3698677092611fa1f7c3ef08a201f4038845d089a124e215802c889b2ec43c18b1f02ce1e3405e8793090e01343c484f302f208fc2748a3880e301c41f7807d0926212c1f78bb10fbe090c2848b1f0106113424a86a717b5125622e86770ca2197a249c84b109a23ac3ef845903a2090c361863507961a5a164c247059101c6228847307de11745d880710036147c36886d30be619dc0e2895f08fd01c603e83ef08a22ec458f845d0fb60cdc0c58811017a02ec41584870562200411f817900e226e2228c47307de1174228801b0a3e1b4436985f30cee0714248c47f11d6257a228c84908e60fbc22888eb086a1f6a1f7c3ef0f021df4246c01b0da217cc28f813487df057c22e87a70f56006c23983ee891710ac23f408988e602242e244898a121f221e6c337012a046c40483cc890711b40d14475885a1dfa237c1670f9d11664268bd50fbd11564248bd50fb51146216877c889f057c3d3444d885a1e02225c1670fc51116215842d0ee90cae198832a88872cec04c443f89b616d2195c32b0f3110a60af87a8875b141428487dc84a710b43b640cb8bb6032a01fc03f075906de12981b681c30af40704297867e0a5a1d8c44f0761013601c804c86370d4c18d426784a6)) (q (ReplayFast.packedGroup 6 0x2b2050c321030100f61a2846d014200f2012c025106503ce12a81d705310336012877b15c200ba028c0cd071a0144130827e804b20744218025069607641288845064a118c28280f2815302a400f420b84ca17920ecc1d91039078612a81d7161e082c45680c083b300943bd884303b207842e182550bc2139412884f31531078616c81d917620782109c51f03d20eea0f0c25106961fb43d2851f06460d8c32c81db8be604d20ecc84315c2184c16c825106960d8c32c85f30fb2142410c41a381620302012c025103901f60ed8500804b009403e81a31086141442241a3908e210c5e88251108a1fb41928463069203ce16c89fa80fb211c4218025021201f206ac075003d01f601284f50a2e178c12d82511539009642180d5108e2f44012405f90fe082a012c7ed0ef6068c02f80f3064607842d58249101e1ffc16383d90ca6196432b86450c5a17c4272818f03960734012807d04d220ea03ec2c70ade241c03e859681e718243ff405f8fda017c26582cf064609441b186530c8a11ec407825f031e23f415085690ade03cc337883a80bf1fb4167832301a6195c2f884e506b611ec23482130bb214a4291805e83472ec43d2400786b60d0c0d185d70a52148c00340f186b62cfc078843f0bb1068e0ec85290a46173402fc34308d2068c02f41d988f60d6c1a185d9037211a42e084d50345035606a884281cf0b3c15c40d581ce1dec0ec814d005203543ff822905b20ae430484ca8453142412782278cb217cc10c40d58a12093c04280d50c621a7c10cc86b105107660ec8ae10f8d07660ec8ae10f5d07660ec87a483ef0c840fb41d98a12093c5c6852f01560d740ec863107dd07662d1814708da2c7c56f8af9068a020c06b88a3039e08dc18e823b044e152a073c0e70646053401487ed010a14245fb86310caa0d240fb40e78f4a1dec2368b1f15f2020c3ec87ed0ffe0c842848bf70c621954069c2cf01a5036606c80e7003d02960ec80a484270d0c2b481b90c0d083628f81e883ef092c16c8362830306045ef41f3817a2a720eec31f059e07720c0c181072107b6475886283d31b4431d86cf0c9207da0eec41d0da906ee194865c835f0d0c2e085ff02c9062e49d807b073505662b7837480d3062c104818b00d201340b187fb10320ed441b883511d605643ea80830a0e00d45b9808a8347156c2b081ae80d3013441c804d00d2058c40c40d188d2153a034c04d0032068c418804d01a201a20d1c1a3031606ec0268835163e2ec404187d50ad6093416e84e50716196c17c82f106a21abc3f4863104ae07b424381790ff506ee02681ba834701340b18819009a006403488310346034640580d104121fea0d1c837106a068c3ea80350d762b9c00d87e90bba057a0ddc0191061062e026806882bf0cdc55940b58fde093c3e5407d84c612a2026c163037601f40018209037601f4001804d163e020c00c881b084a1f443fb881f0a12125432186370169013600c81bb00fa000c026820910361fdc410842504da15a42b7836f06b6201a03ec04d003207742388425031608240af800f05ba10d43d4830d05be01f20c5c019009a0774212847103160ed400c804d03ba11c421281e9084a11c422e847f086a1a2c42485f3075d07a622e87dd0f9a07a43ed418b82be11740078799064e062c19c85db00562acc11e87970f4e07442848179164a11fa0eec7d702de20f428483b5107e2f54362842d076103be13280ef052e0cf20ddc1bb11d6000a0ddc04d003207740dd8209066a0d5c12c8373057a01f60af845d02de1e6c3d38471084a15bc272807d08fd06ee47581ba83bb0e9447581dc83d32d4c46141dd809a00640ddc2590056062e0af845d02de1e9c3d48471084a2d4c106412f8bb61a3a07ac1dd045501360b1804c80cb0d4c10c803080af04bc00e80650215013602680571046117400c87910316212c420842508fe1a1434386790ce62ba40f481bb102a1f7c22c80f50a122c7c04183c90ade10320f4c79108ba062c4258841084a11fc3438ae90c621a1432287f3102a0d3447584590fbe2c7c28481d10486020c0f481f28317068c425879108ba2104212847f0d1617cc1d787de80ff102c3454057803201fc02b847308ba206c212847f100e1a54342405780fe013400c847308ba207c40d842508fe1a143458ae70be6006c3f280ab00ae1f44284818a816b0c9c12682d102f2022c0f7808305f602d20c5c0ab00ae0f1c3e8408b849a035203fc04d00fe11cc22e80190116062c212847f0d0a1a2c57385f3003604843f181bb0f9e14241e5418b803211740c5408b902220f40688209100101fe026801903460cdc239845d00fe084c212847f0d0a1a2457385f1003608a450e82bd011508a622e847f0d1617cc1d787ca84270cdc23987d70a12093420287eb04ae121c3fe82b102f210b42198a3680ff068c19b847308ba20f43ed842500fe095c5598a1d090e177415e880115be0c9c0bc856b019211fc342868715ce18fc1de85c880ff20f421287db0fde08fc1a881470ad62eec16e86cd0d9e18c457485f108aa16642d18b1f0aa2020c153850300fe035418d88008317062c406408b8ad6022a0d1c35317620964142404d834600643c8816f00061174212815f0f4e11fc342868715ce2ba4026801b0f2e095c243820d0772) (q (ReplayFast.packedGroup 6 0x177407c411180f20d5c5cd8b13086203ac08841b584d201e20d9c7950f561e9c1a8810681f32e6c18480f8836309641bc41af8006054400c82e5106a06bc41c801b0d9a2ba41348837006a1f5412c86e6835f20d4172835706fa0c34589880b106e077c12c818f05961f5428b850714cd03e621880eb02e1036e1a880db01f1069e2f7803481ab01dc06a41a5810601320c6c4290efd058e227877c809b074412183c3006900be0268778804f05843d1400382a206340b1816100061de401387a2800706340b0800304121e9a001c18d0006058410487a9064a117c1248349005e14145ec89fb0f560b1c17a879a831b207c40d8003104208243ce8331005e14140e28406800706341348002831b038c00c415d82ba092412087da82bb207c12187d082a31f840a3c14702a206340ae419d88be06565a98034831b0b94199818d0f96060412c810f0fc62c4c3cb830906ae1fcc5d78bd6831b00b43f7842b08be00d428384e30d861b142f986770a8611fc11e847316260d5c3f94171913a2bd20aec1470fca0584013879682a3051c0a887f102ba038c3cb846105ca0c343f98609089501f6132847b01e215a42ca8551052201f40bf813282cb0a7c2cd4151828e1f943f8816102a105763f8842304d21faa0a8c0e30f2d051e034876c82472d4c1b2411186e202fc0a1410b834e0e4c18c41078486041a06ec56b01b9041e239851f0a121a8a06ec51f0111034619082410879033e5a9822c819710c420940ad88ce167c1938085015a2f5435d86c5088217d413b40ad8a1602140fa8bd481471774201409b83a2141c2cf809b04e6078c06e409b8b3e1f9c13a809a8143086c1c8409b911e07ba012c30114690036006800b0221008e05f84f3004a0044011825909ea145c12b809b030a060c242800b033a019e03380a1036607244e540a194ee06c44fb409b813602840de81bf13ed02864f181c11555026e5208a4d039226fa012c0a10047009408980230022026c2f182ef156a210c42285051065019e55589e3036a299a02dc0670215008e011802502260bba011c0110046095410180250146044c02d409b85a20b5c438405b8bc61e1c5c38a43156206940e0819d00b62792011c0110a2d004e04984568023004c00883430b46008c12c809b03ae099c1aa82388137004c34780230136176c0e588468137004c00883a5004500562d18255002a2c0c053814880bf017c128824510d1017e432824710f9004e04d802300be0d5400882590026044c1a182eb06e5026e02f821d0021017e3ff80cb00be00440118bb104b2004c1a1809b015a1e943f68859019e0ca446085a1101e20cc12f80af08ca210c30b863d07760544441827c8137032c423405f8ffe00440118bb11182032c1a9825900260d0c42387ed10660dcc2d0885505aa1e9419480cf1086147c2728247071620ec068805f05f609741ef851f08ca0ab404d815103b6186a04dc2470a3e020c09a869d15ce18e42e382250ad2026c15d80c1020e192a02fc24709ca1194194834300be054430b861b088217cc0e7853d0a0606ba02fc083026a1a7434f84410c7e073c02f40d1942e23bc50a40cb8022032c01140cd815605c411a40238026057429b40138022033412c877b00260de41728402802703343bd801305ca004412c80d0802700440c68093068603343bd818104b2051c0eb83550156008c3c58013079e0f5409181650386111c2e0412383ae168c281850f0b72048c000854d032907661dd8247041906be23481ae8397210c0e587ec831b00441a1818d028f210c3bd80cd028e1fb400883430302072e28f880f0776091c0f44147819a004412c814682cb09640eb8164831b02ac0f0418184b207f20aecbb10021047e44e813a81b72bcc111403d84d6036c5ce402185fa191c204401190861f6401e802104ae004441780ab01da13cc08f41478056211a076c51b0c220302068c3390a560dca010c7ed007a03b400882e5061a008428f88468043008401e801101da0b9427984e50e12203a032c6cd0c020bf2010c0d101d90046032803d028e095c015848702ba211c0078833101e1424272824d0ada00841e0866d0021008654a8a9700420e1c2bf4147807a051c0ae800f030200ac423824d031906060ae8065007a051c3b3800f061a211c0c6823d048606043c2418d901e084c3f64181901e0b342b687ed0486147c1ff8a8482bb0824032414780ca0346068803c81df0b7c132892b09da0814268801c81a30b7c13280d0815b0b0405640658fb200f40768339143a0bac01e80ed04ae00ac19c85a3106614243ff84e50156095c0008065039e093450e82bd064e05e4077851d046a07bc0c686330c56072a077c257000201940e780ee823f209c3ff40ed81da1f643ff87ed1066211c193824303a2142428f817901df07bc31883a081db047c01e40dd848607e201ec03d103902b616a886e81430dc4201408d884e0e1201ec83310861f641af8025049e14241908113007a1cbc265822706c500f63ec88430a1200f41af85e1004a044c16d8863049e168c0a3834517c2080456f8b1f0aa212d406480830a2a028458384fb0fda08ac3ff403d90861f64284835f004a044c0ae87a5163e0b6c04180a10fda2e3429782f301de2c7c0468adf0bd60d141af803d01ba03b40cb82ef040e) (ReplayFast.packedGroup 6 0x28401282a90626036c3f84051814200945f28021067211a402880e50f4e212c3f7814508e607440dd881105c609ec0bc82d301fb20ac27984e9147d039e239801708950396234802506720284010827b01a300b427984e302f22fa4527405188d2009419c80a117ca008412b8a1d03fa0af413d80d100a20574072405188e60c9c3d3871b102205140bc825f17ae15b40dd834f02b21b3436781d303aa155c31f864904fa0a8c0c8819300a10396050802504ae0ce4234802104f603440fe8a1d092611cc15e80e517ae15b45ff40e580fe202a068c84b09e6209a050c02110020094050861910050286400833908d202841ab85db06fe2b6c155856102a21fd433383b2814311a44008805014205441a881070ff50286239833904ae28740fe82bd0fea13945eb83db0da215442f985c10a060f1a043c087143902460bc82d31485021e18180868117138c2ca83fd0a75021e0558a7a810b11cc00b4035831e28ca012c0250fa2021401a808b010e009403d88f50869022e0128818810f02140128ae1104101ee238881a807b0c9c0bc828c804b022c016802500421f343ee8bed0d8a19dc04287d508ba10ac23f838908e615a43ef888506dd00ee13f82f703ed00960128085006b03941bd8b6f0076087a012c08501ca0094045803516de020c010883f0ffa24841678bd50756093c41e4035810a03945b7808302ae0bfc045802508ba00d4010807b007a108c1678087042a0e22043c7f107221954318808701a101ee2388803084610d2012c8310116008401282e912161fec41b807b0fd1009604580850042009201ec08b021200d2012c0e512161fec41b842300d60e24405856902ae2dbc01e81010122065c012408782f2200a01ac08501ca2b845b785df0a2e021c01a86bb15ce028442581eb10790286127850703e500d601a814a810f021c41b408b95c2021201ec0fd0079021624980a10f3a207c3e880210fee24542848085092a18dc04540a18142019448a80290a120084097816301ce102c32c416386960d1c07a818d117a24720aec46108ba1e82050c021005204bc0b08065122a058c3cb81b30142057401640a1869210e421d8471004e22f40c6825f057e02820aec50908ba093c0ae4163805a00a4010812f122a1424127816302862e342b482cf10d6138c49386a082c7245422e815d88fe1a2c2f9886a816b057405a415997ae1b24463412f8fee05843cc4125858615bc046407b8482027a035c42305860562010c209004201ac00783eb10c609c407c804f0bfe04bc281896712c60f340b1406b8042116c57c845d07d6245417280eb0bfe158c3048125052a0c240358b12804301ec010892482df082443141478bee07da03dc20900f5021e42488210a12093c0f9407b828e0084138807b005e055423880870051051e010818d04e201ec017815508e2051c0148065122a0a2c3ce847f06420f7434841558802247203dc021005205542d2818b032a0b841be807b004e0cfc238804d005a10840b7419582aa00840168065031a138c2158195004e11c42b7847f0d1217c4489859a832b09a4084418d900e05843cd418b804200a4032802d09c6107c48a824d00fe069c238804d04d2009a07ac0f5104505a64ab816112b505560108029122a01940a1849300fd050e2398c0101eb05843d5407b80f603d40a1408782de182402640658f4e058440f404d904205843d44027804e206a010c20900ca021c010800f031a00640268471024301a422284350eed01961048271004203e41998a1d057a013c0b1896712c6006402681210ae21b3c2f884231791008610482e504e220bc017818b08e2051c0328333034a0cbc0e881950f4e00840aa8810804305142cf834d059615bc3fc81690041065603281a504e220bc017818b08e206520d2c271105e00bc0c5847106661e543ed80e30f9e05560aa899682f70d942828aea80cb0824138882f005e062c0a3817b00ca021c42487a9051620da032c271105e00bc0c5814702f60ccc03280da83171084016406584e220bc0a381d1005e0b940c587a71096051419685a106a20194338418b905e051c0d28609105e062c0a341a5851606ca06dc5dd10922134155851f01b6204a0cec4010b02205427282cb031e15bc557820514d1062e41c880b0a3e036a0bdc2e50fba0c3413487df0f221f6c3eb882f0846005c0a3416f886a24520b4c25d1759021e138830d0bb60b9456d80f880ff142403f847e80d701ac043414b88aa20d207ac26505c201ec44e40d981b210544f240d981b221ec52140d9837a05a4527407b84ca1da403d80d8810f09a407585ff0ac604ec14a800d140d01ee0a580f480bb06a411780870351016649d818b00f6017402c416d8d36105c13c8a98822309540eb833b02f503e6017815100d203e4104878106a22eec369867708e2108c3b2846108fd03e60348925084611c43be812f0efe038c3b8848704b206743b540e388be139421184710ade0b2c5ee859a80f30ccc0b6404d82de1de2017c0790006054441e8831005e0b9402687d704b2043c58987a306120d5c420801b0d9a2ba41b28125107d0136172850901c61e8c042828b009a11f441f8405061a2102071c0e3141a069441f4079800606bc03c82e5066606d407c82590362260c1b940f9836a044403c82e50666)))) (q (q (ReplayFast.packedGroup 6 0x9643bb87650eda1df43b584450515001e00180190042006c00f877908e2001c475820907e6023c3b58027005604843bf4027814e000c010878100421ddc22e80190ef21114412856b046a147404440078006008400c801f0ef211c43be87770eca009c0158006804f000c00d801f06aa009a003c77f088a001a013c0210f021ddc3be80190ef211c422e8445006211fc2b582bd17fa1a2200fc00300421df44318003004223ac3b580190ef211c43bb845d088a01fa00dc0030032008400b87770ef21df43b6845d08e2007c00d80210eee117400c87790056111406e8780803f000c010876d0efa1ddc00b88630ee623ac1a4831f016a1dac284801f0a2e1dfc4a6809b076d007e0108777163e111404181fa803702743bf401780d21dba00ac13f028201d4074400788c2048a001c02d003e005c5e8801f000613cc00b835704b22c4c0158015000e0544400880309d2091c0bd87fa800f10ac00b8259066a0d5c1b982bd0056022c00a80070036009c27189a90056204c41f8247031e00be0ef8a5c804f0054215801704b200ac4248555008e2c3200dc01704b200ac045801508c211c400d803d013a204a00dc81100d62122003c42b002a1fbc27189a90fe1000e215801508c2001c138800308e211fc3438ae9004e0a6c00d8050804f11c400a846108560534032847f0d1217c40c6856f1226023200dc015029a001c138800308e21184215801700ca11fc34485f1003e0b8400d4007802a0584215801f029a04bc03284e3000e01342aa8b0d132e1b0403d85f105ea1674161818c800f00540a6806509c6005c0978329085611841a18915000e0634161825f007a00fc0134007802e001c00fc02d002a005c00f802f00da0cd404580550552212c40a807d100901b6039802f803e00bc00b81d704aa2d2c15e8355011611cc00a8461085613a423f86890be2166c2b4856b06ee02ac23b88870cdd00be239801f002a1184215816708fe1a1c574802f00a3053400b8161009a201c5868af7025e03ac2a88292805f00542308167002e00540b0821d100d007e00f806d002e096400a8461085600bc2ee837905ca0142017c01700da0964045801f002a1fcc4258335102a01f4402802f16260b940ce830b02fe143c571407d9072138c215846106520b0c12f803d108200fe234843107be00fc2a8859d0d5e1ad431f86730cee0a0423f80c9029e10dc1c183f6807f11a41fc803f07e9007e0368017011610ac00a846101ce204400f883480db01cc00a842b00d901ce00a814d01e901b62308161103e02143f2401f88ba10ac0b34015802e005412c833500da1e9c00a8017066a096400f806d80de02540a98097006b030406b80250151007e039801f002e0054045803500fa01b43d887bb04a62fb2036c07d08ba00d412f82c3012201b400f87a8812301cc3cb407d802e005404587b900fa00d400f825f05861f0c22f806d8aaa2fb45d986bb0d820324322862b0be20d3412384e5031e263c0e682a1083e01b45e3407d80e61eca01ac073002e007c00a808b0f521e643cd80e3006901ce00f8017002a022c19a81b70551007e00b801517620964015808b0f561e6c0ae809102cd005600b8b35002a1e7200dc47b067603c427281b900f9005600a801b0f4622f448a8065002a006c00f80730f2e1e8c1678271031a0b9c0d0818f09ca13cc5324073815a005200fc7a308ba005c3cc800306fa01cc0c687a904a20b141a383251795006e0328015002e24545e8879708f611c422e815508fe1a2c34485f30be204d416c84e50a3a166c2b4856f0bb20d6c3cd40158f3a245403287ab0286005400f879703ba006a00fc01f012310ac3cf401f802e0d2c22e847f014a1a143d48ae7043a17242b6818c802b005c0128065122a1e6419d80150f46000c20c825503ae024400f825100ea0e7c016812709e6011200ac1430f56117400b815508fe029434287a915ce05a41cc80150f2d02b65e88016814b118c06740a1866603ba039c5a300e5024e18f80d28123024c088408f866e2872045c335030101a613880f8806b09c40174025811e0292010c11300d1005e0168017006a00945f280a1012200843e687950fba1f543ed8365075a1b0436186c50be217cc33b842b0aaa11fc04589168143005c01a802517ca02443ca87dd0faa1f7c3ed836508e61b1433b848a802f00b4012846901f600d43ef842b08e6009423480fb067200d45f280910fbe1f6c0b380168123118422e87ac802f005c3e78ad50f950146402884d0aaa1a04023c4e905a61b2a01ec42b08e22f74092403580a20284193802517ca008405687a708c205e401e87ef047e011c16980351092155434086c10d86190431a8283029e04a201ac7ef06ae0ce42ed82ab1022199c01a403d82f2095c01588490aaa1a0416986c10c8200f440882e3012203f2056c0a1004a0934068804781420094010816b03060e4c0c286111356002c0238485086200b41d182d30132030c1b880448123095c07640518122014442480a1004a2f943d381451096036c3f7835103a202b441a40db81220144050802504ae212c42485dd11ee0a9440840918202036c02880a1004a00842ee810701ca0dac048410787261844176810b06d605b2080c02504ae014401085dd01ca03b605580ec81cb23e405040db80a2) (ReplayFast.packedGroup 6 0x352006c01b004603ac02380bf02760034031809b00cd000610b8011003600041b8804709e6019404d851702b500062798065042e000401881a100ca025c272803714c900c610b809f021a025c0188a13143e00de0c7808c8063043404f809709ca288a000c02300220ccc00d80a105be0d4c06f8031006e000415a805b160a10cc02c40018046004400d833305be037c01b80570412011c26f8000806f004401182df008e01e42ee84790af603c2018c26501ee1854597402d885e00b2012c35b004900be00d811a800b0c1c00240118036096a007c003011e0b742728bd10032091c007808d031e13cc0178030801f0b7c0508a808003023c02a80650056005c341801100420ccc36186350a0e003c16f82650032079c0bb82910142139400082dd15560c6c27d88928023005c008802a803f027402a833108ce023402880210d02007c35d4031821a027c510401f8ada0d3c2d082c304be2b9c322801f0882171c15180190016073c5f8401186260192007c00f009e011c01e400f80622a6c1aa82571662017c02788f7001e0042018c03104ae173401b82af062d00460088794806f00c412b85cd010d00d601b80888063011c00b8031007200d402782e3001e16ac4624035807200c4171804f04ae0d642d2803b06da00d4007c065001e008201dc03900620b8c0278257033e2a6c03285ab001e0224126850715fe23a454e400f829a0c4c00740398072057c027801115361e5201cc5ab171a177201ac1d7006a05240ba838f009209ac0388232806f021428388008063095c1ac8b8d006100d61ac8bbc8067011c1b4402780362c52012c133056d006e011800304b205ba00ac251049a020a009c5dd00950046026831300f5002e12b801880132bac2c84005862a00141474007808e178a001c00b0026009400480110676009400a80130016001c023800303ae2f4409385df035600b40f280330131000e01280150016001c001801b005a009c01a84f30dd500d625580450067014c102402786762cec105401b8016009400a80130035009600580470bc6095400a800709e6282c558802d01c203642558442802b002c00380470bc613cc50581f1017e2ac401f8a9900060d8401b89048027001c0128015000e009408183f100ee032a005c259066a001c1b9835706f2011c2ee4009878a01bc04a8341006a054a003c013004e002c02380091726018404580071786010a005c04717a203cc2ee800700210026013800b00260094023803300c2002419a807500ee0354325812d027200e41f180c680730fb4093839c8067075c055803304620d641734009804e002c009804709e6018404580070082177423d805d00120f140c44009857a011c505805d0012062401c800d018204f41eb841f0d4a15a42cd86af15d2005c02a806506ca00ea030c8eb0021010627980270016004c023808b000e12942ee836708f61764505805d008212e4016806107a20112030c061139227dc048806b048e063c034406b80d614140394061835a29bc1d483d114e50176505873b061e28bc0d689bc8087177423d86a4804f002c02382e50bc6009c02184f302d9010e01382e50016011c2f1802501aa04b42798a0b00c2017454c83e702fe0334001402785ca0b840058013004a0fec00d80d5025a123c33280610156136c224401b89e6011c2f1802717a2006c2c08ad913fa071c5504027808e178c0018a0b1531002e023802304aa096417085e3004e04e402183fb0332066c00584f3090a0e54051404384b2008c08782e1004e04dc12a8042804f096401182e1021e0954013812b0fa6010e02385e3047a02f405b84f31416282450d8a791422053c048807f009a01f40368325044217a2013c023017e246a009c025004e04b409880ff014e02940098b3b09e60162009c047025a0fc407f81030162004c0828043041e12dc1f0833505cd004e19d801302fa17ec14340a7804a009c1f8812d020a011c011825504b205f40d085e309e6061a013c027004a10c409e80a7073e03a2053c4310609016602c802c814b0e7c1e981a2814702640164027804a01d406a864b0832008c05d83e500ee01d45f580c70602009c10840158862005202fc047002d000e001805e8047000c011409f800607fa04ec0031181026e00184f4812f000c39740938006132a048c0030bf9023e001877a811b000c407408980062142042c00310e5020e001885280ff000c3de407d80061f0203dc0030f6d01ce001886680db000c3da406b800621a2034c00310ed014600188468023000c008881c804f02ec45c401180a2000c008802100aa21141908555161a1b0436386410bee009a028c003008e2114032802100a2000c02a8b0d0d8e17dc04987d9108e2f443f640658006210a02ac0030f49014602380510042015441f805506961e8c2338251013d015600182cf063e0d2c2b5839717761b343678ae90be221142aa85ad0a72165a028c0470042000c41d8003069601344548844809b000c3e240478006004201fc00305b20b4c438403d8006028a01dc003106500ae00187d8804f0b3c0bc803a8043000c3ff401f858602ba00dc0030dc5006600187ec802f000c42240078806000e0108003000e08f400f825904ae005c00c87770eda1dac0e8817911f60e9c3bf401980060084003801f04ae)) (q (ReplayFast.packedGroup 4 0x62005c0050002003c0324007800a2f44005800517a20d5402380010025001601584f300ca0004023809b0a2e00144738a94800b09340324003811e000c0238517013600140008033001a00160028007011d005643180078002011c003898b000600ac02a800300ca011c00a8085006a106c341401580aa000c279806500022802003c003000e13cc0328001001a239c54c40118002011c4c38026801700440008047001500460f6804700060004005c5df0016003600a80648017145c04d8a9c8013017c0a6808d0226119c0048051059a00044318119023a04545568021001e00ac341824d09ca1b0431585f102ca0732004c5c30b560534046811310c6007c2ee83331566076400c400597ca023a000c0230412006c11e80010016001443182e1008e005c01480650a0e282c004854300fe1aa40498146800b006c01182090002002c11e804700ca178c2798a0b15620b64410808300fe141c00440018046011c00d821700220ccc00082e501d60014279800d04ca0aac4bc889d10ea05c408f85dd0abe00741598172803b0994199801d0c0a00942e7891109fe0fa2006c2170022008c00082e501d613cc00d833301be237c00683df08622bd40b880b3017201dc06a831101021592006c01b0046037c075800d105a045c05980b9077e) (q (ReplayFast.packedGroup 2 0x4010400591d60012000c005018a005400184f300ca0004023800b000e004c243800d06ce003c02a84e50012289a007c00d0002011c00580130616001419d809502a60a24017400d80220012003c001090e001c3e9800d00060194000801905920232006c001008e002c009800709e601941b384e5176a) (ReplayFast.packedGroup 0 0x400280550006019402382d511ce00b44d480168003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19315 : (runProg 6 (evenMask 217) (s19315,get4 s19315 0) p19315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19315 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5243 u15 15) u79 79) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1133,Z6976,Z1133,Z1133⟩,Z2189,Z3373⟩,⟨⟨Z244,(R (R Z5809 u102 102) u112 112),Z244,Z244⟩,⟨Z1330,Z7637,Z1330,Z1330⟩,(R u49 Z2498 49),Z3741⟩,⟨⟨Z546,Z6270,Z546,Z546⟩,(R u93 Z1485 93),Z2731,(R (R Z4208 u15 15) u79 79)⟩,⟨⟨Z929,(R Z6568 u64 64),Z929,Z929⟩,(R u49 (R u1 Z1675 1) 49),(R Z3048 u124 124),(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨Z35,(R (R Z5266 u15 15) u79 79),Z35,Z35⟩,⟨Z1167,Z7337,Z1167,Z1167⟩,Z2247,Z3493⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),Z5990,(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1381,(R Z7687 u64 64),Z1381,Z1381⟩,(R u113 Z2521 113),Z3828⟩,⟨⟨Z574,Z6402,Z574,Z574⟩,(R u29 Z1502 29),(R Z2810 u39 39),(R (R (R Z4240 u15 15) u79 79) u120 120)⟩,⟨⟨Z988,Z6666,Z988,Z988⟩,(R u103 Z1810 103),(R u45 (R u29 Z3121 29) 45),(R (R (R Z5064 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5302 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,Z7517,Z1203,Z1203⟩,(R u109 Z2314 109),Z3566⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z6046,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1416,Z7761,Z1416,Z1416⟩,Z2575,Z3876⟩,⟨⟨(R Z616 u80 80),Z6458,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u93 Z1534 93),(R (R Z2865 u40 40) u64 64),(R Z4356 u120 120)⟩,⟨⟨(R u20 Z1005 20),Z6803,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1943,Z3209,(R (R Z5160 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5527 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1261 29),Z7576,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u45 Z2333 45),Z3633⟩,⟨⟨Z496,Z6156,Z496,Z496⟩,Z1442,(R u113 Z2617 113),(R (R Z4124 u15 15) u79 79)⟩,⟨⟨(R u16 Z793 16),Z6508,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u16 Z1623 16),(R u106 Z2989 106),(R Z4716 u120 120)⟩,⟨⟨Z1095,Z6833,Z1095,Z1095⟩,(R u109 (R u106 Z2115 106) 109),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R Z5222 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5248 u15 15) u79 79) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,(R Z7026 u64 64),Z1140,Z1140⟩,Z2209,Z3382⟩,⟨⟨(R Z269 u8 8),Z5958,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1347,Z7643,Z1347,Z1347⟩,(R u113 Z2508 113),Z3760⟩,⟨⟨(R Z559 u79 79),Z6352,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u93 Z1489 93),Z2750,(R (R (R Z4214 u15 15) u79 79) u100 100)⟩,⟨⟨(R Z933 u84 84),Z6580,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u113 (R u65 Z1701 65) 113),(R u60 Z3055 60),(R Z4987 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5272 u15 15) u79 79) u100 100) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1179,Z7390,Z1179,Z1179⟩,(R u60 Z2252 60),Z3506⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z6006,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1391,Z7712,Z1391,Z1391⟩,(R u49 Z2531 49),Z3832⟩,⟨⟨Z585,Z6412,Z585,Z585⟩,(R u29 Z1506 29),(R u103 Z2830 103),(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R u20 Z993 20),Z6682,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1822,(R u109 (R u93 Z3151 93) 109),(R (R Z5071 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5308 u15 15) u79 79) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1210,Z7546,Z1210,Z1210⟩,(R u109 Z2318 109),Z3575⟩,⟨⟨Z459,Z6068,Z459,Z459⟩,⟨(R u20 Z1421 20),Z7789,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u49 Z2587 49),Z3880⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6470,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u29 Z1555 29),(R u113 Z2933 113),Z4374⟩,⟨⟨(R u20 Z1009 20),Z6812,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R Z1948 u40 40),(R Z3234 u64 64),(R Z5188 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5577 u112 112) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z7586,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 (R u106 Z2361 106) 109),Z3642⟩,⟨⟨(R u106 Z500 106),Z6194,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1462 u124 124),(R u60 (R u20 Z2648 20) 60),(R Z4156 u102 102)⟩,⟨⟨(R u16 (R (R Z802 u8 8) u15 15) 16),Z6524,(R u16 (R (R Z802 u8 8) u15 15) 16),(R u16 (R (R Z802 u8 8) u15 15) 16)⟩,Z1641,Z2999,(R Z4917 u120 120)⟩,⟨⟨Z1111,Z6841,Z1111,Z1111⟩,(R u106 Z2165 106),Z3320,(R (R (R Z5226 u15 15) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5254 u15 15) u79 79) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1145,(R Z7162 u64 64),Z1145,Z1145⟩,Z2224,Z3417⟩,⟨⟨(R u72 Z284 72),Z5968,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1355,Z7654,Z1355,Z1355⟩,(R u113 Z2512 113),Z3764⟩,⟨⟨(R Z564 u79 79),Z6362,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u93 Z1493 93),(R (R Z2781 u102 102) u120 120),(R (R Z4231 u15 15) u79 79)⟩,⟨⟨(R u20 Z944 20),Z6632,(R u20 Z944 20),(R u20 Z944 20)⟩,Z1735,(R u60 Z3066 60),(R Z5015 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5279 u15 15) u79 79) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1195,Z7498,Z1195,Z1195⟩,(R u106 Z2272 106),Z3528⟩,⟨⟨(R u72 Z380 72),Z6014,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1401,(R Z7722 u64 64),Z1401,Z1401⟩,(R u113 Z2551 113),Z3860⟩,⟨⟨Z601,Z6426,Z601,Z601⟩,(R u29 Z1510 29),(R Z2835 u120 120),Z4316⟩,⟨⟨(R u20 Z997 20),Z6696,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1832,(R Z3182 u64 64),Z5103⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5438 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1219 20),Z7559,(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u109 Z2323 109),Z3613⟩,⟨⟨Z476,Z6086,Z476,Z476⟩,⟨(R u20 Z1427 20),(R Z7836 u64 64),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u113 Z2603 113),Z3884⟩,⟨⟨Z696,Z6480,Z696,Z696⟩,(R u29 Z1568 29),Z2946,Z4468⟩,⟨⟨(R u29 Z1044 29),Z6818,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u104 (R u103 Z2009 103) 104),Z3245,(R (R Z5211 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5603 u112 112),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1307,Z7598,Z1307,Z1307⟩,(R u45 Z2383 45),Z3651⟩,⟨⟨Z506,Z6212,Z506,Z506⟩,(R u29 Z1468 29),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z4196 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6544,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1650,Z3018,(R (R Z4925 u15 15) u79 79)⟩,⟨⟨Z1118,Z6850,Z1118,Z1118⟩,(R u106 Z2178 106),Z3333,(R (R Z5233 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5259 u15 15) u79 79) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,Z7272,Z1154,Z1154⟩,Z2239,Z3452⟩,⟨⟨(R Z298 u102 102),Z5982,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1359,(R Z7677 u64 64),Z1359,Z1359⟩,(R u113 Z2516 113),Z3820⟩,⟨⟨(R u16 Z570 16),Z6380,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u93 Z1497 93),(R Z2785 u102 102),(R (R (R Z4236 u15 15) u79 79) u112 112)⟩,⟨⟨(R Z983 u84 84),Z6656,(R Z983 u84 84),(R Z983 u84 84)⟩,(R Z1787 u39 39),(R (R u60 Z3075 60) u64 64),(R (R Z5060 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5284 u15 15) u79 79) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1199,Z7506,Z1199,Z1199⟩,(R u45 Z2304 45),Z3536⟩,⟨⟨(R u72 Z391 72),Z6022,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1409,Z7735,Z1409,Z1409⟩,(R u113 Z2555 113),Z3868⟩,⟨⟨Z611,(R Z6447 u64 64),Z611,Z611⟩,(R u93 Z1530 93),Z2853,(R Z4330 u100 100)⟩,⟨⟨(R u20 Z1001 20),Z6794,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1871,Z3198,(R Z5129 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5477 u102 102) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u72 Z1241 72),(R Z7566 u64 64),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u109 Z2328 109),Z3617⟩,⟨⟨Z488,Z6136,Z488,Z488⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z7842 u64 64),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u113 Z2613 113),(R (R Z4055 u15 15) u79 79)⟩,⟨⟨(R Z721 u80 80),Z6496,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u93 Z1590 93),(R Z2971 u42 42),(R Z4615 u102 102)⟩,⟨⟨(R u93 Z1076 93),Z6826,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u103 Z2015 103),Z3263,(R (R (R Z5217 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z5700 u112 112),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1322,(R Z7622 u64 64),Z1322,Z1322⟩,(R u109 Z2420 109),Z3716⟩,⟨⟨Z536,Z6242,Z536,Z536⟩,(R u29 Z1474 29),(R u113 Z2708 113),(R (R Z4202 u15 15) u79 79)⟩,⟨⟨(R u20 Z894 20),Z6554,(R u20 Z894 20),(R u20 Z894 20)⟩,(R Z1657 u80 80),Z3043,(R (R Z4931 u15 15) u79 79)⟩,⟨⟨Z1122,(R Z6873 u64 64),Z1122,Z1122⟩,(R u106 Z2185 106),Z3351,(R (R (R Z5237 u15 15) u79 79) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5245 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1134,Z6979,Z1134,Z1134⟩,Z2197,Z3375⟩,⟨⟨Z247,(R Z5856 u112 112),Z247,Z247⟩,⟨Z1333,Z7639,Z1333,Z1333⟩,(R u49 Z2505 49),Z3756⟩,⟨⟨Z547,Z6272,Z547,Z547⟩,(R u93 Z1486 93),Z2734,(R (R Z4210 u15 15) u79 79)⟩,⟨⟨(R Z930 u84 84),Z6574,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u49 (R u1 Z1678 1) 49),(R Z3049 u124 124),(R Z4962 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5267 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1170,Z7347,Z1170,Z1170⟩,(R u60 Z2248 60),Z3495⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z5994,(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1382,Z7688,Z1382,Z1382⟩,(R u49 Z2525 49),Z3829⟩,⟨⟨(R u16 Z576 16),Z6404,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u29 Z1503 29),(R u103 Z2827 103),(R (R Z4246 u15 15) u79 79)⟩,⟨⟨(R u20 Z990 20),Z6668,(R u20 Z990 20),(R u20 Z990 20)⟩,(R Z1815 u100 100),(R u109 (R u93 Z3141 93) 109),(R (R Z5067 u15 15) u79 79)⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z5303 u15 15) u79 79) u112 112) u120 120),Z87,Z87⟩,⟨Z1205,(R Z7521 u64 64),Z1205,Z1205⟩,(R u109 Z2315 109),Z3569⟩,⟨⟨Z406,Z6050,Z406,Z406⟩,⟨(R u60 Z1417 60),(R Z7762 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2578 49),Z3877⟩,⟨⟨(R Z617 u80 80),Z6460,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 Z1535 93),(R (R Z2866 u40 40) u64 64),Z4362⟩,⟨⟨(R u20 Z1006 20),(R Z6805 u64 64),(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R Z1945 u40 40),Z3211,(R Z5163 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5528 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1267 29),(R Z7577 u64 64),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 Z2337 45),Z3635⟩,⟨⟨Z497,Z6164,Z497,Z497⟩,Z1445,(R u60 Z2645 60),Z4132⟩,⟨⟨(R u16 Z796 16),Z6510,(R u16 Z796 16),(R u16 Z796 16)⟩,(R Z1628 u64 64),(R u106 Z2991 106),(R Z4720 u120 120)⟩,⟨⟨Z1101,Z6834,Z1101,Z1101⟩,(R u109 (R u106 Z2116 106) 109),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R Z5223 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5249 u15 15) u79 79) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,Z7029,Z1142,Z1142⟩,Z2210,Z3384⟩,⟨⟨(R Z270 u8 8),Z5960,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1348,Z7645,Z1348,Z1348⟩,(R u113 Z2509 113),Z3761⟩,⟨⟨(R Z560 u79 79),Z6354,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u93 Z1490 93),Z2754,(R (R (R Z4216 u15 15) u79 79) u100 100)⟩,⟨⟨Z934,Z6582,Z934,Z934⟩,(R u113 (R u65 Z1704 65) 113),(R u60 Z3060 60),(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5273 u15 15) u79 79) u100 100) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1180,Z7489,Z1180,Z1180⟩,(R u60 Z2259 60),Z3510⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z6008,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1392,Z7718,Z1392,Z1392⟩,(R u49 Z2532 49),Z3847⟩,⟨⟨Z594,Z6414,Z594,Z594⟩,(R u29 Z1507 29),Z2831,(R (R Z4251 u15 15) u79 79)⟩,⟨⟨(R u20 Z994 20),Z6684,(R u20 Z994 20),(R u20 Z994 20)⟩,Z1826,Z3158,(R (R Z5072 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5309 u15 15) u79 79) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1212 20),(R Z7551 u64 64),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u109 Z2320 109),Z3589⟩,⟨⟨Z462,Z6078,Z462,Z462⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z7790 u64 64),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u49 Z2589 49),Z3881⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6472,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u29 Z1557 29),(R u113 Z2934 113),Z4424⟩,⟨⟨(R u20 Z1011 20),Z6813,(R u20 Z1011 20),(R u20 Z1011 20)⟩,Z1949,(R Z3235 u64 64),(R (R Z5208 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,(R Z5579 u112 112),Z139,Z139⟩,⟨(R u93 Z1292 93),(R Z7587 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 (R u106 Z2362 106) 109),Z3644⟩,⟨⟨(R u106 Z501 106),Z6198,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1463 u84 84) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z4176 u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1643,(R u60 Z3005 60),(R (R Z4922 u15 15) u79 79)⟩,⟨⟨Z1114,Z6842,Z1114,Z1114⟩,(R u106 Z2174 106),Z3323,(R (R Z5229 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5256 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z7165,Z1146,Z1146⟩,Z2236,Z3422⟩,⟨⟨(R u72 Z285 72),Z5974,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1356,Z7667,Z1356,Z1356⟩,(R u113 Z2513 113),Z3767⟩,⟨⟨Z565,Z6366,Z565,Z565⟩,(R u93 Z1494 93),(R Z2782 u120 120),(R (R Z4232 u15 15) u79 79)⟩,⟨⟨(R u20 Z945 20),Z6640,(R u20 Z945 20),(R u20 Z945 20)⟩,(R Z1736 u42 42),(R u60 Z3072 60),(R (R Z5017 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5280 u15 15) u79 79) u102 102) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1196,(R Z7500 u64 64),Z1196,Z1196⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3530⟩,⟨⟨(R u72 Z385 72),Z6016,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1406,Z7725,Z1406,Z1406⟩,(R u113 Z2552 113),Z3861⟩,⟨⟨Z605,Z6428,Z605,Z605⟩,(R u93 Z1527 93),Z2841,Z4318⟩,⟨⟨(R u20 Z998 20),(R Z6708 u64 64),(R u20 Z998 20),(R u20 Z998 20)⟩,Z1833,Z3183,(R Z5106 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5459 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1229,(R Z7560 u64 64),Z1229,Z1229⟩,(R u109 Z2324 109),Z3614⟩,⟨⟨(R Z483 u42 42),Z6114,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z7839 u64 64),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u113 Z2604 113),Z3885⟩,⟨⟨(R Z718 u80 80),Z6486,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u93 Z1580 93),(R u60 Z2950 60),(R Z4500 u120 120)⟩,⟨⟨(R u29 Z1050 29),Z6819,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u104 (R u103 Z2010 103) 104),Z3259,(R (R (R Z5212 u15 15) u79 79) u100 100)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5645 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1309,Z7599,Z1309,Z1309⟩,(R u45 Z2385 45),Z3672⟩,⟨⟨Z512,Z6214,Z512,Z512⟩,(R u29 Z1469 29),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R Z4198 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6546,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1653 u80 80),Z3037,(R (R Z4926 u15 15) u79 79)⟩,⟨⟨Z1119,(R Z6855 u64 64),Z1119,Z1119⟩,(R u106 Z2182 106),Z3335,(R (R Z5234 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5262 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1155,(R Z7282 u64 64),Z1155,Z1155⟩,Z2240,Z3455⟩,⟨⟨Z300,Z5984,Z300,Z300⟩,⟨Z1360,Z7680,Z1360,Z1360⟩,(R u113 Z2517 113),Z3823⟩,⟨⟨(R u16 Z571 16),Z6382,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u93 Z1498 93),(R (R Z2786 u102 102) u120 120),(R (R (R Z4237 u15 15) u79 79) u120 120)⟩,⟨⟨(R Z984 u84 84),Z6658,(R Z984 u84 84),(R Z984 u84 84)⟩,(R Z1788 u39 39),(R (R u60 Z3077 60) u64 64),(R (R Z5061 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5298 u15 15) u79 79) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,Z7509,Z1200,Z1200⟩,(R u45 Z2305 45),Z3540⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z6024,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1412,(R Z7740 u64 64),Z1412,Z1412⟩,(R u113 Z2556 113),Z3873⟩,⟨⟨(R Z612 u80 80),Z6450,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u93 Z1531 93),(R (R Z2861 u40 40) u64 64),(R Z4334 u102 102)⟩,⟨⟨(R u20 Z1002 20),Z6795,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u45 Z1880 45),Z3206,Z5136⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5499 u112 112) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z7567,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,Z2329,Z3619⟩,⟨⟨(R u106 Z489 106),Z6146,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u60 Z1432 60),Z7844,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2614 113),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z722,Z6498,Z722,Z722⟩,(R u93 Z1592 93),(R u106 Z2978 106),(R Z4616 u102 102)⟩,⟨⟨(R u93 Z1077 93),(R Z6828 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u103 Z2022 103),Z3294,(R (R (R Z5218 u15 15) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5701 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z7625,Z1327,Z1327⟩,(R u109 (R u103 Z2422 103) 109),Z3735⟩,⟨⟨(R Z537 u15 15),Z6246,(R Z537 u15 15),(R Z537 u15 15)⟩,(R u29 Z1477 29),(R u113 Z2714 113),(R (R Z4203 u15 15) u79 79)⟩,⟨⟨Z908,Z6556,Z908,Z908⟩,(R Z1658 u80 80),Z3044,(R (R (R Z4932 u15 15) u79 79) u112 112)⟩,⟨⟨Z1128,Z6876,Z1128,Z1128⟩,(R u106 Z2186 106),Z3352,(R (R (R Z5238 u15 15) u79 79) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5246 u15 15) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1138,Z7016,Z1138,Z1138⟩,Z2198,Z3376⟩,⟨⟨Z267,(R (R Z5864 u112 112) u120 120),Z267,Z267⟩,⟨Z1335,Z7641,Z1335,Z1335⟩,(R u113 Z2506 113),Z3758⟩,⟨⟨Z548,Z6274,Z548,Z548⟩,(R u93 Z1487 93),Z2748,(R (R Z4211 u15 15) u79 79)⟩,⟨⟨(R Z931 u84 84),Z6576,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u49 (R u1 Z1679 1) 49),(R Z3050 u124 124),(R Z4974 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5268 u15 15) u79 79) u100 100) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1172,Z7377,Z1172,Z1172⟩,Z2249,Z3500⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z6002,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1383,Z7691,Z1383,Z1383⟩,(R u49 Z2528 49),Z3830⟩,⟨⟨Z580,Z6406,Z580,Z580⟩,(R u29 Z1504 29),Z2828,(R (R Z4247 u15 15) u79 79)⟩,⟨⟨(R u20 Z991 20),(R Z6672 u64 64),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1820,(R u109 (R u93 Z3147 93) 109),(R (R (R Z5068 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5305 u15 15) u79 79) u112 112),Z88,Z88⟩,⟨(R u20 Z1206 20),Z7524,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 Z2316 109),Z3572⟩,⟨⟨(R u1 Z408 1),Z6054,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1418 20),Z7776,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u49 Z2579 49),Z3878⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6466,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1536 93),(R u49 Z2895 49),Z4364⟩,⟨⟨(R u20 Z1007 20),Z6806,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R Z1946 u40 40),(R Z3232 u64 64),(R (R Z5183 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5537 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z7582,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2338 45),Z3637⟩,⟨⟨(R u106 Z498 106),Z6186,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1451,(R u60 (R u20 Z2646 20) 60),Z4136⟩,⟨⟨(R u16 (R (R Z798 u8 8) u15 15) 16),Z6512,(R u16 (R (R Z798 u8 8) u15 15) 16),(R u16 (R (R Z798 u8 8) u15 15) 16)⟩,Z1637,(R u106 Z2992 106),(R (R Z4904 u15 15) u79 79)⟩,⟨⟨Z1107,(R Z6838 u64 64),Z1107,Z1107⟩,(R u109 Z2122 109),Z3317,(R (R Z5224 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5252 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,Z7093,Z1143,Z1143⟩,Z2212,Z3385⟩,⟨⟨(R u72 Z275 72),Z5962,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1349,Z7646,Z1349,Z1349⟩,(R u113 Z2510 113),Z3762⟩,⟨⟨(R Z561 u79 79),Z6356,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u93 Z1491 93),Z2769,(R (R (R Z4219 u15 15) u79 79) u102 102)⟩,⟨⟨Z936,(R Z6600 u64 64),Z936,Z936⟩,(R u113 (R u65 Z1705 65) 113),(R u60 Z3061 60),(R Z4998 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5275 u15 15) u79 79) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,Z7490,Z1181,Z1181⟩,(R u60 Z2261 60),Z3512⟩,⟨⟨(R u103 Z342 103),Z6010,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1394,Z7719,Z1394,Z1394⟩,(R u113 Z2549 113),Z3854⟩,⟨⟨Z599,Z6416,Z599,Z599⟩,(R u29 Z1508 29),(R u103 Z2832 103),(R (R Z4252 u15 15) u79 79)⟩,⟨⟨(R u20 Z995 20),(R Z6688 u64 64),(R u20 Z995 20),(R u20 Z995 20)⟩,Z1827,(R Z3180 u64 64),(R Z5093 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5312 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1214 20),Z7552,(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R u109 Z2321 109),Z3591⟩,⟨⟨Z465,Z6080,Z465,Z465⟩,⟨(R u60 Z1423 60),Z7825,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u49 Z2591 49),Z3882⟩,⟨⟨Z671,Z6473,Z671,Z671⟩,(R u29 Z1564 29),(R u113 Z2939 113),(R Z4454 u120 120)⟩,⟨⟨(R u20 Z1014 20),Z6815,(R u20 Z1014 20),(R u20 Z1014 20)⟩,(R Z1950 u40 40),Z3242,(R (R Z5209 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,(R Z5580 u112 112),Z141,Z141⟩,⟨(R u93 Z1293 93),Z7590,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2365 109),Z3645⟩,⟨⟨(R u106 Z503 106),Z6200,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1464 u84 84) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z4194 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1645,(R u60 Z3006 60),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z1116,(R Z6847 u64 64),Z1116,Z1116⟩,(R u106 Z2176 106),Z3327,(R (R (R Z5230 u15 15) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5257 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1147,Z7232,Z1147,Z1147⟩,Z2237,Z3427⟩,⟨⟨(R u72 Z287 72),Z5978,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1357,Z7673,Z1357,Z1357⟩,(R u113 Z2514 113),Z3769⟩,⟨⟨(R u16 Z566 16),Z6374,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u93 Z1495 93),(R (R Z2783 u102 102) u120 120),(R (R (R Z4234 u15 15) u79 79) u112 112)⟩,⟨⟨Z962,Z6648,Z962,Z962⟩,(R (R Z1761 u100 100) u102 102),(R (R u60 Z3073 60) u64 64),(R (R Z5058 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5281 u15 15) u79 79) u102 102) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1197,Z7501,Z1197,Z1197⟩,(R u45 Z2299 45),Z3531⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z6018,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1407,(R Z7726 u64 64),Z1407,Z1407⟩,(R u113 Z2553 113),Z3863⟩,⟨⟨Z606,Z6430,Z606,Z606⟩,(R u93 Z1528 93),Z2844,Z4320⟩,⟨⟨(R u20 Z999 20),(R Z6712 u64 64),(R u20 Z999 20),(R u20 Z999 20)⟩,Z1834,Z3195,(R Z5110 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5464 u100 100) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u72 Z1230 72),(R Z7563 u64 64),(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u109 Z2325 109),Z3615⟩,⟨⟨(R Z485 u42 42),Z6124,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u60 Z1429 60),Z7840,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2605 113),Z3886⟩,⟨⟨(R Z719 u80 80),(R Z6492 u64 64),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u93 Z1581 93),(R u60 Z2959 60),(R (R Z4603 u102 102) u112 112)⟩,⟨⟨(R u29 Z1051 29),Z6820,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u104 (R u103 Z2011 103) 104),Z3260,(R (R (R Z5213 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5693 u112 112),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1311,Z7612,Z1311,Z1311⟩,(R u45 Z2394 45),Z3675⟩,⟨⟨Z522,Z6218,Z522,Z522⟩,(R u29 Z1470 29),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R Z4199 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6548,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1655 u80 80),Z3038,(R (R (R Z4927 u15 15) u79 79) u100 100)⟩,⟨⟨Z1120,Z6863,Z1120,Z1120⟩,(R u106 Z2183 106),Z3337,(R (R Z5235 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5263 u15 15) u79 79) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,Z7285,Z1158,Z1158⟩,Z2241,Z3456⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z5986,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1369,(R Z7681 u64 64),Z1369,Z1369⟩,(R u113 Z2518 113),Z3826⟩,⟨⟨(R u16 Z572 16),Z6386,(R u16 Z572 16),(R u16 Z572 16)⟩,(R u93 Z1499 93),Z2787,(R (R (R Z4238 u15 15) u79 79) u120 120)⟩,⟨⟨(R Z985 u84 84),Z6660,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1789,(R (R u60 Z3078 60) u64 64),(R (R Z5062 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5299 u15 15) u79 79) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,(R Z7511 u64 64),Z1201,Z1201⟩,(R u45 Z2306 45),Z3563⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R Z6026 u64 64),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1413,Z7748,Z1413,Z1413⟩,(R u113 Z2557 113),Z3874⟩,⟨⟨(R Z613 u80 80),Z6454,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u93 Z1532 93),(R Z2862 u64 64),(R Z4336 u102 102)⟩,⟨⟨(R u20 Z1003 20),Z6800,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u109 (R u103 Z1911 103) 109),Z3207,(R Z5143 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5501 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,Z7572,Z1254,Z1254⟩,(R u45 Z2331 45),Z3620⟩,⟨⟨(R u106 Z492 106),Z6148,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z7846,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u113 Z2615 113),(R (R Z4122 u15 15) u79 79)⟩,⟨⟨(R u16 Z789 16),Z6500,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u93 Z1594 93),Z2979,(R Z4703 u112 112)⟩,⟨⟨(R u93 Z1082 93),Z6829,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u103 Z2029 103),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R Z5220 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5743 u112 112) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,(R Z7631 u64 64),Z1328,Z1328⟩,(R u16 Z2442 16),Z3738⟩,⟨⟨Z541,Z6254,Z541,Z541⟩,(R u29 Z1483 29),(R u113 Z2720 113),(R (R Z4206 u15 15) u79 79)⟩,⟨⟨Z926,Z6560,Z926,Z926⟩,Z1659,(R Z3046 u124 124),(R (R (R Z4933 u15 15) u79 79) u120 120)⟩,⟨⟨Z1131,(R Z6883 u64 64),Z1131,Z1131⟩,(R u106 Z2187 106),Z3359,(R (R Z5241 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5247 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1139,Z7022,Z1139,Z1139⟩,Z2199,Z3378⟩,⟨⟨(R Z268 u8 8),Z5954,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1344,(R Z7642 u64 64),Z1344,Z1344⟩,(R u113 Z2507 113),Z3759⟩,⟨⟨Z558,Z6350,Z558,Z558⟩,(R u93 Z1488 93),Z2749,(R (R Z4212 u15 15) u79 79)⟩,⟨⟨(R Z932 u84 84),Z6578,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u113 (R u65 Z1695 65) 113),(R u60 Z3054 60),(R Z4986 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5271 u15 15) u79 79) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1175,(R Z7387 u64 64),Z1175,Z1175⟩,(R u60 Z2250 60),Z3501⟩,⟨⟨(R u72 Z332 72),Z6004,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1388,Z7699,Z1388,Z1388⟩,(R u49 Z2530 49),Z3831⟩,⟨⟨Z581,Z6410,Z581,Z581⟩,(R u29 Z1505 29),(R u103 Z2829 103),(R (R Z4248 u15 15) u79 79)⟩,⟨⟨(R u20 Z992 20),Z6674,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1821,(R u109 (R u93 Z3150 93) 109),(R (R (R Z5069 u15 15) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5306 u15 15) u79 79) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1208 20),Z7532,(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u109 Z2317 109),Z3574⟩,⟨⟨Z455,Z6062,Z455,Z455⟩,⟨(R u60 Z1420 60),(R Z7786 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u49 Z2586 49),Z3879⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6468,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u29 Z1554 29),(R u113 Z2921 113),Z4368⟩,⟨⟨(R u20 Z1008 20),Z6807,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R Z1947 u40 40),(R Z3233 u64 64),(R Z5186 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5554 u102 102) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z7583,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2339 45),Z3641⟩,⟨⟨Z499,Z6190,Z499,Z499⟩,(R (R Z1461 u84 84) u124 124),(R u20 Z2647 20),Z4148⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),Z6518,(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,Z1639,(R Z2994 u124 124),Z4906⟩,⟨⟨Z1108,Z6839,Z1108,Z1108⟩,(R u109 Z2128 109),Z3319,(R (R (R Z5225 u15 15) u79 79) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1144,Z7152,Z1144,Z1144⟩,Z2223,Z3386⟩,⟨⟨(R u72 Z276 72),Z5966,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1354,Z7653,Z1354,Z1354⟩,(R u113 Z2511 113),Z3763⟩,⟨⟨(R Z563 u79 79),Z6358,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u93 Z1492 93),Z2778,(R (R (R Z4220 u15 15) u79 79) u102 102)⟩,⟨⟨(R u20 Z941 20),Z6630,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1712,(R u60 Z3062 60),(R Z5007 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5276 u15 15) u79 79) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z7495,Z1193,Z1193⟩,(R u60 Z2262 60),Z3527⟩,⟨⟨(R u103 Z345 103),Z6012,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1395,Z7721,Z1395,Z1395⟩,(R u113 Z2550 113),Z3859⟩,⟨⟨Z600,Z6424,Z600,Z600⟩,(R u29 Z1509 29),(R u103 Z2833 103),Z4314⟩,⟨⟨(R u20 Z996 20),Z6692,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1828,(R Z3181 u64 64),(R Z5097 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5427 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1216,(R Z7556 u64 64),Z1216,Z1216⟩,(R u109 Z2322 109),Z3596⟩,⟨⟨Z471,Z6082,Z471,Z471⟩,⟨(R u60 Z1426 60),Z7835,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2602 113),Z3883⟩,⟨⟨(R u16 Z682 16),Z6474,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u29 Z1566 29),Z2942,(R Z4456 u120 120)⟩,⟨⟨Z1042,(R Z6817 u64 64),Z1042,Z1042⟩,(R u104 (R u103 Z2006 103) 104),Z3243,(R (R Z5210 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u20 Z151 20),(R Z5593 u112 112),(R u20 Z151 20),(R u20 Z151 20)⟩,⟨Z1304,Z7591,Z1304,Z1304⟩,Z2382,Z3647⟩,⟨⟨(R u106 Z504 106),Z6210,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1465 u84 84) u124 124),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z4195 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6542,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1647,(R u60 Z3009 60),(R (R Z4924 u15 15) u79 79)⟩,⟨⟨Z1117,Z6849,Z1117,Z1117⟩,(R u106 Z2177 106),Z3331,(R (R (R Z5231 u15 15) u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,Z7234,Z1148,Z1148⟩,Z2238,Z3451⟩,⟨⟨Z290,Z5980,Z290,Z290⟩,⟨Z1358,Z7676,Z1358,Z1358⟩,(R u113 Z2515 113),Z3774⟩,⟨⟨Z567,Z6378,Z567,Z567⟩,(R u93 Z1496 93),(R (R Z2784 u102 102) u120 120),(R (R (R Z4235 u15 15) u79 79) u112 112)⟩,⟨⟨Z979,Z6654,Z979,Z979⟩,Z1765,(R (R u60 Z3074 60) u64 64),(R (R Z5059 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5283 u15 15) u79 79) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1198,Z7505,Z1198,Z1198⟩,(R u45 Z2303 45),Z3533⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z6020,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1408,Z7734,Z1408,Z1408⟩,(R u113 Z2554 113),Z3866⟩,⟨⟨Z607,Z6434,Z607,Z607⟩,(R u93 Z1529 93),Z2847,Z4324⟩,⟨⟨(R u20 Z1000 20),Z6793,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1838,Z3196,(R Z5122 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5476 u102 102) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u72 Z1235 72),(R Z7565 u64 64),(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u109 Z2326 109),Z3616⟩,⟨⟨Z486,Z6126,Z486,Z486⟩,⟨(R u20 Z1430 20),(R Z7841 u64 64),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u113 Z2612 113),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R Z720 u80 80),Z6494,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u93 Z1583 93),(R u60 Z2961 60),(R (R Z4608 u102 102) u120 120)⟩,⟨⟨(R u93 Z1070 93),Z6823,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u104 (R u103 Z2013 103) 104),Z3261,(R (R Z5216 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5698 u112 112) u120 120),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1315,Z7618,Z1315,Z1315⟩,(R u109 (R u103 Z2419 103) 109),Z3677⟩,⟨⟨(R Z534 u15 15),Z6238,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u29 Z1473 29),(R u49 Z2682 49),(R (R Z4200 u15 15) u79 79)⟩,⟨⟨Z883,Z6550,Z883,Z883⟩,(R Z1656 u80 80),Z3042,(R (R (R Z4928 u15 15) u79 79) u102 102)⟩,⟨⟨Z1121,Z6869,Z1121,Z1121⟩,(R u106 Z2184 106),Z3339,(R (R Z5236 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5264 u15 15) u79 79) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,Z7321,Z1161,Z1161⟩,Z2242,Z3472⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5988,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1380,(R Z7684 u64 64),Z1380,Z1380⟩,(R u113 Z2519 113),Z3827⟩,⟨⟨Z573,(R Z6400 u64 64),Z573,Z573⟩,(R u29 Z1501 29),Z2796,(R (R (R Z4239 u15 15) u79 79) u120 120)⟩,⟨⟨(R Z986 u84 84),Z6664,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u103 Z1809 103),(R u45 (R u29 Z3115 29) 45),(R (R (R Z5063 u15 15) u79 79) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5301 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1202 20),Z7516,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u45 Z2312 45),Z3564⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R Z6028 u64 64),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1414,(R Z7758 u64 64),Z1414,Z1414⟩,(R u113 Z2558 113),Z3875⟩,⟨⟨(R Z614 u80 80),Z6456,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u93 Z1533 93),(R (R Z2864 u40 40) u64 64),(R Z4354 u120 120)⟩,⟨⟨(R u20 Z1004 20),Z6801,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u109 (R u103 Z1912 103) 109),Z3208,(R Z5151 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5526,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),Z7575,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2332 45),Z3632⟩,⟨⟨(R u106 Z495 106),Z6150,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1440,(R u113 Z2616 113),(R (R Z4123 u15 15) u79 79)⟩,⟨⟨(R u16 Z790 16),Z6506,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1606,(R u106 Z2982 106),(R Z4714 u120 120)⟩,⟨⟨Z1091,Z6830,Z1091,Z1091⟩,(R u109 (R u106 Z2110 106) 109),(R (R Z3314 u112 112) u120 120),(R (R Z5221 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5807 u102 102) u112 112) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,(R Z7632 u64 64),Z1329,Z1329⟩,(R (R Z2456 u40 40) u64 64),Z3739⟩,⟨⟨Z542,Z6260,Z542,Z542⟩,(R u93 Z1484 93),(R u113 Z2726 113),(R (R Z4207 u15 15) u79 79)⟩,⟨⟨Z927,Z6564,Z927,Z927⟩,(R u49 (R u1 Z1669 1) 49),(R Z3047 u124 124),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨Z1132,Z6956,Z1132,Z1132⟩,(R u106 Z2188 106),Z3372,(R (R (R Z5242 u15 15) u79 79) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19315 ok19315)
