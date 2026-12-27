import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s16005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140754334040102) (lf 57349) (lf 57349)) (lf 8707709974640019669132) (lf 1585320401323032608) (lf 3408255)) (node (node (lf 9740205152082650513412) (lf 1062927584633028622) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1499191) (lf 16980484325) (lf 878307492667850806)) (node (node (lf 1220755) (lf 140753326932000) (lf 1220755) (lf 1220755)) (lf 8389107757) (lf 2072827) (lf 79171280338960)) (node (node (lf 6715398561535624495238) (lf 1153051259327840312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 57729796874311) (lf 3408175) (lf 1144013269855109172))) (node (node (node (lf 1597579) (lf 1130531062167699512) (lf 1597579) (lf 1597579)) (lf 7010555477762724118670) (lf 8929278100447367282850) (lf 107212048171024)) (node (node (lf 1155085) (lf 792724803948953622) (lf 1155085) (lf 1155085)) (lf 9076626847213796245654) (lf 7449976937) (lf 13086916680)) (node (node (lf 1237129) (lf 8560118002699601379364) (lf 1237129) (lf 1237129)) (lf 8523341879) (lf 14093884496544365527102) (lf 1134999473396383784)) (node (lf 97318121824421) (lf 6376005703) (lf 3473729) (lf 1144052852273938504))) (node (node (node (lf 13221568645) (lf 1108015258624950299) (lf 13221568645) (lf 13221568645)) (lf 864788446778294416) (lf 16443547813) (lf 107213658783784)) (node (node (lf 11745239183) (lf 891803990382395424) (lf 11745239183) (lf 11745239183)) (lf 106115288703145) (lf 1135041812513980596) (lf 756683908007133200)) (node (node (lf 14899724438) (lf 1107982276497424422) (lf 14899724438) (lf 14899724438)) (lf 1441187619047702560) (lf 3416479) (lf 1135001672419639340)) (node (lf 128104984289417) (lf 5839167571) (lf 3391829) (lf 1130533257969762312))) (node (node (node (lf 9597689991) (lf 1153012773199069192) (lf 9597689991) (lf 9597689991)) (lf 93091568025198314593337380) (lf 16040911015) (lf 864786796906020910)) (node (node (lf 114910844559503) (lf 891820483057057824) (lf 114910844559503) (lf 114910844559503)) (lf 1564861) (lf 2105591) (lf 6715425569931664982032)) (node (node (lf 99517413531813) (lf 1062963873080770640) (lf 99517413531813) (lf 99517413531813)) (lf 1630403) (lf 3211543) (lf 1135002771931168814)) (node (lf 59926403964965) (lf 137453853360330) (lf 3375473) (lf 138001057775648)))) (node (node (node (node (lf 155659) (lf 138002669371472) (lf 155659) (lf 155659)) (lf 61026049777679) (lf 1925349) (lf 3539327)) (node (node (lf 11342520455) (lf 9076861011850404134926) (lf 11342520455) (lf 11342520455)) (lf 65424767508503) (lf 909419) (lf 1135007172595253302)) (node (node (lf 47832446984211) (lf 140753998102560) (lf 47832446984211) (lf 47832446984211)) (lf 16980123837) (lf 2072701) (lf 1134986279256768528)) (node (node (lf 8486322024707295297670) (lf 9076861048134287851600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729796874249) (lf 3391797) (lf 1135007169977778230))) (node (node (node (lf 1089541) (lf 140754334187576) (lf 1089541) (lf 1089541)) (lf 106114751783085) (lf 7047258181) (lf 774711505823563816)) (node (node (lf 9731940491) (lf 140749300744214) (lf 9731940491) (lf 9731940491)) (lf 31339772813353) (lf 7986913395) (lf 13087014996)) (node (node (lf 1515669) (lf 8560226089090658467876) (lf 1515669) (lf 1515669)) (lf 1581247) (lf 9445881521099734106302) (lf 7084360466799689891884)) (node (lf 101716705222823) (lf 12322920488879407054862) (lf 3178821) (lf 138546787385430))) (node (node (node (lf 11074183301) (lf 1130538762775740532) (lf 11074183301) (lf 11074183301)) (lf 12148170899) (lf 7986815079) (lf 1144021519011135528)) (node (node (lf 1187857) (lf 108863462883360) (lf 1187857) (lf 1187857)) (lf 12416622761) (lf 13798700558169410289718) (lf 774698306516647952)) (node (node (lf 158336117121040) (lf 1153022670817132582) (lf 158336117121040) (lf 158336117121040)) (lf 141300197744817) (lf 3178761) (lf 810743596881182766)) (node (lf 8560118009301034123400) (lf 64327135043605) (lf 3318163) (lf 137998104789004))) (node (node (node (lf 10134610055) (lf 8560117987306438590472) (lf 10134610055) (lf 10134610055)) (lf 134702322573477) (lf 9076870068535266164902) (lf 107214061436974)) (node (node (lf 792713258540826760) (lf 140750642249760) (lf 792713258540826760) (lf 792713258540826760)) (lf 1564851) (lf 17248985321) (lf 810727104206766096)) (node (node (lf 8412526040113757855906) (lf 1108015262517346412) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 97926681115941660810297348) (lf 3178789) (lf 1144009971320143918)) (node (lf 11068532865973856059404) (lf 1826911) (lf 3342711) (lf 1130533259848810532)))) (node (node (node (node (lf 1204357) (lf 130853695766555) (lf 1204357) (lf 1204357)) (lf 97318524510351) (lf 1990887) (lf 783715955024183312)) (node (node (lf 756683911430455428) (lf 140747420729364) (lf 756683911430455428) (lf 756683911430455428)) (lf 105015777091751) (lf 909359) (lf 105564055715904)) (node (node (lf 12282159251) (lf 8560036937906308562980) (lf 12282159251) (lf 12282159251)) (lf 1548461) (lf 141304224653501) (lf 9372080975723843518480)) (node (node (lf 57727112241189) (lf 9076897092324469669996) (lf 57727112241189) (lf 57727112241189)) (lf 14027366541) (lf 3277113) (lf 105558888316992))) (node (node (node (lf 4630585349) (lf 1130537660042870852) (lf 4630585349) (lf 4630585349)) (lf 97318390276241) (lf 7852564517) (lf 810740302842593320)) (node (node (lf 1187981) (lf 891802890870751264) (lf 1187981) (lf 1187981)) (lf 1405158271937331240) (lf 16577880243) (lf 138549404860502)) (node (node (lf 12617678988) (lf 9076734923155465437220) (lf 12617678988) (lf 12617678988)) (lf 17114325175) (lf 17249067261) (lf 864785692092792876)) (node (lf 128104447402121) (lf 5436416017) (lf 3260743) (lf 1130480481410842632))) (node (node (node (lf 1006706695) (lf 6125057697579801018376) (lf 1006706695) (lf 1006706695)) (lf 31339638579237) (lf 7986798663) (lf 864785697394393132)) (node (node (lf 18143082815497) (lf 135251742343200) (lf 18143082815497) (lf 18143082815497)) (lf 1581241) (lf 17114783927) (lf 6641611572038928285712)) (node (node (lf 1351843) (lf 936849889374634040) (lf 1351843) (lf 1351843)) (lf 869299194305118384) (lf 3293449) (lf 819750795464851502)) (node (lf 11745468587) (lf 12618104422856248672278) (lf 3514795) (lf 1130494775867523092))) (node (node (node (lf 13355901063) (lf 9076861008551869251592) (lf 13355901063) (lf 13355901063)) (lf 134702591025317) (lf 15638241449) (lf 864790095440904244)) (node (node (lf 10134659219) (lf 1071965570347876384) (lf 10134659219) (lf 10134659219)) (lf 2056363) (lf 2007225) (lf 819734302790434832)) (node (node (lf 1368103) (lf 140753998577782) (lf 1368103) (lf 1368103)) (lf 15436669122) (lf 3211559) (lf 819754094670823476)) (node (lf 103915728511141) (lf 8523604055) (lf 3375485) (lf 138000521805862)))) (node (node (node (node (lf 1335431) (lf 138005219508342) (lf 1335431) (lf 1335431)) (lf 105015240155279) (lf 1925315) (lf 878307490117713936)) (node (node (lf 11476770955) (lf 891795194289324054) (lf 11476770955) (lf 11476770955)) (lf 135801968320663) (lf 131407344877742) (lf 1135012670153392192)) (node (node (lf 10134659209) (lf 1044931881579905060) (lf 10134659209) (lf 10134659209)) (lf 4362592311) (lf 1139548161054703804) (lf 864783493874843688)) (node (lf 31338833158153) (lf 129756332376204) (lf 3522875) (lf 1144019866924793920))) (node (node (node (lf 4630683653) (lf 1130537662458789992) (lf 4630683653) (lf 4630683653)) (lf 864788446912544936) (lf 16443613413) (lf 107213658587176)) (node (node (lf 3154255887) (lf 140748494503968) (lf 3154255887) (lf 3154255887)) (lf 12953526455) (lf 68727329169461) (lf 139648916504672)) (node (node (lf 12617678988) (lf 9076861023945032040484) (lf 12617678988) (lf 12617678988)) (lf 1581121) (lf 3195139) (lf 1144008871808499756)) (node (lf 128105521160357) (lf 6510223433) (lf 3408207) (lf 138000521560072))) (node (node (node (lf 2617368583) (lf 8781388844198808289288) (lf 2617368583) (lf 2617368583)) (lf 64325255864357) (lf 15638257863) (lf 1135001675037114412)) (node (node (lf 97316511015053) (lf 1062950674377408544) (lf 97316511015053) (lf 97316511015053)) (lf 516147) (lf 16577896681) (lf 783705505771405328)) (node (node (lf 29140078370853) (lf 891820490170613828) (lf 29140078370853) (lf 29140078370853)) (lf 1153027620096901296) (lf 3457297) (lf 864786792409727022)) (node (lf 15772016811) (lf 1827027) (lf 3260777) (lf 137999849668640))) (node (node (node (lf 40134926016521) (lf 7674584201973245181964) (lf 40134926016521) (lf 40134926016521)) (lf 6936804533563976614036) (lf 16040943787) (lf 107214464090164)) (node (node (lf 1220629) (lf 1107999865461932064) (lf 1220629) (lf 1220629)) (lf 4362575917) (lf 1908921) (lf 864770299064221712)) (node (node (lf 88859811120682653817520134) (lf 9002902921859335503928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 126457193447558) (lf 3391789) (lf 9298023803242437673012)) (node (lf 130304007577741) (lf 12986944728738600452128) (lf 3473789) (lf 1130533259983028262))))) (node (node (node (node (node (lf 155653) (lf 138001058758712) (lf 155653) (lf 155653)) (lf 1433647) (lf 942181) (lf 3441023)) (node (node (lf 9740205152083120300038) (lf 1107963581577822222) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 31339772796967) (lf 16980484269) (lf 107214598111286)) (node (node (lf 12147925139) (lf 1108016358136594464) (lf 12147925139) (lf 12147925139)) (lf 12953559221) (lf 2089211) (lf 1134986279256752144)) (node (node (lf 8486322024707362447522) (lf 1153052358839484472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 57729259986953) (lf 3457327) (lf 864791190456238134))) (node (node (node (lf 1335443) (lf 1130533261190987832) (lf 1335443) (lf 1335443)) (lf 8781505959783715651750) (lf 1876069) (lf 1134996725959720976)) (node (node (lf 9887652990688889487364) (lf 828759098526203926) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 9076653869361651826838) (lf 7449944145) (lf 13086933064)) (node (node (lf 1515671) (lf 1153022670682914852) (lf 1515671) (lf 1515671)) (lf 8523341871) (lf 115457101795695841518534718) (lf 1144006672785342504)) (node (lf 101716168335525) (lf 7449747527) (lf 3506497) (lf 6443155540))) (node (node (node (lf 10000375941) (lf 1108015258960576620) (lf 10000375941) (lf 10000375941)) (lf 1466419) (lf 15369543845) (lf 1134999476013858856)) (node (node (lf 11745222795) (lf 1107976775717404704) (lf 11745222795) (lf 11745222795)) (lf 12953526453) (lf 2023543) (lf 9371702673355143708688)) (node (node (lf 14899724430) (lf 140749300875302) (lf 14899724430) (lf 14899724430)) (lf 1441187619047669792) (lf 3449251) (lf 1144008871808598060)) (node (lf 6789194545579406164104) (lf 133055068520594) (lf 3424597) (lf 1130534357481406472))) (node (node (node (lf 10134560903) (lf 882802293115224072) (lf 10134560903) (lf 10134560903)) (lf 93091568025198314593337364) (lf 16577781959) (lf 878307492130979886)) (node (node (lf 97316510998665) (lf 936856480001851424) (lf 97316510998665) (lf 97316510998665)) (lf 1548467) (lf 17249001657) (lf 7084360451406527102992)) (node (node (lf 99517145063557) (lf 1071971072335528016) (lf 99517145063557) (lf 99517145063557)) (lf 1663171) (lf 3277079) (lf 1144009971320127534)) (node (lf 59926403915789) (lf 6510321749) (lf 3408241) (lf 129749620097051)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138004279984232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11142328850567594852390) (lf 1876163) (lf 10939531331)) (node (node (lf 9731907717) (lf 96766955618324) (lf 9731907717) (lf 9731907717)) (lf 65424633258023) (lf 909415) (lf 107215269199936)) (node (node (lf 1252030384766599174) (lf 792724804888477732) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 12685058221) (lf 14020088513050675347516) (lf 1143993478645727248)) (node (node (lf 1384489) (lf 9076861061328427384936) (lf 1384489) (lf 1384489)) (lf 614411) (lf 3424565) (lf 1144014369366736950))) (node (node (node (lf 872488965) (lf 1130512371275055172) (lf 872488965) (lf 872488965)) (lf 106114751783081) (lf 7047258149) (lf 878296496611885096)) (node (node (lf 1155211) (lf 9076861016248450646038) (lf 1155211) (lf 1155211)) (lf 35737953558569) (lf 16577896691) (lf 138551552344148)) (node (node (lf 1515657) (lf 8707800041680603316260) (lf 1515657) (lf 1515657)) (lf 17114341567) (lf 9445881521099733975230) (lf 810742497369554988)) (node (lf 97318121824393) (lf 12322920488879407022094) (lf 3195205) (lf 139646433230934))) (node (node (node (lf 13221666949) (lf 96766150311944) (lf 13221666949) (lf 13221666949)) (lf 12282388627) (lf 7047274567) (lf 783720904101576748)) (node (node (lf 9346855575561) (lf 129754184122400) (lf 9346855575561) (lf 9346855575561)) (lf 1515701) (lf 17114783987) (lf 774698307187736592)) (node (node (lf 1335331) (lf 7674737338654227218470) (lf 1335331) (lf 1335331)) (lf 106115557171377) (lf 3211529) (lf 9297969756748374245422)) (node (lf 8560118009301034107016) (lf 12544308438262509879316) (lf 3375457) (lf 138000521592844))) (node (node (node (lf 11208351879) (lf 9002839845076273135624) (lf 11208351879) (lf 11208351879)) (lf 134702322573461) (lf 1908841) (lf 1135002774548742190)) (node (node (lf 936828446616682632) (lf 936857579513495584) (lf 936828446616682632) (lf 936828446616682632)) (lf 1564843) (lf 2105589) (lf 9297969740255699828752)) (node (node (lf 8412490009117514285188) (lf 140753327489132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125357547602052) (lf 3195173) (lf 1135002771931267118)) (node (lf 11068532865973856010252) (lf 6510338135) (lf 3449251) (lf 1130534359360454692)))) (node (node (node (node (lf 1335429) (lf 138004682637422) (lf 1335429) (lf 1335429)) (lf 105015240155303) (lf 1892547) (lf 810737552788455440)) (node (node (lf 1006739467) (lf 7674584206371291693076) (lf 1006739467) (lf 1006739467)) (lf 101717107859607) (lf 8523735087) (lf 107215269314624)) (node (node (lf 1237127) (lf 1153012775078117412) (lf 1237127) (lf 1237127)) (lf 16980091053) (lf 1153060609606975724) (lf 810740298346299432)) (node (node (lf 31338833174537) (lf 1153056760375722092) (lf 31338833174537) (lf 31338833174537)) (lf 15906513037) (lf 3359035) (lf 1144019866924777536))) (node (node (node (lf 2483134469) (lf 1130538759554515012) (lf 2483134469) (lf 2483134469)) (lf 106114751766673) (lf 6778560549) (lf 819747502097350696)) (node (node (lf 1155205) (lf 936838887815544864) (lf 1155205) (lf 1155205)) (lf 1405158271937314856) (lf 2007157) (lf 139651063988310)) (node (node (lf 1212556) (lf 1153035864822644772) (lf 1212556) (lf 1212556)) (lf 1564847) (lf 17249067201) (lf 864785692227010604)) (node (lf 101716705222821) (lf 794705) (lf 3293511) (lf 1130481580922486792))) (node (node (node (lf 1543577607) (lf 6789140484234552836104) (lf 1543577607) (lf 1543577607)) (lf 29140480991253) (lf 7986798631) (lf 107213927022636)) (node (node (lf 44531361882121) (lf 17181311008) (lf 44531361882121) (lf 44531361882121)) (lf 1515689) (lf 16577781943) (lf 6715398548333900709904)) (node (node (lf 1368227) (lf 1044936280431722552) (lf 1368227) (lf 1368227)) (lf 1153027620231151800) (lf 3326217) (lf 819750796135940142)) (node (lf 11611234443) (lf 778333) (lf 3342691) (lf 1130531059751780372))) (node (node (node (lf 13356032135) (lf 96766418747404) (lf 13356032135) (lf 13356032135)) (lf 103915996881045) (lf 128108541542568) (lf 107214463893556)) (node (node (lf 12013707411) (lf 1107994367903711264) (lf 12013707411) (lf 12013707411)) (lf 1126004373065187498) (lf 2105577) (lf 819734303461523472)) (node (node (lf 30239724216359) (lf 9002893914660080746552) (lf 30239724216359) (lf 30239724216359)) (lf 13356253318) (lf 3260711) (lf 9371765743541136310324)) (node (lf 97318390243469) (lf 1040479) (lf 3391869) (lf 1130511269750145062)))) (node (node (node (node (lf 1597575) (lf 17181311003) (lf 1597575) (lf 1597575)) (lf 131403519221903) (lf 1925283) (lf 89619862028304)) (node (node (lf 11476787339) (lf 936831191234117654) (lf 11476787339) (lf 11476787339)) (lf 7010591510958326464662) (lf 139654017663150) (lf 1135014321366990912)) (node (node (lf 12416376981) (lf 1071953479344177188) (lf 12416376981) (lf 12416376981)) (lf 4362592303) (lf 2089087) (lf 92364748685352)) (node (lf 57728185999397) (lf 129755929673868) (lf 3350935) (lf 1135012667535917120))) (node (node (node (lf 4630814725) (lf 1130538761970434152) (lf 4630814725) (lf 4630814725)) (lf 797232803100295312) (lf 15906676933) (lf 92369916166184)) (node (node (lf 3154239495) (lf 96768163627040) (lf 3154239495) (lf 3154239495)) (lf 12416639145) (lf 16980549875) (lf 139651063988320)) (node (node (lf 12819030159) (lf 1153051257985663012) (lf 12819030159) (lf 12819030159)) (lf 35738222010401) (lf 3219847) (lf 94564443144236)) (node (lf 128104447385737) (lf 5436416017) (lf 3457359) (lf 1130511267736879112))) (node (node (node (lf 2617434119) (lf 1153011673687425032) (lf 2617434119) (lf 2617434119)) (lf 64325255864341) (lf 15638257831) (lf 1144008874291871788)) (node (node (lf 114908697059469) (lf 1098979471933243424) (lf 114908697059469) (lf 114908697059469)) (lf 516139) (lf 2023669) (lf 783705506442493968)) (node (node (lf 88253503491431971867082756) (lf 1044942877501489220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 565315) (lf 3195157) (lf 9298023799943902789678)) (node (lf 8633859947400709554314) (lf 1827019) (lf 3309929) (lf 11811422235))) (node (node (node (lf 9740061023700435124228) (lf 9076861010750892507148) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 9002857885867424759972) (lf 1941613) (lf 1135006073083625524)) (node (node (lf 1243022085866012676) (lf 1108013059601661984) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 8389140541) (lf 1153056760913526968) (lf 864770299735310352)) (node (node (lf 100617059377319) (lf 1153049060304551992) (lf 100617059377319) (lf 100617059377319)) (lf 44535120453701) (lf 3440941) (lf 9371810779537410097204)) (node (lf 103915460010125) (lf 1585320401457348640) (lf 3506557) (lf 1130534359494672422))))) (node (node (node (node (node (lf 286727) (lf 138001864065092) (lf 286727) (lf 286727)) (lf 25841409253391) (lf 106994141370981130044981282) (lf 3473791)) (node (node (lf 9740205152083120300036) (lf 7674584203072756809742) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 31339772698647) (lf 1135037413930598572) (lf 100066497658934)) (node (node (lf 1220741) (lf 1108019656671526944) (lf 1220741) (lf 1220741)) (lf 12953559213) (lf 2056435) (lf 1143993478645710864)) (node (node (lf 8486285992611741450374) (lf 9076861041537218084932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 57729796874309) (lf 3506479) (lf 100062001266742))) (node (node (node (lf 1597587) (lf 1130534360702631992) (lf 1597587) (lf 1597587)) (lf 8781505959783715651726) (lf 7315726437) (lf 1144003925214478352)) (node (node (lf 1206973497100812292) (lf 1071953478404653078) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1515577) (lf 7315726417) (lf 13087014984)) (node (node (lf 12416360585) (lf 7674728330355460833316) (lf 12416360585) (lf 12416360585)) (lf 12953575607) (lf 141304358887647) (lf 6641611587432091074604)) (node (lf 92919941079177) (lf 5436399631) (lf 3522881) (lf 139646433230932))) (node (node (node (lf 11074117765) (lf 1130538762238869612) (lf 11074117765) (lf 11074117765)) (lf 3691421747) (lf 1892455) (lf 1135014319756378152)) (node (node (lf 11745222791) (lf 140748628738080) (lf 11745222791) (lf 11745222791)) (lf 12953526453) (lf 69826975031351) (lf 6641602564839673528336)) (node (node (lf 53330676293649) (lf 8560118003799113007142) (lf 53330676293649) (lf 53330676293649)) (lf 1441187618913452064) (lf 3547567) (lf 9372080991117006307372)) (node (lf 8560118009301034123428) (lf 64327135158293) (lf 3424599) (lf 1130538755527983112))) (node (node (node (lf 11208302727) (lf 891809492369981448) (lf 11208302727) (lf 11208302727)) (lf 101716973740197) (lf 16577781927) (lf 95668451049518)) (node (node (lf 114910844559501) (lf 1044942872669356064) (lf 114910844559501) (lf 114910844559501)) (lf 1548459) (lf 2023657) (lf 810727103401459728)) (node (node (lf 125905424130181) (lf 140753059053672) (lf 125905424130181) (lf 125905424130181)) (lf 1728707) (lf 3326231) (lf 95663954772014)) (node (lf 11068316684945203691532) (lf 8389402717) (lf 3482023) (lf 138005219033120)))) (node (node (node (node (lf 1106053) (lf 129754184122395) (lf 1106053) (lf 1106053)) (lf 11142328850567594852366) (lf 1876131) (lf 756694357259911184)) (node (node (lf 11342520453) (lf 1062930883167911956) (lf 11342520453) (lf 11342520453)) (lf 65424633159703) (lf 1040495) (lf 105564055699520)) (node (node (lf 10256777044238822162438) (lf 6789149506826970382372) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1548469) (lf 14020088513050675216444) (lf 1134986279256850448)) (node (node (lf 31338833174565) (lf 9076870070726705397868) (lf 31338833174565) (lf 31338833174565)) (lf 1663115) (lf 3178809) (lf 9372080996614564446262))) (node (node (node (lf 1409359877) (lf 1130533261996294212) (lf 1409359877) (lf 1409359877)) (lf 106114751783057) (lf 7315693637) (lf 783718705078321192)) (node (node (lf 9731940485) (lf 96768029392928) (lf 9731940485) (lf 9731940485)) (lf 35737953542185) (lf 16443662515) (lf 139648916504660)) (node (node (lf 101165137297544) (lf 8781587017975575740452) (lf 101165137297544) (lf 101165137297544)) (lf 12819292335) (lf 9445881521099197104318) (lf 9371756731943835041836)) (node (lf 128104984289447) (lf 1712209) (lf 3293509) (lf 1144052852273938518))) (node (node (node (lf 13221798021) (lf 1107960283042938888) (lf 13221798021) (lf 13221798021)) (lf 8929043885775664726162) (lf 7047274535) (lf 810742501865848876)) (node (node (lf 18143082831881) (lf 130853695766560) (lf 18143082831881) (lf 18143082831881)) (lf 12953526441) (lf 16577880247) (lf 9297933711458680799248)) (node (node (lf 303139) (lf 1153049059096592422) (lf 303139) (lf 303139)) (lf 141300197728433) (lf 3227913) (lf 9371756733043346669614)) (node (lf 3154485291) (lf 52232641372183) (lf 3408225) (lf 1130511268005314572))) (node (node (node (lf 13355835527) (lf 1153022668803866632) (lf 13355835527) (lf 13355835527)) (lf 103916265447589) (lf 13282128667113555558440) (lf 1144009973803499566)) (node (node (lf 1204243) (lf 1044943972181000224) (lf 1204243) (lf 1204243)) (lf 2056383) (lf 17248985273) (lf 9371756716550672252944)) (node (node (lf 8412526037914533249156) (lf 140753461706862) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5839069255) (lf 3309861) (lf 1144009971320225838)) (node (lf 97318390292645) (lf 794719) (lf 3187075) (lf 1130538757407031332)))) (node (node (node (node (lf 1597573) (lf 138005085290612) (lf 1597573) (lf 1597573)) (lf 97318524477583) (lf 1892515) (lf 819744752043212816)) (node (node (lf 80396297311661228071944203) (lf 140749300727828) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 135802102669463) (lf 139654017663206) (lf 105564055797824)) (node (node (lf 1499287) (lf 828759099465728036) (lf 1499287) (lf 1499287)) (lf 2072765) (lf 1153060609606975676) (lf 819747495990444072)) (node (lf 57728185999399) (lf 15906414733) (lf 3391803) (lf 105559559422016))) (node (node (node (lf 4630618117) (lf 140754334285892) (lf 4630618117) (lf 4630618117)) (lf 106114751733905) (lf 15638241477) (lf 864783498371137576)) (node (node (lf 1417357) (lf 1062939679260966944) (lf 1417357) (lf 1417357)) (lf 106115288719529) (lf 68727329415221) (lf 138549404860512)) (node (node (lf 1540244) (lf 1153049058962374692) (lf 1540244) (lf 1540244)) (lf 17114325167) (lf 17249050817) (lf 864785692898099244)) (node (lf 97318121808009) (lf 6510223377) (lf 3342663) (lf 137997836353544))) (node (node (node (lf 2617319431) (lf 7674584199774221926408) (lf 2617319431) (lf 2617319431)) (lf 64324987412517) (lf 6912794663) (lf 94568939520044)) (node (node (lf 44532435656713) (lf 891813885987192864) (lf 44532435656713) (lf 44532435656713)) (lf 516157) (lf 1144050111280365750) (lf 7084333429808762830864)) (node (node (lf 1400995) (lf 1107986675215024184) (lf 1400995) (lf 1400995)) (lf 1153027620231151792) (lf 3391755) (lf 864786791604420654)) (node (lf 15772000427) (lf 761931) (lf 3178857) (lf 138000521674774))) (node (node (node (lf 22541129293831) (lf 1062926485121400844) (lf 22541129293831) (lf 22541129293831)) (lf 134702859460773) (lf 16040960235) (lf 98966985932852)) (node (node (lf 12013723795) (lf 140750776483872) (lf 12013723795) (lf 12013723795)) (lf 1548349) (lf 17248886969) (lf 9371765723749927010320)) (node (node (lf 88858040197222780681601030) (lf 7674737348549831868472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 126457193447558) (lf 3309863) (lf 864790090273521716)) (node (lf 130304007577765) (lf 2089183) (lf 3416479) (lf 1130512369261789222)))) (node (node (node (node (lf 1204363) (lf 17181311099) (lf 1204363) (lf 1204363)) (lf 131403384971407) (lf 1990851) (lf 107212048072720)) (node (node (lf 13624270987) (lf 1107967979624333334) (lf 13624270987) (lf 13624270987)) (lf 9076653869361651925158) (lf 139654017630382) (lf 1144019869408149568)) (node (node (lf 1237141) (lf 140749300858916) (lf 1237141) (lf 1237141)) (lf 8523358271) (lf 14093884496544902529086) (lf 92365419773992)) (node (lf 57727112224777) (lf 129756332327052) (lf 3375425) (lf 1144019866924875840))) (node (node (node (lf 10000343173) (lf 140754334580840) (lf 10000343173) (lf 10000343173)) (lf 864788446912544912) (lf 15906676901) (lf 92369916182568)) (node (node (lf 9731956875) (lf 828753594659684384) (lf 9731956875) (lf 9731956875)) (lf 12416639145) (lf 16980549861) (lf 1144052854756982908)) (node (node (lf 12751913102) (lf 828759099599945766) (lf 12751913102) (lf 12751913102)) (lf 11806208975238779568160) (lf 3285391) (lf 1135001672419557420)) (node (lf 101716705222793) (lf 6510223377) (lf 3490127) (lf 1130512367248523272))) (node (node (node (lf 4764917767) (lf 6789149491433807593480) (lf 4764917767) (lf 4764917767)) (lf 64324987297813) (lf 16577847527) (lf 810743601377476654)) (node (node (lf 97316511015049) (lf 1107986671322202144) (lf 97316511015049) (lf 97316511015049)) (lf 417835) (lf 16577896633) (lf 9297942718657935556624)) (node (node (lf 88255274378863047984037892) (lf 140750643134532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 581699) (lf 3293461) (lf 9371810776238875213870)) (node (lf 1417261) (lf 2056415) (lf 3342697) (lf 11812167712))) (node (node (node (lf 9740205138888510980100) (lf 738668406630514702) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9002839869819446395028) (lf 8389500973) (lf 1144013272338382900)) (node (node (lf 10182981059645083369476) (lf 140753058463776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4094074925) (lf 1024123) (lf 9371810759746200797200)) (node (node (lf 100616656707719) (lf 8781713129760258621496) (lf 100616656707719) (lf 100616656707719)) (lf 57729259987013) (lf 3457325) (lf 98962489655348)) (node (lf 6936768500368374268044) (lf 12986944728738600452128) (lf 3359103) (lf 1130537658029604902))))) (node (node (node (node (node (lf 548871) (lf 138001998282822) (lf 548871) (lf 548871)) (lf 34637770711055) (lf 1892581) (lf 3506559)) (node (node (lf 9731907719) (lf 1107982274886811662) (lf 9731907719) (lf 9731907719)) (lf 65424767508519) (lf 1957999) (lf 107214598307894)) (node (node (lf 1482901) (lf 140753863868448) (lf 1482901) (lf 1482901)) (lf 1581245) (lf 2056427) (lf 79171280355344)) (node (node (lf 8486322021408760414342) (lf 9076861042636729712710) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 57729259970569) (lf 3522863) (lf 100062001283126))) (node (node (node (lf 7158066364012550996100) (lf 1130538758749208632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8781505959233624260750) (lf 7852597349) (lf 1144021517400522768)) (node (node (lf 9887652990688889487364) (lf 1107982275423682582) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 35737953558581) (lf 202317522370640) (lf 138551552344136)) (node (node (lf 1220745) (lf 7674737337554715590692) (lf 1220745) (lf 1220745)) (lf 12953575599) (lf 141304358887615) (lf 783720898799976492)) (node (lf 128104447402149) (lf 7449665551) (lf 3547567) (lf 1144052852273938516))) (node (node (node (lf 13221601413) (lf 140753326931995) (lf 13221601413) (lf 13221601413)) (lf 12282405043) (lf 7449944167) (lf 1144006675268616232)) (node (node (lf 783705509597364358) (lf 101166881374240) (lf 783705509597364358) (lf 783705509597364358)) (lf 12416622761) (lf 13798732086116386390070) (lf 774698306382430224)) (node (node (lf 158333969637392) (lf 8707691956389057855526) (lf 158333969637392) (lf 158333969637392)) (lf 106115691389105) (lf 3383707) (lf 7084360467899201519662)) (node (lf 8560118005452542083208) (lf 64327672045589) (lf 3539291) (lf 140754333794312))) (node (node (node (lf 13355786375) (lf 1044931879700856840) (lf 13355786375) (lf 13355786375)) (lf 99517816152213) (lf 15503777959) (lf 95668451147822)) (node (node (lf 114910844559497) (lf 1107993268392067104) (lf 114910844559497) (lf 114910844559497)) (lf 2056381) (lf 2023609) (lf 810727103535677456)) (node (node (lf 6641602578041397330052) (lf 1099008063262589036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11953940559313576148996) (lf 3244321) (lf 1135002771931185198)) (node (lf 11068532865973856059428) (lf 8389369941) (lf 3252619) (lf 1130517866685792292)))) (node (node (node (node (lf 1138821) (lf 138004548419692) (lf 1138821) (lf 1138821)) (lf 97318524510375) (lf 1925351) (lf 774708755769425936)) (node (node (lf 11342585993) (lf 1107966880112705556) (lf 11342585993) (lf 11342585993)) (lf 101717107957927) (lf 8523735087) (lf 107215269298240)) (node (node (lf 1237139) (lf 7674593222366639472676) (lf 1237139) (lf 1237139)) (lf 16980091061) (lf 14020088513050138345532) (lf 1143993478645809168)) (node (node (lf 22542605918217) (lf 1153052362329145452) (lf 22542605918217) (lf 22542605918217)) (lf 15906513093) (lf 3211577) (lf 105559559307328))) (node (node (node (lf 2483101701) (lf 1130534361507938372) (lf 2483101701) (lf 2483101701)) (lf 106114751766697) (lf 7852564549) (lf 878297596123529256)) (node (node (lf 11611021453) (lf 828752495148040224) (lf 11611021453) (lf 11611021453)) (lf 1405154423445291048) (lf 16577880275) (lf 13087014998)) (node (node (lf 12684796045) (lf 9002947946860493013028) (lf 12684796045) (lf 12684796045)) (lf 1564855) (lf 9408965512754617893054) (lf 819749696624312364)) (node (lf 128105521160359) (lf 663625) (lf 3162439) (lf 1144052852273938528))) (node (node (node (lf 1105927) (lf 140746615422984) (lf 1105927) (lf 1105927)) (lf 1482805) (lf 7449927719) (lf 819749701120606252)) (node (node (lf 44531361898505) (lf 134152230699040) (lf 44531361898505) (lf 44531361898505)) (lf 12953526441) (lf 17114783975) (lf 9371720687753653223440)) (node (node (lf 319523) (lf 9076861025044543668262) (lf 319523) (lf 319523)) (lf 141300197695665) (lf 3260681) (lf 819750794525327406)) (node (lf 3154468875) (lf 65426780905495) (lf 3490145) (lf 1130511268139532302))) (node (node (node (lf 11208417415) (lf 1153049057083326472) (lf 11208417415) (lf 11208417415)) (lf 101716973625493) (lf 15638257833) (lf 819754099167117364)) (node (node (lf 1543675923) (lf 1062958370958917664) (lf 1543675923) (lf 1543675923)) (lf 2056371) (lf 2007273) (lf 819734301850910736)) (node (node (lf 8412526040113556504708) (lf 140753864360052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 98531217821732469624815622) (lf 3162407) (lf 9372080992216517935150)) (node (lf 97318390292621) (lf 8523620447) (lf 3219847) (lf 140754334023716)))) (node (node (node (node (lf 1138823) (lf 135251742343195) (lf 1138823) (lf 1138823)) (lf 131403519221927) (lf 1990891) (lf 864780748316999696)) (node (node (lf 9597722763) (lf 9076861015148939018260) (lf 9597722763) (lf 9597722763)) (lf 135801968418967) (lf 1144045712696983726) (lf 107215269396544)) (node (node (lf 12282159239) (lf 936845490522816548) (lf 12282159239) (lf 12282159239)) (lf 1564735) (lf 1153060609606910140) (lf 819747497601056808)) (node (lf 57727112241161) (lf 129756332376260) (lf 3473723) (lf 1135012667535835200))) (node (node (node (lf 2483200005) (lf 1130538759688732742) (lf 2483200005) (lf 2483200005)) (lf 7084346957107568115856) (lf 15638241445) (lf 92369916067880)) (node (node (lf 1171471) (lf 1107975676205760544) (lf 1171471) (lf 1171471)) (lf 12953526455) (lf 68727329300533) (lf 138551552344160)) (node (node (lf 1540236) (lf 9003074047650059616292) (lf 1540236) (lf 1540236)) (lf 2089151) (lf 141304291885248) (lf 94564443127852)) (node (lf 128104984289445) (lf 663569) (lf 3359055) (lf 1130494775062216712))) (node (node (node (lf 4764803079) (lf 8560027915313891016712) (lf 4764803079) (lf 4764803079)) (lf 31339638464533) (lf 16040927463) (lf 107213927219244)) (node (node (lf 10035389081661512728588) (lf 1044936275599491104) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 499755) (lf 17249001717) (lf 783705505637187600)) (node (node (lf 1466531) (lf 140749837828152) (lf 1466531) (lf 1466531)) (lf 1153027620231119024) (lf 3195149) (lf 864786791738638382)) (node (lf 11745452171) (lf 104576584825608356753915930) (lf 3211625) (lf 137999715434528))) (node (node (node (lf 40133315338247) (lf 1107962482066194444) (lf 40133315338247) (lf 40133315338247)) (lf 134702322458773) (lf 15906726059) (lf 98966986031156)) (node (node (lf 945853788350218387) (lf 1044949469739221024) (lf 945853788350218387) (lf 945853788350218387)) (lf 4362575925) (lf 2105529) (lf 864770298930003984)) (node (node (lf 88859811084653856798556166) (lf 8707755016679445807160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 126457193447558) (lf 3326247) (lf 864790090944610356)) (node (lf 103915728511117) (lf 1585320401457348688) (lf 3441021) (lf 1130531060959739942)))) (node (node (node (node (lf 1335435) (lf 17181925552) (lf 1335435) (lf 1335435)) (lf 131403384938639) (lf 1990819) (lf 89619862126608)) (node (node (lf 909820592747806859) (lf 7674584207470803320854) (lf 909820592747806859) (lf 909820592747806859)) (lf 9076653869361651925142) (lf 1144045712696983726) (lf 1144021520621748288)) (node (node (lf 12416376969) (lf 7674674287159932289060) (lf 12416376969) (lf 12416376969)) (lf 4228309039) (lf 14093884496544902398014) (lf 92365419888680)) (node (lf 57728185999369) (lf 5436432455) (lf 3408193) (lf 9372081002112122585152))) (node (node (node (lf 11074084997) (lf 1130534364192292972) (lf 11074084997) (lf 11074084997)) (lf 864788446912512144) (lf 16443547845) (lf 92369916264488)) (node (node (lf 9731956871) (lf 882796790993436704) (lf 9731956871) (lf 9731956871)) (lf 1515703) (lf 16980549813) (lf 756683907067609104)) (node (node (lf 14899396750) (lf 1044931881714122790) (lf 14899396750) (lf 14899396750)) (lf 1441187619047702584) (lf 3318163) (lf 1144008871808516140)) (node (lf 128105521225897) (lf 1712272) (lf 3539279) (lf 1130531058946473992))) (node (node (node (lf 4765048839) (lf 8560036922513145774088) (lf 4765048839) (lf 4765048839)) (lf 93089501971846011145191444) (lf 16040911047) (lf 819750800632234030)) (node (node (lf 114908697059465) (lf 140749836845088) (lf 114908697059465) (lf 114908697059465)) (lf 94905178124558540946620442) (lf 17249001705) (lf 9371729694952907980816)) (node (node (lf 88255274414891845003001860) (lf 1044943977013116998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1614019) (lf 3162391) (lf 95663954755630)) (node (lf 24741897609229) (lf 2056395) (lf 3285391) (lf 16845766688))) (node (node (node (lf 79791760605864921497911300) (lf 891790796242812942) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 9002857885867424645268) (lf 16980484331) (lf 864791194952532022)) (node (node (lf 1243039680132456452) (lf 1108015258624950304) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 8389107765) (lf 1040507) (lf 79170609250320)) (node (node (lf 127004935774343) (lf 9076861034940148318264) (lf 127004935774343) (lf 127004935774343)) (lf 40136939708425) (lf 3359023) (lf 1135006070466150452)) (node (lf 8707709976289488486540) (lf 1585320401457250336) (lf 3383707) (lf 1130538757541249062))))))
set_option maxRecDepth 524288 in
private def p16005 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24ca2aac42713f502561d480950b7217d42aa4a35805a0202519c07113b117ce1b085f286eb0d8403983749463096c517c19311670a1c2c680828bff10d445945938bfe164c16f4a2d88f2126213fc3cf051209fa515c329027928a60c98081135e289e1428590944b0d7c1b54a2388121262510c5ed0abd287e14281788107053c0414a1d842a23c250cc203018d16ce1ae828d08a2164450c85b29437132c21049e78b3617a2229c153030d036604b80d9018d02160a780550107114c4f3400181060004042492988ea1262459c35f116514962928928929724b41d388849167012c1b54591829e11540bc400788b6001a292c4f3126507de10b88f080c707dc45985250b222154032890f0256247c0ca843f125e01944878063113e27c409388928b2303341c1888500da249a292c04f0a4a2154033806500c2243c4a588850b220654095891e8b2327ac2f685d508d91496459892b019a221448b8069094224b4499821b0a4a164250ac33707ea05024f5c14f13d5280e2ed846c93e30a1412d858d140526b6006801b135907de027892513e22154018838711660334442806b00da243c4a58927032e281450a41ef83ee07bc1794a198b9215d24f8c04f124a019c49380651296243c030888513e2065450bca0d123d27c60a789f1142b0df42364a13872a24940188366884b10944958429072a2492508c42508d9127e22e84d5082e127a507c5af0ba9283627b89328fcf22cc016889301e200c4492835f0b6200a43f380cd110a025c013815702aa04bc09d82f2919301cc4e8427f88a209fc086443f887e2322505c35f135928261468a028b6300bc015887884ff09fc2d8445188a20f3c1b74a0793f6015c502c5db01020a8e2e4855085430a8417482a28bb305342ec4a03829e113402d817894030d841b8427f8bbe158a13ec27f05c609f24e3c073138d224648388b904ba22424ffc151008a059a4fec5f90afb17942be49fb889611b24fcc1cd041927de221816e93eb12341db854093e70ef42a049f18baa17b44f5c56f017205da4d1c20d09fe268a2bcc9eb0af1252e225844d129527be04b80c693db12344b648c185be23042f849eb8bea18024f4c4650311074e06381d3012e08022d3c32906a1166630482df0b4e16624f3c28702f1279612382f293c7054c2308420935f12742a445258a4a126a2b5c56b0bde152a4cec49d0ba9170e2f585c291df13f44ce48c986be01041b544af8842141425783e0918317fc2c948b186360cfa44cc35b06cd16be2f685ae82bb05340ae450b89fa142a43fc4fd05fe142a2ecc257085600dc0af458d855e15bc2f6858c8b23050429dc3370666126a296c3f5066e14b228bc32f135d0fee28b83fa8a730c6c47743fd87fa145e1a084ab8b9e17442d1443987c60fda1acc5010a2a145c255843908410d5e1ac82e106ad002e005853b0a7106be03881ae8a7b0ff429083799332172a0d7c36108c60de203bc3350a5d01d621b81a708e5001e0a98293035e061a002c05300aa015c02880c900ee01d4068800713c621fc44c88c91182013c10a81530a7a1114002811503011576215815c800b013c47888ed000a00040d081a91162164446a453d809e23c44768153000a00042ae8185031223540d08299116223cc21584490a7915760a9855c8b2310ac29ec46d0bae176429d853d0ad616440ae82b103ba0ce411e455d83520a4c0c3453f8ada03ec29f855c91e3054c22d81ad030923be17d834084eb10fc02681f104ea05ba2c7c9db0b1d22fe0ee823c8a5f140c29740d38bbe1642003c9e305020344069807500ee015402b8051009e001400088eb10fe2324460821502a606240c0844508c2116c0d088f111da22c4215800708da22fc2eb853b0ad605740f1838f11dd278e02789a693c30d7c0a8804d004d277e134827505e527764ee846c8ab717bc2ad49dd93b6175a2d6c5c90b59276e2f7856a93b311644e949d7813e009a107c213041e0bca4d3c36106e516ee4d385ba939b140c0c4846108ca14ba45fc8e1139a22fa4eac1530311274e1b083788b8b17141fe49d186c2273e2338378939b054c2338188800f111c00345b78bfe16da4e5c5010a2d27262f785aa938f119c0c349c58bea15e22e2c99b0b99150e2a185c493870c1c09b45298a0614a2003c007000210a41b389c188da16ac2f785d6937f0c5409b45e188ea1212181c22b0605129e2f084a68bfb104420b84948bc317f42ff85e0937b26642f84303859a0d42161c2c3060526ee0598136937305540ab82f2932b13fc2468994936f064445b49b58a8e0cfa2c4c5f50b1126ce1b1836507c1265e1e083ca87a30f041e845f380e20dd22f1c47d03d1074612381d106160bca2a3c99b0b3d150627e830108fa129c2f085e30a8e15042db85f30a1e0f4c4cb49b1861a041c09a49af822a05020dfc1bf047d26b621f836a935715a424ec5ed0add126e24d840f093926a630485a5867e15162a285a48b0f15142c349a3934614824d3c5e50c09269610689a38c0a160e2f28582934312440e684a7041a17842bfc5ff0afd267e0788026933b129c28785e3133717d42f949998bfe17f24cbc3d507510c0e1818350932b0c741f98521068217f42ff859c880302d41888136868b0ecc1a1c3ed07f90b561a282d506850ffe20083d307fd) (q (ReplayFast.packedGroup 6 0x3bc29f815e8bbb03742ecc0610121173e0208090806b037403080351316070404840358b8210a443d8035025604844bf88ab021a253c02d83670b6615c22e0c5cf0b8226222e9c8ab112e09fc4c845d1861a04d22e7c0e7077d1726215846c8b8301842e045c78b7a25a22e0c969094626342dec21b01b116e6226819702ed16d622a805f093a28640bb4563843e11844ea44bb843e158a085c0ef021511de25d8420813311dc04c45b3939222620ecc1d9084116c623c80998132076a2d5c457125116a617281368b37016c1b34597866e16561fa81428b2310a4236442f884e11b21b4c42f06d1162e18381348aef092c07b45678ace2452175c1ab00ca1592174c2bf054104fe09f83d9027a04fc17482eb07b603dc4eb4573871a027a2b7c32d053902a605480268acf24640ca890a8acb085c2b1c4610309018e0d480628abf0e0c503429986b60a62041c44d0105157602a8a2e8ab3054c4e645578602178a086c06b0219154e02a8a308aa3017c513414d829a15720adc14d02b5057e0a6815e82eb053c0ba436f86ba0dba0bbc14f02ed147627f851c8a4713fc291451f89fe147a286c4fd0a19143e27e850e8a4313fc290453d8ba2173a296c5d10b7914ae2f285588a4b17ac2c545138bea144a28cc5e70acd14562f78556880b174c20243d78b8e0f5a16fc59705bd144e2ca82de89d7017c2c844c982a227da263c19b0bb109d60a8827488b701c44d3407588b601d20edc15503b512a6281852a830b054c0c2418382a6060a0b7c15102dd05b60a8816c82d305440b4416b82a205aa0c0c15303011196280851487871404289424d82ae09321b2c3650785059e0a8816688a3140428c400780de001a212c06b1439100e281852c80bb009c20981848007000c090805c872b043c013410d83560374048405d821a000c1ca8065113e01744e88926821b000c1ca806513a204321caca0d113e243c48f8525032a000c093889313e216e21b9c45f13a5074619681d086e3166c2bb4367832a100a086c36702190dae14782f286cf049c0014299806a0d9a086ca0d0219061e1f7853c821b247c4498525124e112c001818706fa249421f892f0242227c077810d146d09fe0ca89f0821b12a414483cf021a13244f38564830f000c0c38121113d020e0ca8083133a11b20c3c91f1126249c00180ef04fe24c40c3890f00ca0a641b58916830f14940ca818686d7249c232836a84ff0d7413f436b82a6290214cc9270006224c48f818b030e243c0d58916830f14942d989f1147a24c2001c52510aa000c0cf8a1680c7054c0c38185051e083a001c8550a4a000c1c38383124a249c1af8a3b10aa14940018387124a0d7c1c1892700c6012c1b5840706e1018e42a852500060e1c4928383124e018c1af89c680c72154449802d113e149442a80030706249c1c38925053224c41b9806d135a01cc442892f121e109c0318a0886e7149442a80030706249c1c3892506be0dca14cc35f08c60dc2031c56f0bda152403d806301960e5443c42938b9a06262fa85c08007000c48b88550532062402a82930352243a0c4c189113e048c14c437787920da61ad836883130a642928451121e11341bb8931141215dc2cd85dd08da109c0c44377884a000c231837688a31094001846706ed109614c85250aa217242ba8425121e28242738930884b2324001429980060d8442a8a3b0a4a247c14c89310892000c2128467121e020c2bb89330b361774236842709d624ba14cc91710aa114402a805300a2243c44f8885042a0a62228c00308c61096228837780060d8442a85250002020401885b1124a0ddc1ca842500c51146001836110aa28ec00183610aa217242ba845100e206bc4988083147105e60a7817888a315442e4857500060d84292889f0806243c03989ce8807053c2268a1e8007249c5068002831313c449740038312243c48f885500ae000c2a884030b9224c42ba80828007247c0c4890f0006227c42a80570a4a112c3f3800108a201a42d488850bda27aa228c85500ae0d743f380010102284c2d84403829e149422585530aa2166c2e485dd0aea05dc1018a1112561244496845d1251000e42a805714520a1451380030ae6177c2b1810a8313062442a89170abe227c03785b51262283c0a98525089617742f4894b13f606140c0840308c20a0422884c68abf06242af8931079e1c6a2afc1530312215402b835d122e11942af859b0aa6000404080310b62249451f85d70bde16ac5098a41929606122afc46502a6149422585dd129606140358885074e24b4508892912550626292846b038e21540c4806f0abe283e2cd85530fcd27a6065807e8fcf015c3f345b592960a622afc5250bba15542dc4451891a24b214cc06f02a60a644f441898a4a11ac0e3885500ae0d7444f85b50002020400180310b6224940c4893108a2283c51f418990aa054c02b835d122e11942af8a3f0bae17bc2d58a130312252e10a82171295284e42a8525084a284c031455f850228fc2ea85ed0abe042a51fc525089628441ca892a8b6b215444f852500ae0d742a9859b0b6a1774228893113f6109c51ec4db125d1f9e00087e7010128ee02780551473273c4874a379262138449949c780e20dca149c0550526054c487429380aa014c487889f0526271a2dcc92f09d6) (ReplayFast.packedGroup 6 0x202045c007042e1184422808b127206840c28183001a126c24c8331081211e40b5816d03e22792045c00708c210ac01e805386ea261a01ec2a30bb600d4438838313f5001e0658053115600d44388377006a21c400380a710f600f42ed82a30115032e4c68007007a173c4c580cb127210ac223846c811700ac0454639805601444f440cb807a26342e7898b088e001c06582a30bb618dc2c889848c6f110c2f340cb80a622ac01a887101960dde02a8057129e261c23385f2819700f401a8871014e21ec015800701170ddc03f4053807a00d443880a710f600ac0038053010226342e7898b0196022a2fac1b304e205b2065c0cb12d1179e0268a248197152424e803510e2014c01e80a710f6001c4c685f511120e9c0658987129e179c4e845f581c20efa212c0530056281201ec425007a22aa212c5cf131600d4438838308b6261a01ec0a710f600d443884250056001c029807b006a21c42e7898b0706261c2a4849d007a179e2e7898b131a00d4438807300da179a01ec03510e2173c4c583830079179e4a786391111029e2e7898b006a21c40538389070e179c4c440a792d200d443880a700a2222402a894f009e17a610a80d8814f173c4c580a7127210ac31b898d088e001c01a88710102036e1518a0281ab03544c440a78c6e001c01a8871014e22240288081014e22242f48968814f18dc05389870b9e262c003803510e2025c03680db0e2a02042a4849d0be91c5601a887100aa27444a740db931a173c4c580db011517d6036803510e2031c4e9820308ce17d2377c01700fd17a601a887100a201142e7898b131a1524151849d0bb617a44a78639841216e231bc98d0b9e262c01a8871006226141c8808a8beb16e44a745e9931a173c4c58447000e07cc0d0816b084611b2053c03510e2029c4c485e9006a21c402b85cf1316029c4c480070102152c4e485ed0bcd17be4e085ed885222622f5c8990bcd17a601885e7872226122f2c04b1415178e0dc84370bbf09bc0b6444f84b2177a0dfc03500f621c2065c44f0056032c0df45df8862057a2c7c15f055f163c15745dd917e056a0b8c17112fe22ac15082850e29035606a88fe89eb10d44c241bf841201fc4d78176814f0e8c4c64007931a001c4b480a71316003401a8871037e13d2212c03510e20dde06888fe837f109444483a713b2261a053c029001a003c01a8871032e06744a78969127201340248045130a225c43d80a7130e0e8c1d389891112085407080c6814f10a401a8871070e067449c8969033e25fc0cb894f031621140df84671112018c02880cb03e209b403e81690a9611044e4807586ee2642003c18b131a00d44388845000e21ec05385df127201d44c58197033e0e0c4a7897f12d217744c340758bbe24e401a887109f225fc0c98075129d177e01a8871033a06642e0c219131503362e98063080e05b40b5826503da083c17982910301029e01a88710056062c42280cd130e17044448051019601f42a58515014e262c0cb819f033a253c4bf896912721776039846700c6174e0f8826d02cd029e01a88710196024c0538939031e253c03989d8814f00d4438802b031610dc0b581dd014d170601a8871037e262c4b4842509eb253c0c9821992fe084e27a8992837f01b40c5803510e2065c4a78969042a119c0c240cd831600d44388845074626241d38889019a262c0cb819f033a253c4bf8969127201ac10a8181030a0a3c1488407037b05b40b5826d027f07b417940cd831600d4438884512d20384212894f031e064c49c897f086e05b40b581f103da09941798219068e06fa00bc0cd11fd001e01a8871002e24e40c7894f12d206744c58425033225fc003898d027e084c09e413f884a23c444480730ba5005e0c5803510e206f44bf8017129e065c09f41bd831600d4438819f027f25a44c581f30379005e0c5884512d204fc0f9816b13fe101c204826500c6083c00b818303b60a44179413f84da04fa2b0c4ef132107ee02d828502f106f621b816a806b00d44b4413f83f6059a043c453030a05b40e8816a80b3166428e403580b2253c175898d006a222404385d28117128c4c4408780b2253c03289d080b306f42b0808f0ac2049c0718059006a173c4c581950c7218dc043808b024204fa2b0c05902e200d4444812b12fe048445582a1050a1bbc09e833301721d3a1adc4c70856277202cc35b127217744c28433025625fc0c68127112e00e412b815f0ad2288401a888900b20484455810b850a042a1adc127112e17744c2803906b617044c480e7025625fc01a888900b2053c01f81b50122048403388ab130e03bc142837d0216262c2b08437001605ac04981f310f517762e08989024e0e4409945d3874e261a2e0c127112e17044c585cf89e6264a2e0c385130a10fc0908991115604ac13f897e814b21ec04980a48b5b0e944c4453f865e0bca01ac061006a062c06e8091007e24e429f898b084a253c0c681bc8a7f066c0dec12b12fd00d6030853f0382262c2e78985006a0df401ec9a7130d00d62e789850a7e06d449c81c11316170443d8033085606f44bf8035007a225c263856d0b5a22622e7c53f037a25fc0e0898b0356253c21f81270242174a29fc0dd00c214fc2e789848a7f1774014803f007a24e444b8433025604844bf88ab04ae))) (q (q (ReplayFast.packedGroup 6 0x253c02a80530092178c0b680a504ce09cc07880950a92024c0404095800e005c03d894f08aa00d4438805500a6211424e8177040604ec51682f280eb00d44388053012a01d444b8049035a09bc4c8816d084e039203ac095000e005c03d894f006a21c402a8053005a02042a5807504e22644213855e80eb00d4438802d139201d40b6804d019e261204ac007002e01ec4a78455001600d4438805500a621140528095112e00b4040854b054627242ad85db00ea10bc4c880ef08522614026816d049e03f409d80ea81fb00d4438802d13c203b407d40ef80a600d443880a5012a061444b40eb801e026c4ef816c812b002c0298017006a21c40d680f11322109c2af8093806200ac4c2887b012e2782005c01700d201b44c3803510e2024c4c58383014a001c03d894f08aa22ac02a8053012a2624075826f112e00b40408549093a05dc07784eb063e00d4438838300a601541378897005a02041d0854b0ab609c44c8824f01fa0f1400540eb806a21c400b806d130e024c4c5800d00a605b421180e588862614018855e801700d4438838308aa0d7402a814f00a6005c05b8007090e2104421824f04de09c444b8991005a02042a585490ab6002c24e80fd02ee0f1c0e7839f041a161c1eb4095806a21c400b806d130e024c4c5838300a6025405f86be819f272401885ec812b001c00b807b129e01b44c38455006a21c402a805300d222ac049898b0706034c2ba817709d60eb41ae814f016e121c42080cf0102152c2a485af06de0f34084800b11fe0e2c0e780d10129033e01a80cf10e1034e029803510e20a8c04080cf806200ac4c2839110f50296003801700f6253c02981708127001c00b807b129e01b44c3806911560034029843702da093c27c897f0aa20a142c64053802e001c0c5807b00a6253a03dc06b0975014e01a88710326065c2e04051889a11b200bc017023a04f429d8006802f014c4a7803510e222240288897005a084c4bf8193002e032403d80cf1156024c22a844d130e28cc4c54093911200d4438805100a6253c44b802d042625fc0c98017019201ec2a5855b0126262c0528985006a21c401685610792096c07f40a580a6253c01a8871042625fc0c98897005a22240288017019201ec4b480931316152c4ed80a5037a24e2052c435000e115c0db84728127014c4a7821312fe00d4438888900a2225c0168193002e032403d89690a9e034c2a589db098e24e40858985009a110c052898901ca0acc127809302dd039601a88711112225c109897f00a6253c0c9801700a200b4064807b0a9212740bc89690a96276c26389390216261405289890712110c026828302ee081c10282030546176c003848710822114421846d084e264c049899102de09d413480e5014216c447f82f30676149c16f85930a2615f42f8860103ca142c28e84bf0e8903964448897042625fc029894f006a21c40c9801712d203ac052c03510e200b402880c900f6152c28a80e50149042e029894f006a21c4109897f0326225c016888900a2005c064807b0546176c12340cf8a9228840854017806a21c4444801712d2225c0678175067200d4438821312fe014c4a78193005a2224028807b0a9e0a8c06985db037e24e40ad89850566093c12d8991088205a40db898b089a091e1c3859082b701340ad84c8837f153c06982570565056e12782b2819f05d444b803510e2084c4bf8053129e064c016888900a207741828969048e01ec2a589db02b624e40f98130812700d44388897005a014c4a7821312fe064c4448051019e01ec2a5851503ba07cc43d80930145056e12b815a82eb25a444b81bf084600d4438821312fe014c4a78193005a222400382c31316115c1ba84730a9615240db89db093a24e40ba825704061772161c423085210ac4c285e7127106fe44b803510e2084c4bf8053129e064c016888900a206fc029894f0586262c44b803510e2084c4bf8193005a22240288549093a0d9c45583770abe261a1bbc00708be17ca161c969112e00d4438821312fe014c4a78193005a22241ba854b0a92276c24e82c3040605d21bac03510e201440dfc017037d05d6029894f006a21c40c9888900a205dc0ba8455050a261c51988aa858708fc11e81b703ba057449c4213912e00d44388889002e084c4c5896900a6253c226803510e2065c016888900a20b0c03f82a30bb616444c2846d084610ac2138939132201342fa42c3806a21c40038383130e0ac622f8a00848f00d400b887080a7014c4b4421985e607de256824c837b113c2b040878886013404340758846110c2208075130906b6024844104ee05b20c2c02d0abd01be19282c280a701bc02940cb88f2076a037c007042e11845118007042e11840c58185001a060c01a8871108a01bc4c5819f033a25fc49c8291051e06f2037c18b006a21c40038845042625fc0cc893902d605b40f881ed048e0bcc198849a80a7001c10b84611112014c4c581f7035a0034039806f0306261c04580cb0a9e034c1ba8499093611e4198821905020a9414f82b105c6091c19c816d047208fc10080e50b590dd65118006811700d4438837f09ea11ca029c00708c2222401a88710116032c1c18052819700d443880510c7221ec0658939005e1bba065c03510e206840f9804502d6110c4c280a78062) (ReplayFast.packedGroup 6 0x45e035811689a7134c430426f861607cc1378138840b01844f74059863e0a1c10280588a2b24a40e9450d89ca071a27ac06508a5134e42d819110dd12ee1fa83370975120e1f8843a83d311ec0f4435993660d6203dc3f300f502d618581070169075628381d4872b044c1ca40c5866e120a061c0c50185133e0a18097095113361fa85168993050c04d84a8871b0e3425444bb8ab201ac2ca41d583aa0bca061c0c3004d00b6016819f0abd0926124802683b326e40ec82f2895b0fd40a082950a5d12a60a0814300d2031a253c3f5066e14ba241c0b70b2911e6268842288ab15141a042278666089a05ac0b50271068e26684d30841034e19180d2819b068c066418789fe061a21dc32300f50f461f583d086d3109c1b4415f8862057a0bec08902f90c0e1f9830281cb0c4c072400580560012036c32100d903fe03585e88017017c005409587ce03fa01cc039012910d60d985d284d726d443f40f384d603ca217c04d099101b61f8806c884b0be419e442387ea0cdc2544409822a0cbc14d425b86120ca412d43d78906272a1e6c4cf14350f1e03281ab012107de01f81b5042503ce07981f6878b01542dc415f84ba057a1d0c5c50a1d0e7e22e8498842707d4109438b8ad6131a1bbc18f00fd0dd629a835486df12ac1a24277809209da074c0e90c190da6224846c86bb13bc1ae436784b20a1c337435d89e61192043c46700e6021a1abc9bf008609a213bc277055d0cee0eb82248607073405c82da85bb0cbc08a813c85b70c8c24989a285b30c5409a89bf00860404346868f0156009a08bc32f022e04f2161c31508c90ade27082a085670be40de42af888205ba0bec2bb02fa070a10cc30d043109d60bd82a084e7041c1344271816226fa134c31502690836249820c84cf02c4099425f89262694291425b85a214d41a94247864e0c0a0fcc2d103f108c618489ca828f051c2fb4219820e04c2109c43d02d500f6106803d075107ae162835282eb0bf412282a902b2097c0ba81ea840f11f448e896b087a05a2100c5f113320c8407641f9860e0d4a0f8c57f0419073e220843d08a106fe05889c2837b07340f441ad862a272a0c2c3b708fa05220a7c2f9029e167c19f82db05b207a413181758a4a15ea0a7c9c50b12053a0b8c5fb02b714f41d983f6829f07a416e826282930c74246809387e6024a085c10b0be1051e2e183ca82770cfc2ce810b933203b2084c31d0a3d03b61f980ec81ff0bfc25c850c81fb10ec51240fb8a8e143a077c461030500d6188803481db123429040eb85a20d42072c9bf03f2272a06ac0af137d034e2478092819f0b441ab40a58bf614f41fb40a38a660d52049c4a70a41022e19282b906a101ee249852080eb14842dd83a880db131428f4053859a08d41ab404f8182089201ec5870b7d00d60578136805301240b3401d864a0adc1a94017889e096415740018b9e0002008c069133d002e22a8176800300d44388001009e015402b894f13a2261a000c00100da261a003c0f3049900064c5803510e2112c1c18007005200c4016802b130a225c43d800b131600d4438838300a6176c1518000801700f449c84431316014c217899104ee02d40b7400181a60354000400980d6158a003c03d1272002c003807b129d001e4c5803510e20e0c01e893900ea1524003849d0016014c2a8800912fd001e4c5803510e20e0c01e893900ea1524455849d0116253c2dc854b0a2a156c2a685190546176c003897f001600260d98968800f014c24e894f09d60a0400b8069006a21c44c58383089600f449c800b016e001c42282a5085e07244c885bd088221ec008813b11fe03440048897009209dc0b781ed03e20862004c31f028e052415380fb00120ecc4d080a28023005c034800b00a6007400880ed01e216d444b8231012605ba045c03d1272002c03dc1a112d101d60298035010221c201ec98b00a6005c05b8007090e00d44388841108600bc036898700ae0e0c01e806b129e0204215802f0a9615244ed849d029a057c2dc82fd039a01d201ec98b00da261c03d887b006a21c40298383005e00142158053007901ee00b85c7000d00160408005000101b600b806d000d01d622680550b7205e4122831f00e9002e003801700da002c4c340758a261604106400b8116262c0528989000e115c00b807b129e01d401a8871001624e4017805500a611cc2118435130a0edc03f85b30a95029605280c9077d022e0298075002e002c49c842b011601a445580cf131227ec0058939085601d401a8871005e014c2eb8425139217ac43d408b81162624067c07500a60ecc38e408b801624e4215803510e200bc0298017000e0294064808b0ad205740ee8969043608ea045c0c9006a21c4003801700f6253c02a8053093a16d42dc809b0115029603a801700a61afc07089688117080c0058007002e01ec4a78053019216d44b48097047608fc182820080eb005c003803510e201b44c3838300ea262a036c06d06e501d600384570115002e003803510e2002c03a8373130e0e0c4c58457086e11ca03ac00b000e01d41b989868127093c07d4075800e005c03d894f006a21c402a8093112e00b402980810a96272403a898b014a261404a8560814b10dc2f3409587920da2049c075131610dc0038457001600d4438801700f6)) (q (ReplayFast.packedGroup 6 0x86619983f50b2e050408780c2842314d41184185897e0612106c4ab07fd081e27f81cd0b3210ea0a3c0950972051a0e1c1c3070e0e0c4ac407b864601ea0afc03702bd07be1f283a080bb054c02e41d588ce10820e1c95b06fe257a0dec86710c60df44324185861e11420bfc3ef063a0ff20bac3e507c61aaa0b0c2fb0a9d053e0a88153038d04c618c83fa823705440a981c281eb22bc0f188d880cf019c01f809081e703cc08d80f503220674297411b81e6067c0ca852e81eb214c0cb890c81e703cc07a818d033214ba07ac945031e21a2079c9211222064c42b40f185f20bec32c40ed861a032e4dc824905e5026e058813681330be417d86cc812706f42bc843a805327fc0148130811b10bc0b7843d072d0026049850307ea26cc19b81410b2e108c004830d04320b2c4dc8097072a136c0654009812611e404680cf0012108c04c85870e2e1c4c15387188133139c4ab40098126140c1fa8403011a26cc2cb814f00120cdc0a080f3011a0b4c4ab809307ea100c04c80cf0b2e053c00483370282108c064809b01da0c440bf84710bc203c44b585910b6a1dfa079c219061a03cc04b89b9072903c604984030132178404680cf01921e6c3c78591077615fa076c597066e0fd4201850305e608742644099866e140c18a89b906b1023604980c90132081c04c8093066e0fd428180c90a2e05d40a0848109760c4407689b309020cdc1fa81410b2e100c211808d02c2026a076c31101ea03c40f7813081370a5c07640998126108c201845d066e0fd4064830706a6165c28c848101360b0404c826f0a29026e211830706a60cdc1fa8141052a165c201850301da0bcc04d81ef023604c20b0c423080611741fa83370a32165c18581610a29023616983370a0626e40ea82f3030a0f340f6808d0aa1081e240823e830b030c1cf417f85a604840e44175890208f20a7c479012503b607a80ec81e70b1c0b1808d038503b6258824c8133120411d409381da0c4c076826906ae0b0c18a850101261ae435d80c902020264079879d0e8609cc3c082fd04d20b0c13b89bf014203e40d6847b09661db411e8595039a06f42be82fd029e207440d891d04a20b7a04cc09901db100404980ed0f3a1ebc17d86bb019205d44d88781040e092c3c585af054e11d419f41758f5e1d0c23e876d047a25ac1eb849112d903b620080930f5e1d0c23e8307019e0d4c076822b0e46270c050813501f20ae4162878b02ea1e02076c30706a60b3c067409381da06b423d817f063a024a079c21506661194079813d05e6075c1ca417f82fe0c4c076417f830a03b439a8315042226fc050826901f208343c182730eee05d438c8101058609dc1ab86950d2e0b4c0bf420d81da061434a8697041a0856134810108ca0b72106c73501921d6411e81cd0419084623d89ca841b1d642478595022a0b7428b80b70f2a0fa4106849b0b0a22941db825f0a5a0f3c1d5409981920b0c184801d04d203cc280832906a6033c04c82f30236084409e418584b603b204cc0cf013208ea076c5c301da0a940c2879b08020c743a0813b85f204ea0c2c0ed054a06142e18401042a173c05b82dc830b0c7417d813a81db170c0c2879b063a0c8407686090a8a100435b874105f226c419f877f054e0ab43c4872104970b7412582ba8643170c0648401095d06162008184820b041423441858b86061410a82fb063a03b404986090b22169210fc9a900d9085639a847d064106162e385c305ba02dc2e7818504960b742048215043e27b2125c157049506160c286568b9f27d439a45c78b860324257c23d095d164623e859113621caa2e2c2fb054e02542a388b084970b8c12589bb0185170e19481f8840f09043c087230e86056410387ae81cb039406745c1814226fa10ac409042a0b72289c2f704c512be24d89ec88eb167c4cd80950f4911a6059813288cb0d5c061446388c612ba1c6c3db07190d560e682fd0a2505fe18a80ab08ca009c237808902fe071a15ac49b08d102660d682c3062a14041948353137e09a41aa82b501e608ac1178098880f142c12ac9c50a2609540f343d78bc211d4203431386260f5a15dc17b057610222dec333082a106c24a857a8b77105420d84948b730bdc4ca45b5854e1e220e2c15102a60712075c32901d5101e20384968b63092c14f45af86320c743c545ad898612f615e829c8903100c10d859688ef120425e83c288cb272c232847f090211da22cc459084114c629884788b2b0c6c191879c859f0324167823a8b231cbc15387348137087404d458d86061d022c3c5870ee20ab43c1458785520aac3bb43218f060c843ce4581863a03b2190c321012515ce0eb80ab0ae515fe1df89608af705540a982228aaf0c0423e85570aeb27f4285456b887a1212049c48d076e024a065c043008a09f204dc09b01950d660d6835908ea100a2b1c2f906811586247883e8ab70c341a943f387e6097a2acc0a11385026604c82f28aa311c40e3454f863a0d020f2c1cd03c9153629984788a8302e41db84910a81152e19481428a9317c44cc84828a77066c49f452f90ba21440cd885e8a4f0394469452387ea26ca06bc0b901ad01d61f9807486b31404211840307ea11741ac45218826106424a435386520d4a28ec8c5050e237a28cc14100d2050a02cc28300b1) (ReplayFast.packedGroup 6 0x21406f829685331064205836306be0e5c12d8484852f04845154275860e169a03ac323092602e403a41ff927a06444a941eb82ca14820eac0c10b2d070e15e8274837b19cc35380950d41036606c836106be238c475837d11ed06de0db869282070d7c08188e8834f0cac0d34035816226fc01a41b786da1a2a0d3c53303f104b61da861880f3069c310800900f21a5c35484190816005420e85350d6e270c4d88401014219e4260865702de121425c847d126e155c4b38159039a04b432041a780f206fc34b417b860e069a068c4bf0a6a0b0a03cc07901a10596281852280f3059435b80790d520f9c35783c1028d05960db86af07ea1aec4df8269049e102c1b08015024e047409486a506da1004058865702de18841d88165077e25d20b2c2ad054e0c0c320868702f619a209cc59702ca100a01ac41908160d8c1af80b1073600d4242412d845619a2048c315027101e603c80f904cd01e63108091025a093c09584130816006c00a82bf09ee13e416986a50c8205b4229807909a504b61658678812306f434b80f908160d8420e86af0d4a1aa40488687025a093c15382690d6e130425c836d12f104b62e886788123005400d812d012203e400d802105ba031c09a82e3057504b607c812d022a1aa40de869701f21a1c13481c30d6e0344205841d06be093c15384b9098225ca0e1c0f904d21aa435281bd0d2e102c1b0841d079226c433c84c1054e070c435417b82f6143413a41c386fe25e20dec0f90b1506ee19b84a883730bfc4da8094836f14044d941b1864a0a6a0d3c32903d5040e1b088f502060df447e41a5933602520bcc3ef02110596060849882c70de41fb4123892e1582081c361020613cc47a41038206104c205837f09e6213c27284ef09f22424483847311be062c0dd81b11172231428e803b09d626ac227410386be13cc47440d986c20d7c06c88e10702239206cc37b070a23b2068c9b10cf1029e148836a810b070c0de4083860211f41f2850e80ff10b414c407d874a220a033c0e700cd01c6246883e80d3135c400405780ae28d2014c0490bbd001600282e707ba0bb40a88135080204dc4dd80ab005205ac081840b0a32009a015c07306e50016002802b00d20684403406982a20014034843d08ce06840d3880b101e141c28184a1092a204a034c5070a0a0d840ea402b861600ac00281a10f7100ae00281a1034e202c00281a10316141c282844b070600ac1af844313c601a45088071101e0e3c40440718946204a034c0050056141c282844306be278c1c180570342176c1518813074620241c887df00fa1f2a015c38303160214015405f8bae00e64e485ec805700140d08804800b00140d987f1061600140d987b90072017c1c1802b093a175400281b3031613c42aa881480bf00e400281b300d20b0403882c900bd01c6163880880d30014278802b093a175401c844d036606940c58321100900ae01c8005036600ac1c4838705922014404805f885e0bc417381fe8057062c00281b3007200ac2268055100a10a423685db0546029a015c039000a06e40d9818b0a0e0f7c1ee815106be110c015805f08c620641b4881509da207a02fc02b05820f1410188070aaa205426e805e80570b04015881308ba206450481230fa900ae16785db0546015401583910f9603443ef402b80fe00ac1c887ca80bf140c15a4039800a06e40d9880a800b0c2c16f8359000a017c01c81c90fee18dc16283df00d207d40f9839a80d320ec2828501023a1f4c2a980691072058c0b284c080d3154c2ae8839049e0aba01cc46f02a210dc01c81b700be0d6428385050582108440382ed05de01a41bf84e5053a2064341828709e62002034c4f31069017e002830b0f7e06dc3dc40398a0e14141b08458800b0d6416f830b08d6072431b80050f6e1eec01c87bd00e20c2c18989d280730c2c0c5829708520df402f80830f8a113428185d70baa272424e817702f2080c140849f0f860e9c3d9806901b20a643d840058c6e0c2c23581c906b20b7c0c5803907060014042c03108520e7c14b40058706112c3f9808510660c3c1c180570896140c2ea85db093a0a8c0bb817904060a0424f882f074e1f3c03480d9000a1f32042c085133a0dda01cc63705be00e422d882a86ef1134187ca11061e20b201cc18b05be0d641ce8039070e10a41bb82a30bb601441d0437783160b7c1ac839d00720ddc1d0c7f5035e1ffa01cc3870852112423685d70baa272424e80850ffa00e408e87d0873b0e1c214803103160e7422485ee873f16cc2eb439d88820e1c214850707be14141ee8151073e0d842108463088a11b42ed82a307390e7e26d8836873b1ffc1bbc055014d0c4e22f83130f850d661858377039220841ac85010a0620a429b822b09350dde0db880286b32094250830f10450c861c3846c861f141c280830e8627141c28084a10f820c3e0fa856a814f0e1c053430b82420b7a0ffc38f072207fa16fc3dd05da0502167c4a310110b1e251880708be204a162c4e110790b06283850502a20d7c2218420834b10a4213883080cb019401f81a501210a5e214837d13f50a4e1a78238830f123c0c34277860211f40f7426b81620e7212fc18d12850936017837680fb00ac068807c84930a0427a423187c60fac4cb829307f1087617b847d04d5)))) (q (q (ReplayFast.packedGroup 6 0x61e1de8186830b0f8c06283290d1a034e18d83bd04a60f4c1f186ad00de034c304847b0a8a06141a082f70ce9094e1de831b030e0fb400d82f704e619f206ac3390a6e035419983170cce19b4308825307de006c17b82730cb9094e1f1866483d712dc25a8404838b007c25441b186de0b5208dc319054e06e2030c15302ae0afc204405b83161034009815105a6071408d805b049e2894030812704f901860a9815109d213644a1891d12ae25c44ae8287086600ec2c7405b85a6071427282d30362071408d815300b6046415080610c2a1a140a281ea80b70b4c0e2811b0316016a126c677028a184a02dc24d0242016a126c4f709e60712125c4e909da071204bc3e5012d091e1238872846f054c0ab8331097908560a9815506660852112c2f705f21932111c503066e26e204bc5a30a7a00d202dc95702a605444548943123a225402d828504ae00dc459801712e213644b740618446025c03088a2812f0a3404b893c8447255404b88a68433054c0a8891d04be255a103c329040d08061008082840f0b4410382e706a1085606082208423054448e41ff8836103424288ca83fb0ca418489b883d7054c0a8803311a6231c45d88ad09d2137c467836711a1078e0a981570add0766199823c83a70b4c0d8c08f023506be18c831b0cbd051e0a98157036103d615482ad0cfd031628082248067085415e80c90066031431482b903fa0762062c0c50fc2231c1088240818b18a4062865113620ab4326403380660852062c325060e051c4dc40338066031406482b9048221ca062c0c5025e0c3407a863102a213c427b889081eb032415c824103b1031606482b9082a10340a9841f02ae054409a80c503b208dc19681750fae1f640c781250f69031606482b9018a1054206841f02ae18b4196817504821f7a062c2b9019200cc10180c5039a0a940aa8157046e07643ed87df0fba18d417c831b084a16742c9853f02a222b4097830d1116094c31840c58f9221cc0ff82368067032420d840d02a2028401980c501ea08644df8307046e121412540f581ea0314064815d8b2e006400f80c681eb031401981d30192007c19784a907ba0fa44dc82f5014226fc4e180f5029b1a74181866081eb03d435e866d0d720c6c1da83e507f903d60a98157063a0cf42ce89990b5a147a062c03303a603242e080c50ab2106c2068151090a090415e80f4818b16f41968033081a054c0aa8151018a092c11185310bc1031606281d300660534196841b081a121428184810a2226e20a6c32d02a203d40a6821b0959053643e81e3110100ce0f58629057a0cbc0a981d3117a054445781eb02ae0a0414e829b006615a424e81ae806700cc0ae814d0862235c26c88da835f13ac0d788d48497232c123c1e31159089618a89b88433028409b421582a6055c20441eb83a607aa108c325040f0c1c4dc41eb83d6156406481fc83ff0c941a589b883fb062c12041eb918e07660a988bb02a222b40c7812b1095074e0a98157054a10220e5c2250af6030a0e4c36d075506ee1fa81ba81f70bec07d8340838311ec108409785120a144a04061914e0a1c450404388ae054420d80430b2e1252021c1c100c2086c2d5823b047e0c140e94011812e010c0084143828606f6170813683070c241ba401588c2085c05381828023005400841b7802a08620d1c0150495032e00a80ca81db005407641a1802a0e520ccc0150429030e00a80c282eb00540ec40db802a068a013c015004d02062268055033200bc040842b01b5037e06f85d8810f06840434067836a019a0b2c005104e1fb412c8848828f0f74176814105ce047409a412d87ce051a081c5030a6d0376115853681b303740a140ad80aa0932054c491091a1da203cc3df073100d61da83428043005405680a880370ed41fe401582ca00541348129023a049c18a827300420d7401a8103003619ca01ac07900420d8427081cb077e0ecc06c889b11f223ac1e786a28037008400d836106be23a447a884f11be23f401882ad0852157a00ac07902ea05940108015068a17344cd80350a6e040a01ac9b10379008603c8035003605140b2861d07c600840ad81650c4e160400dc0150d16059403c80210d1e1a4c34f801b077210e42e58999087601b4331868101820b7200dc01502ca1a7c00a851b0d26006c1f88079025a0b7405b868f07c60fdc2e585b7036e07241d5401b802a1a0434983f100da181c29e8015003601e409683f707ca0f8c16c869a825b005409641cb802a09c429b41c9802a123434f4163874623e20adc15b0c0d039611980ea819f058c21d401588020052042c53501c901be1f7843a80bb02bc0fe405389a6063c0ce894c809f159c0ff818d0a750096191820680430fbc1f586b2802b00541df8298802b008411a81eb002a0c9c12382e5009d0056010805309e60084166808f046a104c205801b002a072c0e4816f00de2752010c0cf0a6a0214067834f0036009400a8021045a017414c80e7081605ac1d6807908260594157847301e5033e0b280ce855f18ac32286490c5e11f40bdc3ef01a5033e042829901c20b740bd82d10816104c20e825b019e135423984fa819f102c20e84c0810b02140674297865614a2042c53505320eb403c80850ca61a9c1f683e5014a020a042c40b082611cc14c836106be) (q (ReplayFast.packedGroup 6 0x62c11f802f8666040c4dc4017866605d2007c15302ae054415682ab031a184c30a827b03c601a40e8400d818a00341a68349001e184c00a860d002e08a4308802d0a661892016c41b082a054c28d8497091e00ae4dc8029849620940c687fa802f188c20d840d090a183c23e8159049e26e200ac0c50c46106c20a840d045608bc30884850c1e11f40d689b902461892007c349069a0314311841b082a10340a9801302aa006400f800f090a183c23e81ad0196189412788230ff20634306822b02461842007c349069a106c20a801302aa006400f822f045218442998625092e123c00788250195003e308860d02ae054413c841b082a146c2478497001e05cc0c681930c2a216408c8146801f054c00981550032007c3fd80ca801b156c062862309fa106c20681510c260bfc006860d045608bc30884850c1e073423e861f01062604423893b0be209444cc859300de0c7c312854d0c290036309815302a200344a489230322063c0ac897b10da183c02184e50452260c14b8611091e1892006c2a9000b018430a4001800a239c12f88fb00020df41c2838711e623e4426800d11a2232403380d4801b097c47d800511ce00041c3884d070a23e41be88f3001a22dc03388d0801b00a446e8001000a239c12f88fb06fa23cc0168387109a23244618127111e131c2b4849d03f6005a000c015109a00bc3f2818b04be23ec468819f11ba065c461819d116e003c00084a11212240c015821701de0034149828f052210d409f400f887a07d41098169001e0034136826500c6083c20781db014e0602017c02f04be23ec00288e7002a2134018805e805f0014473825f11f610a44fd846d11e600b612f88fb089a0a0200ac8d104be23ec00a88c3005e23cc01688b70896049c447812b050e2372016c065007e0434016402f8502005612f88fb002a065409588dc805b039c03e4015802a22dc016800103ee2342016c015116e00fc12f88fb000a239c25288d111f206d403380e701be23cc35f8883005a272403f887703e626c40b3402d8ae202e4005401584be23ec0c8802d0bae0052016c00511ce00ec12f803911f5005600288e708520142002c005002a17fc47d402b831615944684015800a012c2f28905084e00540168041006e213431b88b7005e113c4ed85d701fa00042508903008e27ec0154047870600ae01588f28083001431b88b7118600b400a85e5120a00dc426802f089e04742b4889d093a166a01bc127000900b646e802989ee242200ac005031600b446e8015116e0674092884c802b110c014400584be23ec00288dd002a00b60cd8036802b00544798047113a013400288dd11a2097c47d888f00aa2414016827f109a230c02082eb078e240c073816280ab0054479800511ba097c47d888f087e213431b838300ae0e2c45b4047808e013612f88fb085600da023c01511e6001446e825f11f6223c01681211099005600a80378c6e22da00bc45b1139005600288dd11a2097c47d888f006e066c00a884d087e2414090889d04fe230c00b84670356092200ac00511ba097c47d88c9118606cc040400591a2097c47d8005089601cc479400591a21f9402388c30352015445b804d088610d400280cd02d623cc03581ed1106005413140558256213412f88fb033a0154278890480ab011c461825f11f6015412a8383119223ca02ac88f02be276c2eb825f0b9223ea023c25f11f6223c0b688b7032209bc095884d00aa0a24007800d008e21dc278890502be15a42b6849d054605dc0568639040603240638882851305b445b825f11f60644137842b111e282c48289dd02bd09be0d98255825621320d9c25f11f60e0c1c488f311f20e3c000825f11f60ac412a416d91a2013422181b302d609bc0b64073889a111c461890300e606a42b2407d80fa23e2143c19b06b50a0646488c284c70e9c481425f89e6242212ac4a1120506f618a8450810f06f409e4005800a021a11bc4d1046d093e00287e8849700143f54225800a1fba104c2fd04a90166104805884230c8c1f940cd800a033201ec31b07a60f541d4803d0b7e0b5c22a41d9865a18520d6c15502ae140c19582f280bb0c4402e418581e209cc112417b82a608444a1819112c904e613880c481eb106c20a8138818b07f40698617018a0cdc312832f0c2a0ccc308826901f226fc05083150c3e01bc300858901ea11ec22884b3097e035c30940f580de18044e282b30802183a069c0c5065e07f406980c502f619c407a860106660cdc330807b0d3905ee25f818481eb16240fe80d30d2a0614259867f048a093c13480f9018a100432882fd04c603d431a81d902f606b20ecc1fd019210040c280c503b2092a0c2c0d303fa031434a831508a205ee23d83bd06660cdc0bd40d3818a034c0a28333065e0cdc13986770cce1a1435c82f7054e22c42ce899904bd035e15382450a25034e06980c503fa061206ac9b71185034e4df80a1018a07f406480d705f20ccc06988d30a4e08f2069c0c5066e0ccc06980d50c95035e18b83410b4214ac2ce899906660cdc2c080d684fb0ed418c83ed07f905ee34e817b0cc1097e03d866681af1ae433683b501ad061619b818481eb03d433882ab0cdd094e33f831f0cc107f628081fc830b1a5435c89b10b7219da069c0c506520c5c0c280d30d3a) (ReplayFast.packedGroup 6 0x1004364803f0e120c1c04582010de100fe01286d9064e060a012c7070e160fbc01f86f9004a1c2420086c9039a26c437380470de2012e2e286fe808f0b7405b82da804b1c2c1f782730dce0bdc20086c904e61b9c101870b091e009424d8810807f1c2c383806f0c02266c0238709010600fa023c047010a1b22023c7070e1626fc05083ef01a21b9c17e81c10125009624781cd004a00c412280b705ba1bc2021c02b0e1501061348101137e0d5c01a80ab003100fe20086c8807b11f418083b303dd007e082801e80770c140724005815602cc0024039839a00c2010c0b104ce0414080813705c200e409e81430226008400c4039817e02f40024037828a04c201ac333002604f2019c537001100861ed802080572854014c9bf04d200042cb402782160252011c0b906360ed40a283ed007a0ff401a82d703e2172a00bc01707aa01d2010c0210b52027a008c2f902fd0006000801080430004010401f800206da00cc00103410056000819880270004061400d8002036a002c0270003003427b800502a600040a8804f09e60036000800502f613e410c4001801a000400281d2801b003400a8000801b000409c8029080200ac32880230cc2073434c830109fa001420d840d0026055400c801f0066140c19b823701da003433f8671090a091423e8083101a2302019c02b0c2e008c0a640318646268a011c02b0d32185c00281530026055401183330442072c05b848713e500a6000802b0d2a0056002840100b500360d7825280030014006802b0c6a00c430687df00020c5c18c80150051000600084010c51000601586350062183400680d30c860bec1a0859d000a1f740a888ad0fb60774000859303c207fa000c0310c1a00340198633000a054c45d88d305160a0c00084e3118d00c60158635001a00140aa8151042a00c4316831b00ba18a40e685630fb61f742cf899b0272190c04d80b1061a091c2038630806300140aa815105f201743144029806618ca006c63f000a05540a88029016e00ac31a81450c1a085402e862d0c520734006822307ea0c5418685170c8618c431985c50c75003618d800d0c8d00a60028029040e18d2014c0290b2e191c27f863f000a10540a9841f028a0c7430680af042a061416e862d0c66135431e84c500da221c40b89410c1201642d240298c7e00140158635028a00a4074402b800a081a014c087023204ca006c07b09262692002c005082a10340a98151005608d40188037001a11cc014400d8062106c20a8005005608b424c8233046a1034314862d092207f4242800d0c8500de0158329000a039c015823303fa038c206841b090a0e641ed80d88063106c20a8005005608b424c8233046a10341a7834d069207f424280370062039c07189b9081a106c2428078806f190c314862d08fa124441f89b88063054c0a884f301e500b623e802e805700b4200802a805f0ecc1f288ee8057001420d841501ea075424c8239094e137c015402d800a10042dd841b081a00b411c802b0272121413380b1023a021c2ff80e104d500ae047802a805b054c0aa80c1044d00ae169814e8053014c2698913032e24d200bc323030d005618889b8801f0ef413b400b87ca029404a4005818a002c0078699002a140c00b8335000a004c0aa8019003e03b44dc867b05ea0c4435a83bd028a00cc3448319054e083419f401782ba0056200800b018a003c34c800501e21a6435e8995028a1ad2007c00b018a106c20a8153002a190c00b86bd005208ec1938495091a0c1c007802a8053031400580170d7a00543218305045219ac194800f0059005e18381ac802b03140058329082a10340a9841f02ae0c1c4d882cd081206b44dc84c10cf61ac426a86890d7a13140b2400b8802002c00a823d018a103420d8485000a00241f283bd00520bec0a28033120211f400b40298ca20c0423e88ef0902123434e400b802a090411e80c5081a106c242800501ba002c328869507ca0ef404185fb0a7a1a441f583f68017140c19a89b905ea08dc002801708fa002c18c8685077a05141f681ee801711f428183351372055400f8019002603b411b82030316001420a8153029600a40a2824d0b2e182c34282d304360a9c4e9897d091208744a38977091607ac1b8800a80530bd427e8151116a1f8c1a080fb0b3e0f944cd86770a16082412e81df111a04bc43a40178caa193c1f2814504f90056183832913720f7400a81c4801f0d3c0074015818a103420d8229090a0ca40a981ad13720f741688015002e11f432d854b043612340144017849e1fe40c68822802b0f74114822b0c8e18a42a5847d043601c2006c47d131d0016002800d0c2e0d1c1a5834f002a1834007c15313720f7440082250282063c08f87c6801b001415280c5001a0c6418d831d0c2a18443128597142a0fd410d829500ed003631182fb067e167c4cd86230802183c041861e800b0314006800f02ae0544002810704f1001600286130c4600bc30b400f801e18340628623001a185c00981550032007c17082e7062208f40768613002e1854017c319054e06e430d401782ae0aea007c00d0316090418880c5001a062c11f8617001e00bc20a840d083e055c0a88225124605d415581d8801f00340c5823f0482185c20a840d083e055c00780311052005a018c0c5001a))) (q (q (ReplayFast.packedGroup 6 0x1b1c4df80a104b61bdc24d823d007200bc408825106a9000e00180230042004c08289b10036009c005830713860ca416881f901d6162c00f80ab000a0e3411d8019008a012c515400b8026003c1da83ef07c6002c067875a804f004c00783b3004d006e19c80130035009e1f783e30016033c36e401b893608f429b89ec8007008c010800107de0f0400d802d04d203e44d88027137e004c00783e304b608f41da83f70b9a06241e584b3037a0e4c001825902522542016c3e300260fbc12d80490da9006e009800f07de0f8c18e82f70036004c00782f7020a26fc055801904d2040400283ef07c6014c0ad8179009e130c15f81170541004e082802d021e004c00c402d866600d40a08101003e0f6402d4023804226c41f6802d004600dc1f68001001e018c1e083e3007e002c09683b501f2162c37e403f87da000438883b501720fdc2e584910b6e01643d0403784b61bf43ae849b047a0ed424883bf12c5008e01f80410dfa1dec011879e805b00041e083ed020a0f8c4d8805100aa00dc28b802d07b6003c031831b00ca1b3c38881b9039a025425c800b025a095c2fc805d075a15f423d804d073101964d880510035018e36f80230edd00de1f180631362014401b406387c6018c00583b502361bd201bc711006e1e32031c9b100a21bb401b8772805b145c08a802c80ab26c4028833900020fb41f1804104d226fc013800f01f204040508005093608f4031831b07f60514367805709221bd402a817d0d85018e19c823d07c61b7c1da8145036208c412c88ac8087010c0364057839a0bdc1538057005e035c2cf84b3138a07a40de4061800e1c9a029c2a700a50136050803880770f941f18760801f003c026806313621d1c12d874b00c2020c01d872480c3003c02689b10e8e096c3a583e500c1018e200804d001e26c4023874680c30fb40b8404d809a01844d8800f08021ca400a802b0ef10186030804d837e0132030c9b1001e1dec0378601133601843bc808308021ca2030c271009b10044d8800f009a1b8c362825b002a1baa026c04d1362003c01581a70e5200543bc404d809a0182023c2d104ea08ec19481f9020a270c2c580ab099e006402283db145613cc07f804680c326c4007877b06061ca2022c119040a28aa01ec739002a1e9a007c021001d00e617c81e4801f00f40a2800f00c6003c01e814504e600ac37686e507de0f8c024400f807a051400789b10da1003e200803d028a02644d886c5001e1bb4018ca15021e165c1fa8503037602741f083650822105c2658038801f07341f7831b092601ec01886030c0a182405b80bb0a86160c2a282dd04160cfc00786e102e60a1445983d10dc900f6200803d00c20114031c2730da1011613986c5008a16744cc806f00561bb2030c03d002e09cc39282f90056018201ec401136200f436286eb0da2020c2a38044807b26c400b874b007a1c92030c9950e99017e08885b080bb15d40f3405b85c603da02cc3af039100a605b8028804f0c540e7802680af16242cf802e80ab056448d4053863a087a028c2f905ee1cb2027c06f0da5005624880148093056c03d403d87da00f200dc1450035011618d8562805f0be4458402782de0124022809080470ef400540018002096c007400d88fe0032000c00f0002008c01587ab08021cec02083030ec9008e0078001004e051401180410ead008e01580230f31009e0078041004e100411e802e805312444fc402787ea0cdc00780290281007e0808134801f003c00084010e7a009c3d683030ece00fc00f4027834e007e00784010e7a1e5c17c87a90002051401387a90f2e005c00f8766804f26543d6402386061004399400f801e0ce401f804e801f003c0138023003e1eac18e89b10efa01440dc87a280a326c43be82a7055a1e1c0d1871e805b00d41ec81010aed003e0168027000205141f282fb076a05fc200800e805b007c011402780a2008e01180010eca10042a0873a804700b4000802700460002013c145012e009a011c3f50a2e014c18d802280a7051417d8097068101463ca80510e660054246801f0f3101463ca8001076a0fb405a877500161e42027c02d080201361688307065203ac1a9823b138604144d8858b0156133c080801907b600145158089009701ac2798047877e02340e34043937a0252016c001005a1d5a01fc9c3020a162c0558101003200d201cc499094d00be24d80a9119900b620085410e65009e29c81610ed1008e18c87508027004c2b940178922008a00ac3010059003e39f83ed001d001e1da80168003009c0218401004e000401786f904e61b9c00382a70de2005411e4007805e1be400386c8805f096c013c4010e121b2401786f908fa1c1c01383b302921c2a017c7090e0e1b24180847d005e069c385402f891a00ba012c4930071001e18e813a8003001c01286f9142a165c013870904d200044df402787ea145c378801f0db226c402586e6804b001c19583070145001e383870b004a1b6401f86f90666009c384850104d20d5c18a801504e6040400980350032075c19d82f30bfa001a013c0270d920fbc4d886e7063a011c37882a70dfe12e410e40478666045415f86ff05f6025425c85f10bee266429281090986070c14f86c1048605641568260804f0c7405a86ff004e1b9a01fc70b0e0e) (ReplayFast.packedGroup 4 0x10c3a9400d860e004400e4009800600142848007001a00cc0048011002a005c1f8806d0c02266c04a84010172006200bc003080215043a1401580061e2c00d878480230b4418380eb022a005c16e400d80061c3c2418601034a1c02002c003000a1dac015876d04b61d644df800b0ea60b7400689ee800b000c00f8023000e00143d784010e82073405c8211098613143c4832f022a0afc00a829f00be045c0084005800626fc0508269020203e42008005001a009400583030e5d0096001874300ae1e2a006c117001a0052011c003004600943d784010b190096001825b0f3a000c20083030e69008e00181a700561e6a00fc0030db6000c386802b0e1e0c8c12d86fb0906002c30286f30b06100416e80290d95006e2a480948033000c3d28003004a1cda00bc9c301fe0ada00ac11505d100461718010800710040014011800a04da007c00f0e91003627084db08ee00341e1400b85ee014a001c003000f008400980308007005c00a800b0026000c01089b1008e00641da814500c2001c01d8010802f002c0098003007a1d8a00ac00b0026000c01086c70dae0054381400b8016004c007800304b6005c00c82f7028a265200cc75506061cc200bc763002e1e4a005c013001e000c01087050dae01ec30485450c022714249832309fe)) (q (ReplayFast.packedGroup 1 0xc395878106061ba2002c003001200343ac80050ea6001c005876c800b000c0028509001a002436d84cd006500360018009000a1d7c0d3876d001a) (ReplayFast.packedGroup 0 0x840008013000a000c4d8800e800726c400280070802)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16005 : (runProg 6 (evenMask 217) (s16005,get4 s16005 0) p16005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h56 h64 h76 h78 h79 h80 h102 h103 h108 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s16005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6448 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1146,(R (R Z2461 u44 44) u64 64),Z3882⟩,⟨⟨(R Z165 u12 12),(R Z7077 u80 80),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1360,(R u102 Z2777 102),Z4472⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R Z7482 u64 64) u80 80),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,(R u29 Z1509 29),(R u109 (R u93 Z3141 93) 109),(R (R Z4884 u106 106) u112 112)⟩,⟨⟨Z983,(R Z7726 u64 64),Z983,Z983⟩,Z1824,Z3538,(R Z5646 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6512,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1195,(R u113 Z2521 113),(R Z4032 u112 112)⟩,⟨⟨Z247,(R Z7320 u24 24),Z247,Z247⟩,Z1410,(R u56 Z2841 56),(R (R Z4564 u100 100) u106 106)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z7516,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u29 Z1566 29),(R Z3235 u64 64),(R Z5410 u112 112)⟩,⟨Z1016,(R u39 Z1982 39),Z3617,(R Z5788 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6681,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1253 u120 120),(R u113 Z2557 113),(R Z4296 u112 112)⟩,⟨⟨(R u79 Z334 79),(R Z7414 u80 80),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1450,(R Z2997 u106 106),(R Z4793 u107 107)⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z7576 u24 24),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,(R (R Z1630 u24 24) u64 64),Z3331,(R Z5501 u112 112)⟩,⟨Z1034,(R u45 Z2084 45),Z3708,Z6012⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6817 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1329,(R u113 Z2614 113),Z4378⟩,⟨⟨Z389,(R Z7444 u80 80),Z389,Z389⟩,(R u93 Z1484 93),(R u124 (R u108 Z3084 108) 124),Z4826⟩,⟨⟨Z920,(R Z7662 u24 24),Z920,Z920⟩,(R u113 (R u65 Z1701 65) 113),Z3424,(R Z5570 u106 106)⟩,⟨Z1102,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3826,(R Z6308 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6464 u24 24),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1167,(R u113 Z2507 113),Z3886⟩,⟨⟨(R u76 Z175 76),Z7165,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1370,(R u56 (R u39 Z2790 39) 56),Z4506⟩,⟨⟨Z528,(R (R Z7488 u64 64) u80 80),Z528,Z528⟩,(R u93 Z1530 93),Z3158,(R Z4892 u107 107)⟩,⟨⟨Z988,Z7810,Z988,Z988⟩,Z1837,Z3564,(R Z5700 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z6532 u64 64),Z35,Z35⟩,Z1229,(R u49 Z2525 49),Z4254⟩,⟨⟨(R u78 Z275 78),(R (R Z7342 u24 24) u64 64),(R u78 Z275 78),(R u78 Z275 78)⟩,Z1415,(R u49 Z2895 49),(R (R Z4656 u106 106) u112 112)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z7540,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,(R u93 (R u79 Z1582 79) 93),Z3259,Z5432⟩,⟨Z1020,(R u39 Z2001 39),Z3632,(R (R Z5855 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6704,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1286 93),(R u49 Z2577 49),Z4312⟩,⟨⟨Z353,(R (R Z7425 u24 24) u80 80),Z353,Z353⟩,(R u124 Z1454 124),(R Z3023 u60 60),(R Z4807 u107 107)⟩,⟨⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R Z7587 u64 64),(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R Z799 u12 12) u14 14) u15 15)⟩,Z1641,Z3351,(R Z5516 u112 112)⟩,⟨Z1040,Z2156,Z3756,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6833,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1342,Z2626,(R Z4404 u112 112)⟩,⟨⟨(R Z400 u80 80),(R (R Z7452 u64 64) u80 80),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u93 Z1489 93),(R u124 Z3089 124),(R Z4833 u112 112)⟩,⟨⟨Z931,(R Z7680 u24 24),Z931,Z931⟩,Z1736,Z3488,(R Z5576 u107 107)⟩,⟨(R Z1119 u24 24),Z2382,Z3857,Z6384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6477 u24 24),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1177,(R u113 Z2512 113),Z3994⟩,⟨⟨(R Z190 u100 100),(R (R Z7201 u64 64) u80 80),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1391,(R u56 (R u39 Z2797 39) 56),(R Z4530 u107 107)⟩,⟨⟨(R u76 Z541 76),Z7495,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u93 (R u78 Z1534 78) 93),Z3199,Z4903⟩,⟨⟨Z993,Z7846,Z993,Z993⟩,(R u102 Z1963 102),Z3585,(R (R Z5732 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6560,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1239,(R u49 Z2531 49),Z4262⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z7402 u80 80),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,(R (R Z1438 u12 12) u60 60),(R u113 Z2934 113),(R Z4686 u107 107)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z7544,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,(R u93 Z1592 93),(R u124 Z3291 124),(R Z5457 u106 106)⟩,⟨Z1025,(R u39 Z2037 39),Z3647,Z5956⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6793,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1309,(R u49 Z2589 49),Z4326⟩,⟨⟨Z364,(R (R Z7432 u24 24) u80 80),Z364,Z364⟩,(R u124 (R u76 Z1458 76) 124),(R u124 Z3032 124),Z4813⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7635 u24 24),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1653 u80 80),Z3357,(R Z5526 u107 107)⟩,⟨(R u93 Z1070 93),(R Z2212 u44 44),Z3763,Z6184⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6876,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1348,(R u124 Z2669 124),Z4426⟩,⟨⟨(R u65 Z434 65),(R Z7457 u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1497 93),(R u124 (R u108 Z3094 108) 124),(R Z4843 u107 107)⟩,⟨⟨Z936,(R (R Z7687 u24 24) u64 64),Z936,Z936⟩,(R (R (R Z1812 u100 100) u103 103) u107 107),Z3500,(R Z5593 u112 112)⟩,⟨Z1132,(R u45 Z2394 45),Z3873,(R Z6404 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6488 u24 24),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,(R u113 Z2516 113),Z4008⟩,⟨⟨(R u65 Z226 65),(R Z7298 u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1406,(R (R Z2836 u103 103) u120 120),Z4546⟩,⟨⟨(R u76 Z593 76),(R Z7506 u24 24),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u29 Z1554 29),(R Z3209 u110 110),(R Z5368 u112 112)⟩,⟨Z1003,(R (R u102 Z1974 102) u110 110),Z3596,(R Z5742 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6664,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1249 u120 120),(R u113 Z2553 113),(R Z4276 u100 100)⟩,⟨⟨(R u39 Z310 39),(R (R Z7410 u64 64) u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u124 Z1446 124),Z2965,(R Z4706 u112 112)⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z7559,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,Z1606,Z3319,(R Z5493 u106 106)⟩,⟨Z1030,(R u56 Z2047 56),Z3682,(R Z5984 u24 24)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6802,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1322,(R u113 Z2604 113),Z4362⟩,⟨⟨Z382,(R Z7439 u80 80),Z382,Z382⟩,(R u29 Z1473 29),(R u124 Z3080 124),(R Z4820 u107 107)⟩,⟨⟨Z894,(R Z7643 u24 24),Z894,Z894⟩,(R Z1658 u80 80),Z3395,(R Z5537 u112 112)⟩,⟨(R u93 Z1083 93),(R u109 Z2318 109),Z3797,(R Z6300 u80 80)⟩⟩,⟨⟨⟨Z160,Z6951,Z160,Z160⟩,Z1354,(R u113 Z2720 113),(R Z4452 u112 112)⟩,⟨⟨Z459,(R Z7466 u80 80),Z459,Z459⟩,(R u29 Z1502 29),(R u124 (R u108 Z3098 108) 124),(R Z4853 u107 107)⟩,⟨⟨Z960,Z7702,Z960,Z960⟩,(R (R Z1817 u103 103) u107 107),Z3528,Z5606⟩,⟨Z1137,(R Z2457 u44 44),Z3877,Z6432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6452 u24 24),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1148,(R u49 Z2492 49),Z3883⟩,⟨⟨(R Z166 u12 12),(R Z7080 u80 80),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1362,(R u102 Z2780 102),(R Z4476 u100 100)⟩,⟨⟨(R u78 Z491 78),(R Z7484 u80 80),(R u78 Z491 78),(R u78 Z491 78)⟩,(R u93 Z1527 93),(R u109 (R u93 Z3147 93) 109),(R Z4887 u106 106)⟩,⟨⟨Z984,(R Z7729 u64 64),Z984,Z984⟩,Z1828,Z3540,(R Z5658 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6516,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,Z2522,Z4042⟩,⟨⟨(R Z268 u14 14),(R Z7332 u24 24),(R Z268 u14 14),(R Z268 u14 14)⟩,Z1411,(R u56 Z2846 56),(R (R Z4568 u100 100) u107 107)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z7521 u64 64),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,(R u29 Z1568 29),Z3237,(R Z5411 u112 112)⟩,⟨Z1017,(R u39 Z1983 39),Z3618,(R (R (R Z5838 u106 106) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6683,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1254,(R u113 Z2558 113),Z4306⟩,⟨⟨(R u79 Z340 79),(R Z7421 u80 80),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u76 Z1451 76),Z2999,Z4798⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z7577 u24 24) u64 64),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,(R (R Z1631 u24 24) u64 64),Z3333,(R Z5502 u112 112)⟩,⟨Z1036,(R (R Z2133 u106 106) u107 107),Z3710,Z6016⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6819 u24 24),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1330,(R u113 Z2615 113),Z4380⟩,⟨⟨Z391,(R Z7445 u80 80),Z391,Z391⟩,(R u93 Z1485 93),(R u124 Z3085 124),Z4827⟩,⟨⟨Z923,(R Z7663 u24 24),Z923,Z923⟩,(R u113 (R u65 Z1704 65) 113),Z3427,(R Z5571 u106 106)⟩,⟨Z1114,(R u45 Z2330 45),Z3827,(R Z6329 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6472 u24 24),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1170 u24 24),(R u113 Z2509 113),(R Z3955 u112 112)⟩,⟨⟨(R u76 Z178 76),(R (R Z7190 u24 24) u80 80),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1375,(R u56 (R u39 Z2793 39) 56),(R Z4516 u100 100)⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z7489 u24 24),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u93 Z1531 93),(R Z3180 u64 64),(R Z4893 u107 107)⟩,⟨⟨Z989,Z7835,Z989,Z989⟩,(R u45 (R u39 Z1886 39) 45),Z3566,(R Z5701 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6536,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1232,(R u49 Z2526 49),Z4256⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z7390,(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,Z1418,(R u113 Z2921 113),(R Z4668 u106 106)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z7541,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,(R u93 Z1583 93),Z3260,(R Z5438 u112 112)⟩,⟨Z1021,(R u39 Z2002 39),Z3633,(R (R Z5856 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6781 u24 24) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1292 93),(R u49 Z2578 49),Z4314⟩,⟨⟨Z354,(R (R Z7429 u24 24) u80 80),Z354,Z354⟩,(R u124 (R u76 Z1455 76) 124),(R u124 Z3026 124),(R Z4808 u112 112)⟩,⟨⟨Z830,Z7597,Z830,Z830⟩,Z1643,Z3352,Z5519⟩,⟨Z1041,(R Z2159 u44 44),Z3758,(R Z6056 u24 24)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6836,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1343,Z2628,Z4414⟩,⟨⟨(R Z401 u80 80),(R Z7453 u80 80),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u93 Z1490 93),(R u124 (R u108 Z3090 108) 124),Z4836⟩,⟨⟨Z932,(R (R Z7681 u24 24) u64 64),Z932,Z932⟩,(R (R Z1762 u100 100) u106 106),Z3489,(R Z5579 u112 112)⟩,⟨(R Z1121 u24 24),(R u45 Z2383 45),Z3861,Z6388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6480 u24 24),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1179,(R u113 Z2513 113),Z3998⟩,⟨⟨(R u1 Z195 1),Z7207,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1394,(R u39 Z2807 39),(R Z4532 u107 107)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z7500 u64 64),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u93 Z1535 93),(R Z3205 u110 110),(R Z5347 u112 112)⟩,⟨⟨Z997,(R Z7848 u64 64),Z997,Z997⟩,(R u102 Z1966 102),Z3589,(R Z5737 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6564,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1241,(R u49 Z2532 49),Z4266⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z7403 u80 80),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,(R (R Z1439 u12 12) u60 60),Z2946,(R Z4692 u107 107)⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z7545 u64 64),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,(R u93 (R u79 Z1593 79) 93),(R u124 Z3297 124),(R Z5458 u107 107)⟩,⟨Z1026,(R u56 (R u39 Z2038 39) 56),Z3649,Z5960⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6795,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1315,(R u49 Z2590 49),(R Z4332 u100 100)⟩,⟨⟨Z366,(R (R (R Z7433 u24 24) u64 64) u80 80),Z366,Z366⟩,(R u124 (R u76 Z1459 76) 124),(R u124 Z3034 124),Z4814⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7637 u24 24),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1655 u80 80),Z3359,(R Z5527 u112 112)⟩,⟨(R u93 Z1076 93),(R u45 Z2297 45),Z3774,Z6212⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6934 u24 24) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1350,(R (R Z2677 u100 100) u120 120),(R Z4432 u100 100)⟩,⟨⟨(R u65 Z440 65),(R Z7459 u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 (R Z1499 u77 77) 93),(R u124 (R u108 Z3095 108) 124),(R Z4844 u112 112)⟩,⟨⟨Z941,Z7694,Z941,Z941⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),Z3503,Z5597⟩,⟨Z1133,(R u45 (R u39 Z2396 39) 45),Z3874,Z6412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6489 u24 24) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1184,(R u113 Z2517 113),(R Z4022 u106 106)⟩,⟨⟨(R u65 Z232 65),(R Z7299 u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1407,(R (R Z2837 u103 103) u120 120),Z4548⟩,⟨⟨(R u76 Z594 76),(R Z7508 u24 24),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u29 Z1555 29),Z3211,(R (R Z5376 u100 100) u107 107)⟩,⟨Z1004,(R (R u102 Z1975 102) u110 110),Z3613,(R Z5745 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6668,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1250 u120 120),(R u113 Z2554 113),(R Z4286 u106 106)⟩,⟨⟨(R u39 Z319 39),(R (R Z7411 u24 24) u80 80),(R u39 Z319 39),(R u39 Z319 39)⟩,(R u76 Z1447 76),(R u124 Z2973 124),(R Z4708 u112 112)⟩,⟨⟨(R u79 Z767 79),(R Z7560 u64 64),(R u79 Z767 79),(R u79 Z767 79)⟩,Z1618,Z3320,(R (R Z5494 u107 107) u112 112)⟩,⟨Z1031,(R u56 Z2049 56),Z3684,Z5992⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6805 u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1323,(R u113 Z2605 113),Z4366⟩,⟨⟨Z383,(R Z7441 u80 80),Z383,Z383⟩,(R u29 Z1474 29),(R u124 (R u108 Z3081 108) 124),(R Z4821 u112 112)⟩,⟨⟨Z904,(R Z7646 u24 24),Z904,Z904⟩,(R u49 (R u1 Z1669 1) 49),Z3413,Z5540⟩,⟨Z1091,(R u109 Z2319 109),Z3799,(R (R Z6301 u24 24) u80 80)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z7029,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1355,Z2734,Z4462⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z7477 u80 80),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u29 Z1504 29),(R u124 Z3100 124),(R Z4854 u112 112)⟩,⟨⟨Z967,(R Z7722 u64 64),Z967,Z967⟩,Z1819,Z3530,Z5607⟩,⟨Z1138,(R (R Z2458 u44 44) u64 64),Z3878,Z6436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6456 u24 24),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1160,(R u49 Z2505 49),Z3884⟩,⟨⟨(R Z167 u12 12),Z7087,(R Z167 u12 12),(R Z167 u12 12)⟩,Z1368,(R Z2782 u120 120),(R Z4494 u112 112)⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z7486 u80 80),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,(R u93 Z1528 93),(R u109 (R u93 Z3150 93) 109),(R Z4888 u106 106)⟩,⟨⟨Z985,Z7761,Z985,Z985⟩,Z1830,Z3542,(R (R Z5688 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6520,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1198,(R u49 Z2523 49),Z4046⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z7339 u24 24),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,Z1413,(R u56 Z2852 56),(R (R Z4572 u100 100) u112 112)⟩,⟨⟨(R u76 Z605 76),Z7523,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u93 Z1580 93),Z3245,Z5418⟩,⟨Z1018,(R u39 Z1984 39),Z3619,(R (R Z5846 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6684,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1255 29),Z2575,Z4308⟩,⟨⟨(R u79 Z343 79),(R (R Z7422 u64 64) u80 80),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u124 Z1452 124),Z3018,Z4800⟩,⟨⟨Z797,Z7582,Z797,Z797⟩,(R (R Z1632 u24 24) u64 64),Z3339,Z5508⟩,⟨Z1037,Z2146,Z3719,Z6024⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6820 u24 24),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1335,(R u113 Z2616 113),(R Z4394 u106 106)⟩,⟨⟨Z395,(R Z7447 u80 80),Z395,Z395⟩,(R u93 Z1486 93),(R u124 (R u108 Z3086 108) 124),(R Z4831 u106 106)⟩,⟨⟨Z925,(R (R Z7677 u24 24) u64 64),Z925,Z925⟩,(R u113 (R u65 Z1705 65) 113),Z3430,(R (R Z5572 u107 107) u112 112)⟩,⟨(R Z1116 u24 24),(R u45 Z2332 45),Z3830,(R Z6344 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6473 u24 24),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1172 u24 24),(R u113 Z2510 113),Z3986⟩,⟨⟨(R u76 Z181 76),(R Z7197 u80 80),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1380,(R u56 (R u39 Z2795 39) 56),(R Z4526 u106 106)⟩,⟨⟨(R Z536 u12 12),Z7490,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u93 (R u78 Z1532 78) 93),(R Z3181 u64 64),(R Z4896 u112 112)⟩,⟨⟨Z991,Z7844,Z991,Z991⟩,(R u109 (R u102 Z1906 102) 109),Z3581,Z5707⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6552,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1235,(R u49 Z2528 49),Z4258⟩,⟨⟨(R u78 Z284 78),(R (R Z7399 u24 24) u80 80),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1424,(R u113 Z2928 113),(R Z4670 u106 106)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z7542,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R u93 Z1590 93),Z3261,Z5442⟩,⟨Z1022,Z2030,Z3639,(R Z5862 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6791 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1304,(R u49 Z2579 49),Z4318⟩,⟨⟨Z358,(R (R Z7430 u24 24) u80 80),Z358,Z358⟩,(R u76 Z1456 76),(R u124 Z3029 124),Z4811⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7622 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1647,Z3353,Z5520⟩,⟨(R u29 Z1044 29),Z2207,Z3759,Z6064⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6838 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1344,(R Z2652 u60 60),Z4418⟩,⟨⟨Z406,(R Z7455 u80 80),Z406,Z406⟩,(R u93 Z1492 93),(R u124 Z3091 124),Z4837⟩,⟨⟨Z933,(R (R Z7684 u24 24) u64 64),Z933,Z933⟩,(R u39 Z1770 39),Z3495,(R Z5580 u112 112)⟩,⟨Z1122,(R u45 (R u39 Z2384 39) 45),Z3866,Z6396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6484 u24 24),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1180,(R u113 Z2514 113),Z4002⟩,⟨⟨Z218,(R (R Z7237 u24 24) u64 64),Z218,Z218⟩,Z1396,(R (R Z2834 u103 103) u120 120),(R Z4534 u112 112)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7501 u24 24),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u93 (R u78 Z1536 78) 93),(R Z3207 u110 110),(R Z5353 u100 100)⟩,⟨Z998,(R u102 Z1969 102),Z3591,(R (R Z5738 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6568 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1244,(R u113 Z2551 113),Z4270⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z7406 u80 80),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,Z1444,Z2953,(R Z4702 u112 112)⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z7556 u64 64),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,(R u93 Z1594 93),(R u124 Z3303 124),(R Z5459 u112 112)⟩,⟨Z1027,(R u39 Z2039 39),Z3651,(R Z5972 u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6798,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1316,(R u49 Z2591 49),(R Z4350 u112 112)⟩,⟨⟨Z371,(R Z7435 u80 80),Z371,Z371⟩,(R u29 Z1468 29),(R Z3051 u107 107),Z4815⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7641 u24 24),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1656 u80 80),Z3363,(R Z5535 u106 106)⟩,⟨(R u93 Z1077 93),(R u45 Z2299 45),Z3793,(R Z6248 u24 24)⟩⟩,⟨⟨⟨Z147,(R Z6941 u80 80),Z147,Z147⟩,Z1351,(R u113 Z2708 113),(R Z4442 u106 106)⟩,⟨⟨(R u65 Z446 65),(R (R Z7460 u64 64) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1500,(R u124 Z3096 124),Z4848⟩,⟨⟨Z957,Z7697,Z957,Z957⟩,(R (R Z1814 u100 100) u103 103),Z3505,(R Z5602 u107 107)⟩,⟨Z1134,(R u109 (R u79 Z2424 79) 109),Z3875,Z6416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6491 u24 24) u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1190,(R u113 Z2518 113),(R Z4024 u106 106)⟩,⟨⟨(R u65 Z233 65),(R Z7305 u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1408,(R (R Z2838 u103 103) u120 120),Z4550⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z7511 u24 24) u64 64),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u29 Z1557 29),(R Z3233 u64 64),(R (R Z5377 u100 100) u112 112)⟩,⟨Z1005,(R (R u102 Z1976 102) u110 110),Z3614,(R Z5746 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6672 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1251 u120 120),(R u113 Z2555 113),(R Z4290 u107 107)⟩,⟨⟨(R u79 Z328 79),(R Z7412 u80 80),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u124 Z1448 124),(R u124 Z2983 124),Z4730⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z7567 u24 24),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,(R Z1627 u24 24),Z3324,(R Z5497 u107 107)⟩,⟨Z1032,(R u56 Z2050 56),Z3686,Z5996⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6807,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1327,(R u113 Z2612 113),Z4370⟩,⟨⟨Z385,(R Z7442 u80 80),Z385,Z385⟩,(R u29 Z1477 29),(R u124 Z3082 124),Z4824⟩,⟨⟨Z906,(R (R Z7651 u24 24) u64 64),Z906,Z906⟩,(R u49 (R u1 Z1675 1) 49),Z3418,Z5541⟩,⟨Z1095,(R u109 Z2320 109),Z3800,(R (R Z6303 u24 24) u80 80)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z7068 u80 80),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1357,(R u56 Z2749 56),Z4466⟩,⟨⟨(R Z483 u12 12),(R (R Z7478 u64 64) u80 80),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u29 Z1505 29),(R u45 (R u29 Z3115 29) 45),Z4858⟩,⟨⟨Z970,Z7723,Z970,Z970⟩,Z1821,Z3531,(R (R Z5638 u107 107) u112 112)⟩,⟨Z1142,(R Z2459 u64 64),Z3880,Z6440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6460 u24 24),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1165,(R u113 Z2506 113),Z3885⟩,⟨⟨(R u76 Z172 76),(R Z7116 u24 24),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1369,Z2787,(R Z4496 u112 112)⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R (R Z7487 u64 64) u80 80),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,(R u93 (R u78 Z1529 78) 93),(R u109 (R u93 Z3151 93) 109),(R (R Z4889 u107 107) u112 112)⟩,⟨⟨Z986,Z7789,Z986,Z986⟩,Z1834,Z3543,(R (R Z5693 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6528,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1200,(R u49 Z2524 49),Z4048⟩,⟨⟨(R Z270 u38 38),(R Z7341 u24 24),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1414,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z4584 u100 100)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z7531,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u93 Z1581 93),Z3246,(R Z5424 u106 106)⟩,⟨Z1019,(R u39 Z1996 39),Z3620,(R Z5852 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6685 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1281 93),(R u49 Z2576 49),Z4310⟩,⟨⟨(R Z349 u103 103),(R (R Z7423 u24 24) u80 80),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u76 Z1453 76),(R Z3021 u60 60),(R Z4806 u106 106)⟩,⟨⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z7583,(R (R (R Z798 u12 12) u14 14) u15 15),(R (R (R Z798 u12 12) u14 14) u15 15)⟩,Z1637,Z3341,Z5510⟩,⟨Z1039,Z2155,Z3741,(R Z6028 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6823 u24 24),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1341,(R u113 Z2617 113),(R Z4402 u112 112)⟩,⟨⟨Z398,(R Z7451 u80 80),Z398,Z398⟩,(R u93 Z1488 93),(R u124 (R u108 Z3088 108) 124),(R Z4832 u107 107)⟩,⟨⟨Z930,(R Z7679 u24 24),Z930,Z930⟩,(R Z1735 u38 38),Z3471,(R Z5575 u107 107)⟩,⟨(R Z1117 u24 24),(R u45 Z2335 45),Z3854,Z6372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6476 u24 24),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1175,(R u113 Z2511 113),Z3990⟩,⟨⟨(R u76 Z184 76),(R Z7200 u80 80),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1388,(R u56 Z2796 56),(R Z4528 u106 106)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z7493,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u93 Z1533 93),(R Z3182 u64 64),(R Z4897 u112 112)⟩,⟨⟨Z992,(R Z7845 u64 64),Z992,Z992⟩,(R u102 Z1962 102),Z3582,(R (R Z5712 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6556,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1238,(R u49 Z2530 49),Z4260⟩,⟨⟨(R u78 Z287 78),(R Z7400 u80 80),(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1437 u12 12) u60 60),(R u113 Z2933 113),(R (R Z4676 u107 107) u112 112)⟩,⟨⟨(R u78 Z714 78),Z7543,(R u78 Z714 78),(R u78 Z714 78)⟩,(R u93 (R u79 Z1591 79) 93),Z3263,(R Z5449 u112 112)⟩,⟨Z1024,(R u56 (R u39 Z2036 39) 56),Z3642,(R Z5868 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z6792 u64 64) u80 80),Z88,Z88⟩,Z1307,(R u49 Z2588 49),Z4322⟩,⟨⟨Z360,(R (R Z7431 u24 24) u80 80),Z360,Z360⟩,(R u124 Z1457 124),(R u124 Z3030 124),Z4812⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7625,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1650,Z3355,(R Z5522 u100 100)⟩,⟨(R u29 Z1056 29),Z2209,Z3762,Z6132⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6873 u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1347,(R u124 Z2663 124),Z4422⟩,⟨⟨(R u1 Z408 1),(R Z7456 u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1495 93),(R u124 (R u108 Z3092 108) 124),(R Z4839 u100 100)⟩,⟨⟨Z934,(R (R Z7686 u24 24) u64 64),Z934,Z934⟩,Z1789,Z3498,Z5586⟩,⟨Z1124,(R u45 Z2385 45),Z3868,(R Z6400 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6485 u24 24),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1181,(R u113 Z2515 113),Z4006⟩,⟨⟨(R u65 Z221 65),Z7285,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1402,(R Z2835 u120 120),(R Z4536 u112 112)⟩,⟨⟨(R u79 Z555 79),(R Z7504 u24 24),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1553,(R Z3208 u110 110),(R Z5358 u112 112)⟩,⟨Z999,(R (R u102 Z1971 102) u110 110),Z3594,(R Z5741 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6596,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1248,(R u113 Z2552 113),(R Z4274 u100 100)⟩,⟨⟨Z300,(R Z7409 u80 80),Z300,Z300⟩,(R u76 Z1445 76),Z2964,(R Z4704 u112 112)⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z7558,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,(R u93 (R u79 Z1595 79) 93),(R (R Z3314 u112 112) u120 120),(R (R Z5489 u106 106) u112 112)⟩,⟨Z1028,(R u56 (R u39 Z2040 39) 56),Z3680,Z5980⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6800,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1321,(R u113 Z2602 113),(R Z4352 u112 112)⟩,⟨⟨(R Z377 u24 24),(R Z7438 u80 80),(R Z377 u24 24),(R Z377 u24 24)⟩,(R u29 Z1470 29),(R u124 Z3079 124),(R Z4819 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7642 u24 24) u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1657 u80 80),Z3373,(R Z5536 u107 107)⟩,⟨(R u93 Z1082 93),(R u45 Z2312 45),Z3794,(R Z6296 u80 80)⟩⟩,⟨⟨⟨Z148,(R Z6944 u80 80),Z148,Z148⟩,Z1353,(R u113 Z2714 113),(R Z4450 u112 112)⟩,⟨⟨(R Z455 u77 77),(R Z7462 u80 80),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1501 29),(R u124 (R u108 Z3097 108) 124),(R Z4852 u106 106)⟩,⟨⟨Z959,Z7700,Z959,Z959⟩,(R (R Z1815 u100 100) u107 107),Z3506,(R Z5603 u112 112)⟩,⟨Z1135,(R (R Z2456 u44 44) u64 64),Z3876,Z6428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6492 u24 24) u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1193,(R u113 Z2519 113),(R Z4030 u112 112)⟩,⟨⟨(R Z244 u77 77),Z7312,(R Z244 u77 77),(R Z244 u77 77)⟩,Z1409,(R Z2839 u103 103),Z4552⟩,⟨⟨(R u76 Z599 76),Z7514,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u29 Z1564 29),(R Z3234 u64 64),(R (R Z5403 u107 107) u112 112)⟩,⟨Z1009,(R u39 Z1978 39),Z3615,Z5752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6676,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1252 u120 120),(R u113 Z2556 113),(R Z4294 u112 112)⟩,⟨⟨(R u79 Z331 79),(R Z7413 u80 80),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u124 (R u76 Z1449 76) 124),(R u124 Z2985 124),(R Z4789 u100 100)⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z7572 u24 24),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,(R (R Z1628 u24 24) u64 64),Z3326,(R Z5498 u107 107)⟩,⟨Z1033,(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),Z3688,Z6008⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6812,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1328,(R u113 Z2613 113),Z4374⟩,⟨⟨Z386,(R (R Z7443 u64 64) u80 80),Z386,Z386⟩,(R u29 Z1483 29),(R u124 Z3083 124),Z4825⟩,⟨⟨Z907,(R Z7654 u24 24),Z907,Z907⟩,(R u113 (R u65 Z1695 65) 113),Z3422,(R (R Z5567 u106 106) u112 112)⟩,⟨Z1101,(R u109 Z2325 109),Z3823,(R (R Z6304 u24 24) u80 80)⟩⟩,⟨⟨⟨Z164,(R Z7073 u80 80),Z164,Z164⟩,Z1359,(R u102 Z2768 102),Z4470⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z7481 u80 80),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,(R u29 Z1507 29),(R u45 (R u29 Z3121 29) 45),(R (R Z4883 u106 106) u107 107)⟩,⟨⟨Z972,Z7725,Z972,Z972⟩,Z1822,Z3536,(R Z5645 u112 112)⟩,⟨Z1145,(R (R Z2460 u44 44) u64 64),Z3881,Z6444⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16005 ok16005)
