import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s36911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 57349) (lf 57349)) (node (lf 1288063580368977934) (lf 1008923970718318659) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 101717107859607) (lf 7896107289032050409536) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 114361557975096) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 13745036271623) (lf 3227975) (lf 13745036271623) (lf 13745036271623)) (node (lf 1384489) (lf 7896107262643771342864) (lf 1384489) (lf 1384489)) (node (lf 12953559213) (lf 1044953871208480856) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 7969822192339821985828) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387275) (lf 98966985793588) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739125925) (lf 7084324430306089467934) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504384708614) (lf 11812306956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 140753059053672) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 819747502097350696) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 8264925065921484406828) (lf 3557187603) (lf 3557187603)) (node (lf 13960249484) (lf 1153055654958497812) (lf 13960249484) (lf 13960249484)) (lf 7986815033))) (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 684626315713904656) (lf 1400995) (lf 1400995)) (node (lf 3825655861) (lf 936833943771676680) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 118760544075846) (lf 5973401625) (lf 5973401625))) (node (node (lf 110510650499207) (lf 3440987) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 6346436649659320827928) (lf 92919941079177) (lf 92919941079177)) (node (lf 1564855) (lf 101164197019656) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 8560262117887677497380) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898509) (lf 963849490866397200) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709976289488437388) (lf 8264952079822667284510) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745223) (lf 828759097855115276) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648378493627318318) (lf 8560262135479863541828) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118207768879239) (lf 1008900880973791267) (lf 118207768879239) (lf 118207768879239)) (node (lf 64324987412517) (lf 7896107278036934131756) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843385361) (lf 7305649325995941199894) (lf 62127843385361) (lf 62127843385361)) (lf 17249001711))) (node (node (node (lf 11074084997) (lf 3408175) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 8264898028930557345808) (lf 125905424130181) (lf 125905424130181)) (node (lf 3825541145) (lf 1044920335768289302) (lf 3825541145) (lf 3825541145)) (node (lf 190221820510282) (lf 17181638744) (lf 190221820510282) (lf 190221820510282))) (node (node (lf 7379454317793767399556) (lf 3178857) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 7895990173451506008088) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197695665) (lf 7969741112153366380552) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 9002839861568947552294) (lf 6912794663) (lf 6912794663))) (node (node (lf 936828446616682632) (lf 864774695634100248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403519221927) (lf 6641602578033813061672) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485861384) (lf 17181032462) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7852679219)) (node (node (lf 13745439023113) (lf 95665028186147) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973625493) (lf 7379562416274619760686) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 107763145932836) (lf 1728595) (lf 1728595)) (lf 3260675))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 783705507516235792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516147) (lf 828752501791981604) (lf 516147) (lf 516147)) (node (lf 843877) (lf 8560036937906308562980) (lf 843877) (lf 843877))) (node (node (lf 11610988683) (lf 3408249) (lf 11610988683) (lf 11610988683)) (node (lf 11745452171) (lf 8265042148516679974936) (lf 11745452171) (lf 11745452171)) (node (lf 1459205866317692932) (lf 7305793433487435923464) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129453998121) (lf 140750643134532) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3556974613) (lf 819741997224189982) (lf 3556974613) (lf 3556974613)) (node (lf 97318524526737) (lf 7896026211044618059816) (lf 97318524526737) (lf 97318524526737)) (node (lf 128107668971721) (lf 82473304375316) (lf 128107668971721) (lf 128107668971721)) (lf 16443547829)) (node (node (lf 101715094446217) (lf 1008913531129298998) (lf 101715094446217) (lf 101715094446217)) (node (lf 65424767508519) (lf 8265006135112823734324) (lf 65424767508519) (lf 65424767508519)) (node (lf 134154915823812) (lf 134151559610406) (lf 134154915823812) (lf 134154915823812)) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777367054) (lf 123152819290147) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 135802505322663) (lf 963875880890449984) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 130854232637496) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 22541666230281) (lf 3424585) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174537) (lf 963849492611383312) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592311) (lf 76974940848136) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 9002839860469435924516) (lf 1876069) (lf 1876069))) (node (node (lf 10671497359) (lf 756694357259911184) (lf 10671497359) (lf 10671497359)) (node (lf 130304007577765) (lf 774706004842872862) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503909063) (lf 114358605185036) (lf 15503909063) (lf 15503909063)) (node (lf 7584194605) (lf 140753998577782) (lf 7584194605) (lf 7584194605))) (node (node (lf 47830836371463) (lf 1008898686447255592) (lf 47830836371463) (lf 47830836371463)) (node (lf 12282405043) (lf 7379508371979579588652) (lf 12282405043) (lf 12282405043)) (node (lf 16040730823) (lf 101165136543766) (lf 16040730823) (lf 16040730823)) (lf 7852466233))) (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 6641539514444890226704) (lf 29140078338053) (lf 29140078338053)) (node (lf 31339772715033) (lf 828747552983023628) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973286937) (lf 17181491270) (lf 5973286937) (lf 5973286937))) (node (node (lf 110510650499205) (lf 3375457) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104984289447) (lf 756688307798474776) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 118756383326216) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 9076843009546522525732) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225023080250851340) (lf 1008913528579162128) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 61027123585063) (lf 8264961087021922041886) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729796874309) (lf 82472901722126) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 1153052362060709992) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 94568939651116) (lf 118209782145171) (lf 118209782145171)) (node (lf 64325255864341) (lf 1008900882047959084) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513271053890756624) (lf 9076536757075279380502) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 17181884654))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 6715389541134645952528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288719529) (lf 12349300792) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338079) (lf 135255768875116) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476770955) (lf 3244397) (lf 11476770955) (lf 11476770955)) (node (lf 8560081976655523119240) (lf 7896017195049270280216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231151792) (lf 882802293115224072) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257831) (lf 936849889374634040) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 963853888912646168) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 8264916056523206393896) (lf 96218744414351) (lf 96218744414351)) (node (lf 110514274869385) (lf 7305649321597894688782) (lf 110514274869385) (lf 110514274869385)) (lf 16443662515)) (node (node (lf 48929945346057) (lf 963869282075574307) (lf 48929945346057) (lf 48929945346057)) (node (lf 134702859460757) (lf 7896107279136445759534) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728659) (lf 127554355527716) (lf 1728659) (lf 1728659)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 3473729) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 7896017190651223769104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564861) (lf 101166882185272) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 9076545771971115532324) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11610988677) (lf 3506553) (lf 11610988677) (lf 11610988677)) (node (lf 24741897609229) (lf 1008889886931681304) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646789) (lf 7674737322161552801800) (lf 1646789) (lf 1646789)) (node (lf 128108474212521) (lf 1071965574777389126) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268876947) (lf 864777994370547742) (lf 10268876947) (lf 10268876947)) (node (lf 106114751766697) (lf 8265006128515753967656) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262142083443769540) (lf 107762072190996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7986667575)) (node (node (lf 972861642219094152) (lf 963875879145439267) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 65424633159703) (lf 900818889037381684) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154915709076) (lf 13154779204) (lf 134154915709076) (lf 134154915709076)) (lf 3408145)))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1597573) (lf 1597573)) (node (lf 104464276209806) (lf 6346364587667236257808) (lf 104464276209806) (lf 104464276209806)) (node (lf 9076653869361651925142) (lf 1008916275210747976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270018969750) (lf 108864805060676) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 79790579942186610048679940) (lf 3178833) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 6420178589958019465240) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228309023) (lf 792711608869699592) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 7969876235535350530084) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222795) (lf 810737552788455440) (lf 11745222795) (lf 11745222795)) (node (lf 130304812884133) (lf 7379481342685233922078) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 134149814779916) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 9003074058645175894072) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 783720904101576748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16308953267) (lf 7084369473998944649260) (lf 16308953267) (lf 16308953267)) (node (lf 15973613766) (lf 127553416003606) (lf 15973613766) (lf 15973613766)) (lf 1693418338862694456))) (node (node (node (lf 1409392645) (lf 3375401) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 7895918111459421437968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953542169) (lf 738675560569667598) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384921) (lf 130855843250256) (lf 14564384921) (lf 14564384921))) (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716705222821) (lf 7379472332187444281368) (lf 101716705222821) (lf 101716705222821)) (node (lf 21475369022) (lf 17180983304) (lf 21475369022) (lf 21475369022)) (node (lf 1892455) (lf 891809494383247398) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015053) (lf 734173610880778264) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328842320922066958) (lf 8265006123018195828766) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57729259970569) (lf 11812323342) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946257)) (node (node (lf 118209782145159) (lf 864786796906020910) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973740197) (lf 7896017207143898185774) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712273) (lf 972874286602321942) (lf 1712273) (lf 1712273)) (lf 16510730430))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 8264916043329066860560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288703129) (lf 14496784472) (lf 106115288703129) (lf 106115288703129)) (node (lf 193520556818520) (lf 135256305746036) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1140957195) (lf 3244399) (lf 1140957195) (lf 1140957195)) (node (lf 1400875) (lf 7379517368183718068248) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 1044931879700856840) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1071957878195994680) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 14161191059) (lf 14161191059)) (node (lf 7010555477762724118670) (lf 7379481348182792060968) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906183) (lf 9076536752677232869390) (lf 128107668906183) (lf 128107668906183)) (lf 1108019665060905138)) (node (node (lf 48932092846089) (lf 1008905279020490804) (lf 48932092846089) (lf 48932092846089)) (node (lf 9002857885867424759956) (lf 963865985285799982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449555) (lf 17181212708) (lf 16443449555) (lf 16443449555)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (node (lf 100616656707719) (lf 7379517363785671557136) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564851) (lf 972878684984377400) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 891809494249029668) (lf 1876163) (lf 1876163))) (node (node (lf 17043571204103) (lf 3375485) (lf 17043571204103) (lf 17043571204103)) (node (lf 1351104630041640972) (lf 7084306415907579953182) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13490495621) (lf 8560262102494514708488) (lf 13490495621) (lf 13490495621)) (node (lf 1049465172316979368) (lf 140751448440912) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147957909) (lf 900827138461597726) (lf 12147957909) (lf 12147957909)) (node (lf 7084346957107568115856) (lf 8265105207707556298792) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8560262142083443769480) (lf 135249863294996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16577781975)) (node (node (lf 972878684850651272) (lf 1008911880586788928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 93696104703966975552176150) (lf 7379562420672666271798) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 15570698344) (lf 65426915254295) (lf 65426915254295)) (lf 3195157)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 7084234350616960499728) (lf 352291) (lf 352291)) (node (lf 1515577) (lf 10402988040) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 134153572876356) (lf 6510288983) (lf 6510288983))) (node (node (lf 79791760605869320014209030) (lf 3424599) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10920940896786378440712) (lf 7379409281792660979736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12953575583) (lf 82472499068936) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 8560181053094384680996) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745353871) (lf 864770297789153296) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488486564) (lf 6715425577628246376478) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 7231862344203410636812) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897071) (lf 8560181070686570725444) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 87421443301511) (lf 864785697394393132) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638579237) (lf 7379562415175108132908) (lf 31339638579237) (lf 31339638579237)) (node (lf 15973531790) (lf 6125057705276382412822) (lf 15973531790) (lf 15973531790)) (lf 25502318700))) (node (node (node (lf 4630683653) (lf 3375405) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 6641584550441164013584) (lf 95119098552453) (lf 95119098552453)) (node (lf 3825639449) (lf 10403086356) (lf 3825639449) (lf 3825639449)) (node (lf 15101272217) (lf 129756868477016) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379382255801213173892) (lf 3195235) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 6641611576436974796824) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744817) (lf 8560027915313891016712) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 140749300875302) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697043081) (lf 783715955561054232) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524510351) (lf 900806794409476126) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745161) (lf 118756785979406) (lf 57730333745161) (lf 57730333745161)) (lf 1657386792662171752)) (node (node (lf 7896026202252887867526) (lf 1008901980485435427) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702322573477) (lf 7379517380278345973806) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206729) (lf 1153040261929697302) (lf 15101206729) (lf 15101206729)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (node (lf 30239321546759) (lf 7084333429808762830864) (lf 30239321546759) (lf 30239321546759)) (node (lf 864792845495992472) (lf 16375832692) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140752589619408) (lf 6789149506826970382372) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 3020005381) (lf 3457393) (lf 3020005381) (lf 3020005381)) (node (lf 90068884478223274941366282) (lf 7896071238244798824472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 1107982274484158472) (lf 1630403) (lf 1630403)) (node (lf 7584161895) (lf 891820490170613828) (lf 7584161895) (lf 7584161895))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 7896017203845363302440) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455598217) (lf 1044931880103510030) (lf 114912455598217) (lf 114912455598217)) (lf 958565)) (node (node (lf 101715094462613) (lf 864791194952532022) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 8264961099116549947444) (lf 1499191) (lf 1499191)) (node (lf 16443449541) (lf 114360350015526) (lf 16443449541) (lf 16443449541)) (lf 3293449))) (node (node (node (lf 13355901063) (lf 3293509) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 7379562399781945344016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1466523) (lf 1044942876092203076) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 1098975077108449316) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750407) (lf 3473789) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318390292645) (lf 756691606333358110) (lf 97318390292645) (lf 97318390292645)) (node (lf 56630687899719) (lf 6051198665889813790732) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 1098997068146311256) (lf 16040960235) (lf 16040960235))) (node (node (lf 17044108140563) (lf 86868935335966) (lf 17044108140563) (lf 17044108140563)) (node (lf 864788446912512144) (lf 6715398563727063498796) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14027366541) (lf 7969732111551181389844) (lf 14027366541) (lf 14027366541)) (lf 7986913385)) (node (node (lf 19059081228) (lf 963880277192015939) (lf 19059081228) (lf 19059081228)) (node (lf 101717107957911) (lf 900819988549009462) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 16510222454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162391))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 90117) (lf 90117)) (node (lf 1288081172555022350) (lf 117655261069347) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 135802102669479) (lf 8265042170506912530496) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 118759604551736) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 22541129293831) (lf 3260743) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833174565) (lf 8265042144118633463824) (lf 31338833174565) (lf 31338833174565)) (node (lf 12685058221) (lf 1071984265065775208) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 8560118002699601379364) (lf 1990851) (lf 1990851))) (node (node (lf 9731956875) (lf 734170311808974864) (lf 9731956875) (lf 9731956875)) (node (lf 130303739125901) (lf 7379472335485979164702) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430052551) (lf 101164465455116) (lf 14430052551) (lf 14430052551)) (node (lf 7584194667) (lf 1099008063262589036) (lf 7584194667) (lf 7584194667))) (node (node (lf 30238650327059) (lf 864783498371137576) (lf 30238650327059) (lf 30238650327059)) (node (lf 7717953587) (lf 783720900679024684) (lf 7717953587) (lf 7717953587)) (node (lf 15839395980) (lf 90170020102166) (lf 15839395980) (lf 15839395980)) (lf 7986683961))) (node (node (node (lf 1597587) (lf 3326245) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 6198817656675055681552) (lf 1466531) (lf 1466531)) (node (lf 35737953558569) (lf 1044920334828765192) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288969) (lf 127556637229126) (lf 6510288969) (lf 6510288969))) (node (node (lf 92919001325703) (lf 3490139) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 6420223625954293252120) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819226783) (lf 107761266884616) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 8781623046772594769956) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 1008885487810928656) (lf 44531361898505) (lf 44531361898505)) (node (lf 1433647) (lf 810734801861902366) (lf 1433647) (lf 1433647)) (node (lf 48933166964745) (lf 891809492638416908) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958123) (lf 8560226107782356140102) (lf 1958123) (lf 1958123))) (node (node (lf 118209782161559) (lf 1008900885470511148) (lf 118209782161559) (lf 118209782161559)) (node (lf 64324987412501) (lf 8265042159511796252716) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192721) (lf 7969732112650693017622) (lf 62128917192721) (lf 62128917192721)) (lf 17249001663))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 756683909751963664) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115288719541) (lf 11007123492) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 134155988795496) (lf 1728667) (lf 1728667))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 128105521160329) (lf 8264925054926368129048) (lf 128105521160329) (lf 128105521160329)) (node (lf 869299194305118384) (lf 8560036922513145774088) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 1153022670817132582) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248256140) (lf 864780748853870616) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015240155279) (lf 6715389554328785485864) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614661) (lf 6125057700878335901710) (lf 114912455614661) (lf 114912455614661)) (lf 7718199347)) (node (node (lf 31337759301653) (lf 95668451278894) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702591025317) (lf 7896071250339426730030) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151123) (lf 108862657576996) (lf 5839151123) (lf 5839151123)) (lf 3293443))) (node (node (node (lf 2617434119) (lf 3375425) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 6715425569931664982032) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 516139) (lf 1044925283906158628) (lf 516139) (lf 516139)) (node (lf 876645) (lf 8707610890496253411364) (lf 876645) (lf 876645))) (node (node (lf 95117487743109) (lf 3424633) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772016811) (lf 900803495874592792) (lf 15772016811) (lf 15772016811)) (node (lf 11953940559313576148996) (lf 7674728314962298044424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047028777) (lf 936857585956028486) (lf 7047028777) (lf 7047028777))) (node (node (lf 3556941829) (lf 819744752982736926) (lf 3556941829) (lf 3556941829)) (node (lf 106114751783081) (lf 8264961092519480180776) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311039013001) (lf 90169885884436) (lf 119311039013001) (lf 119311039013001)) (lf 134706416615604)) (node (node (lf 119307280490633) (lf 100066497790006) (lf 119307280490633) (lf 119307280490633)) (node (lf 65424767508503) (lf 864790092018352180) (lf 65424767508503) (lf 65424767508503)) (node (lf 118761350267028) (lf 135251071254566) (lf 118761350267028) (lf 118761350267028)) (lf 3162383)))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 1138821) (lf 1138821)) (node (lf 855771350710796430) (lf 123156241973344) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 135801968320663) (lf 1008911877164236864) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068102) (lf 134152767569976) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999399) (lf 1008885488885170192) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592303) (lf 792710509358055432) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 9076626836764408348708) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745239183) (lf 774698303698001936) (lf 11745239183) (lf 11745239183)) (node (lf 103915728511117) (lf 6641611579735509680158) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430036103) (lf 118756651761676) (lf 14430036103) (lf 14430036103)) (node (lf 7315693613) (lf 1153040264211398712) (lf 7315693613) (lf 7315693613))) (node (node (lf 47832447049751) (lf 1008913530189774888) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 7896017206044386557996) (lf 12148170899) (lf 12148170899)) (node (lf 14027382927) (lf 108861718052886) (lf 14027382927) (lf 14027382927)) (lf 7047159865))) (node (node (node (lf 1409359877) (lf 3260711) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 6715326490739862650896) (lf 55528894341157) (lf 55528894341157)) (node (lf 3825655849) (lf 936833944040112140) (lf 3825655849) (lf 3825655849)) (node (lf 12691792317210438467608) (lf 118761215164496) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168335497) (lf 6420241640352802766872) (lf 101716168335497) (lf 101716168335497)) (node (lf 175926223028280) (lf 127552476479496) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547845) (lf 1153049058962374692) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023080250851336) (lf 79172353679376) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 61026049777679) (lf 819742001116659742) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 6051207674188580175886) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 1153055660595642472) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488007) (lf 810743593928343587) (lf 100615985488007) (lf 100615985488007)) (node (lf 64324987297813) (lf 6715425586424339398702) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078722576) (lf 1153011674626949142) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 140753999085758))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 7084324422609508073488) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115288719513) (lf 13154607172) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054815) (lf 17181802604) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 8560118005452542083208) (lf 8264952076524132401176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620231119024) (lf 891809492369981448) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577847527) (lf 972878686393663544) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 963853888912908312) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971431) (lf 6641611585233067819048) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311039013063) (lf 7969732108252646506510) (lf 119311039013063) (lf 119311039013063)) (lf 16577880275)) (node (node (lf 31337759285257) (lf 963869287243235380) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702322458773) (lf 8265042160611307880494) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 130852890460196) (lf 16309215443) (lf 16309215443)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (node (lf 100617059377319) (lf 8264952072126085890064) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548467) (lf 107763951951940) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 1153012775078117412) (lf 1892581) (lf 1892581))) (node (node (lf 774698310208405636) (lf 3539321) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964965) (lf 6346436652957855711262) (lf 59926403964965) (lf 59926403964965)) (node (lf 15369576645) (lf 8560181037701221892104) (lf 15369576645) (lf 15369576645)) (node (lf 128108541542600) (lf 1107994371796418630) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12147925139) (lf 900806791724818462) (lf 12147925139) (lf 12147925139)) (node (lf 97318390276241) (lf 7896107275837910876200) (lf 97318390276241) (lf 97318390276241)) (node (lf 7969930299079227113608) (lf 114359142055956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577880279)) (node (node (lf 972878684850667668) (lf 963875884313002048) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 93694038668630720082395158) (lf 8265105214304626065460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 13288996934) (lf 1761367) (lf 1761367)) (lf 3457297)))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 6420151563962208682000) (lf 1335331) (lf 1335331)) (node (lf 9076626847213796245654) (lf 1008923971792142422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 114362363281476) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 79791760533807327459983364) (lf 3211601) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 6641539518842936737816) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228243487) (lf 6789041405042750504968) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 9002893903664964468772) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 819744752043212816) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739076749) (lf 7895990176750040891422) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 135249326424076) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 1153051259327840312) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 87421443301523) (lf 810742501865848876) (lf 87421443301523) (lf 87421443301523)) (node (lf 16308920467) (lf 7379517379178834346028) (lf 16308920467) (lf 16308920467)) (node (lf 13960265870) (lf 130851950936086) (lf 13960265870) (lf 13960265870)) (lf 1693418338057388088))) (node (node (node (lf 2483134469) (lf 3424553) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 8264852992934283558928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362543157) (lf 828747553117241358) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509721) (lf 135253889826896) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121808009) (lf 7895981166252251250712) (lf 97318121808009) (lf 97318121808009)) (node (lf 21475369016) (lf 6125057697579801018376) (lf 21475369016) (lf 21475369016)) (node (lf 7449944167) (lf 972874287676063782) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015049) (lf 711652308504789016) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567594852366) (lf 864777997390446622) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333810761) (lf 101164599672846) (lf 57730333810761) (lf 57730333810761)) (lf 62129856913489)) (node (node (lf 6715326495144419672198) (lf 963865983540641827) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 8264952088618760306734) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206729) (lf 1107982275423682582) (lf 15101206729) (lf 15101206729)) (lf 17248821441))) (node (node (node (lf 1105927) (lf 3473719) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 774698308261478416) (lf 1368103) (lf 1368103)) (node (lf 101716973658265) (lf 15570526312) (lf 101716973658265) (lf 101716973658265)) (node (lf 193520556818512) (lf 17181868148) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 3020005387) (lf 3285391) (lf 3020005387) (lf 3020005387)) (node (lf 3154485291) (lf 8264961083723387158552) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 1062946278210371592) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1098979475960266808) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 89620399128600) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 7895990182247599030312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502125705) (lf 882802293517877262) (lf 119310502125705) (lf 119310502125705)) (lf 2007157)) (node (node (lf 10330573028832560988180) (lf 1008913530995081268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9002839869819446395028) (lf 1008901981559586862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564352149) (lf 11812519974) (lf 14564352149) (lf 14564352149)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3195205) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 7896026197850478526480) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564843) (lf 1044936279022436408) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 972874287541846052) (lf 1876131) (lf 1876131))) (node (node (lf 25839664226311) (lf 3391869) (lf 25839664226311) (lf 25839664226311)) (node (lf 1351139264859291684) (lf 7379454321087469649950) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1876165) (lf 1153040260990173192) (lf 1876165) (lf 1876165)) (node (lf 128108541313192) (lf 1044953872617767000) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 12147925125) (lf 963857187447791646) (lf 12147925125) (lf 12147925125)) (node (lf 864788446912544936) (lf 963862686750916648) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8560262142083443753096) (lf 17181081620) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577781943)) (node (node (lf 1302683) (lf 1008911876090257472) (lf 1302683) (lf 1302683)) (node (lf 93696104730989123407757334) (lf 8265006136212335362102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 15839133804) (lf 65426780905495) (lf 65426780905495)) (lf 3227925)))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 7379382255796850196496) (lf 417827) (lf 417827)) (node (lf 35737953558581) (lf 738675560167014408) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 135253084520516) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605869320014209028) (lf 3277145) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10920940896786378424328) (lf 7895918115857467949080) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1581247) (lf 90169080578056) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 8781541981979301953572) (lf 6778560549) (lf 6778560549))) (node (node (lf 6420178585566483398790) (lf 900809545336029200) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 7084360459103108497438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852103) (lf 7305649320498383061004) (lf 48933703852103) (lf 48933703852103)) (node (lf 1648379043718709350) (lf 1153030369411907652) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 100615985504407) (lf 963864884028997667) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579221) (lf 7896071249239915102252) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 792723704437309462) (lf 1712209) (lf 1712209)) (lf 3113076))) (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 6715371526736136437776) (lf 125905692598437) (lf 125905692598437)) (node (lf 35737953443865) (lf 828747553519894548) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 130856380121176) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454313395251101828) (lf 3228003) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 6715398552731947221016) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557171377) (lf 8707601867903835865096) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 7231952430489609371686) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559501) (lf 810731499300347928) (lf 114910844559501) (lf 114910844559501)) (node (lf 131403519221931) (lf 8265105202209998159902) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485877828) (lf 127552879132686) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1657386792662171728)) (node (node (lf 7896026205551489900678) (lf 1008901984982138926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 134702322573461) (lf 7896026214343152943150) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027399313) (lf 91270471270436) (lf 14027399313) (lf 14027399313)) (lf 3195139))) (node (node (node (lf 4764803079) (lf 3440955) (lf 4764803079) (lf 4764803079)) (node (lf 56628540153895) (lf 7379481334988652527632) (lf 56628540153895) (lf 56628540153895)) (node (lf 833265998702641304) (lf 16510050422) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101264080) (lf 7231871364596804927524) (lf 15101264080) (lf 15101264080))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 8265006119719660945432) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 140749300629512) (lf 1728707) (lf 1728707)) (node (lf 7047274537) (lf 936856486444400708) (lf 7047274537) (lf 7047274537))) (node (node (lf 1677893651) (lf 783715955963707422) (lf 1677893651) (lf 1677893651)) (node (lf 8781505959233624260750) (lf 8264952085320225423400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906181) (lf 8560117990604973473806) (lf 128107668906181) (lf 128107668906181)) (lf 958517)) (node (node (lf 101715094462601) (lf 963870386754863158) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772796967) (lf 819754095744565300) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564237461) (lf 118758396592166) (lf 14564237461) (lf 14564237461)) (lf 3326217))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 7896071233846752313360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1400987) (lf 972886381565771846) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 1107982276363206692) (lf 1892515) (lf 1892515))) (node (node (lf 9961376916589078724614) (lf 3506557) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318390292621) (lf 6420241643651337650206) (lf 97318390292621) (lf 97318390292621)) (node (lf 12027664485213765386246) (lf 7231790286609372577804) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726059) (lf 1108004267401068632) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830433718291) (lf 774711505823563816) (lf 47830433718291) (lf 47830433718291)) (node (lf 864788446778294416) (lf 7084333445201925619756) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15906513037) (lf 8560027921910960783380) (lf 15906513037) (lf 15906513037)) (lf 7986913369)) (node (node (lf 2326548) (lf 1008916274136809539) (lf 2326548) (lf 2326548)) (node (lf 135802102669491) (lf 8265105215404137693238) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038389123694614) (lf 2097328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3211543))))) (node (node (node (node (node (lf 155659) (lf 3391773) (lf 155659) (lf 155659)) (node (lf 1288081174635470870) (lf 117658683834454) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 135802102669463) (lf 900825486107148352) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 127555697705016) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 40133315338247) (lf 3293511) (lf 40133315338247) (lf 40133315338247)) (node (lf 22542605918217) (lf 900799097828081680) (lf 22542605918217) (lf 22542605918217)) (node (lf 105565801316524) (lf 1099005862830047336) (lf 105565801316524) (lf 105565801316524)) (node (lf 1990819) (lf 8707691955289546227748) (lf 1990819) (lf 1990819))) (node (node (lf 9731956871) (lf 734173610343907344) (lf 9731956871) (lf 9731956871)) (node (lf 103915728511141) (lf 7895981169550786134046) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503794375) (lf 107761535320076) (lf 15503794375) (lf 15503794375)) (node (lf 7315742765) (lf 140753327489132) (lf 7315742765) (lf 7315742765))) (node (node (lf 47830836371475) (lf 900812295390167080) (lf 47830836371475) (lf 47830836371475)) (node (lf 3691405331) (lf 6715425585324827770924) (lf 3691405331) (lf 3691405331)) (node (lf 15839297676) (lf 91269531746326) (lf 15839297676) (lf 15839297676)) (lf 7852597337))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 6346391609265000529936) (lf 1351717) (lf 1351717)) (node (lf 35737953558553) (lf 698136016963354636) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287234073) (lf 134153707094086) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 110512261111943) (lf 3539291) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716705222823) (lf 7379454317788934766616) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564847) (lf 108860778528776) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 9076770951952484466724) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361882121) (lf 1008895936393117712) (lf 44531361882121) (lf 44531361882121)) (node (lf 25841409253391) (lf 7379517371482252951582) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259986953) (lf 1062946278478807052) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 1153040265150922822) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488019) (lf 1008900880973979692) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638464533) (lf 8265105209906579554348) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513262256791027728) (lf 8560027923010472411158) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 17248936127))) (node (node (node (lf 10000375941) (lf 3277107) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 6420241635954756255760) (lf 125906229502117) (lf 125906229502117)) (node (lf 101717107974313) (lf 11141341222) (lf 101717107974313) (lf 101717107974313)) (node (lf 1720474) (lf 135255500439656) (lf 1720474) (lf 1720474))) (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 6789194545579406164104) (lf 783709905562746904) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595545776) (lf 8707610875103090622472) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577798375) (lf 1153049059096592422) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489248256136) (lf 864774695835664408) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131404458762415) (lf 7379472340983537303592) (lf 131404458762415) (lf 131404458762415)) (node (lf 119310502125765) (lf 792723703900438542) (lf 119310502125765) (lf 119310502125765)) (lf 16577896691)) (node (node (lf 48929945346069) (lf 819754099167117364) (lf 48929945346069) (lf 48929945346069)) (node (lf 134702591025301) (lf 8265006131814288850990) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761491) (lf 114360215797796) (lf 1761491) (lf 1761491)) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3408193) (lf 4764917767) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 7084360451406527102992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 417835) (lf 828753601303609382) (lf 417835) (lf 417835)) (node (lf 827427) (lf 8781397866791225835556) (lf 827427) (lf 827427))) (node (node (lf 9731940485) (lf 3449251) (lf 9731940485) (lf 9731940485)) (node (lf 8633859947400709554314) (lf 8265105198911463276568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953940559313576148996) (lf 7969876220142187741192) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 972886382975057990) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10182836929063844724740) (lf 819741998096760862) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97318524493969) (lf 819747498674798632) (lf 97318524493969) (lf 97318524493969)) (node (lf 128107132035209) (lf 11812372500) (lf 128107132035209) (lf 128107132035209)) (lf 2023543)) (node (node (lf 119309428007049) (lf 900825489529700416) (lf 119309428007049) (lf 119309428007049)) (node (lf 30239992635415) (lf 7896107282434980642868) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154915823764) (lf 17181229094) (lf 134154915823764) (lf 134154915823764)) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (node (lf 87421510402190) (lf 5829855753602429288464) (lf 87421510402190) (lf 87421510402190)) (node (lf 7010591510958326464662) (lf 8265105225299742343240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 135252279214136) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 40134926016521) (lf 3244363) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 6198817661073102192664) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592287) (lf 5534662808028219293704) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 1153022670682914852) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 774708755769425936) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812916909) (lf 6715398556030482104350) (lf 130304812916909) (lf 130304812916909)) (node (lf 15503777927) (lf 127552744914956) (lf 15503777927) (lf 15503777927)) (node (lf 13429734148749317144620) (lf 9003056044246666379320) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 84022336846697872777953286) (lf 92369916395560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16308936883) (lf 8264952087519248678956) (lf 16308936883) (lf 16308936883)) (node (lf 16040730767) (lf 114359276273686) (lf 16040730767) (lf 16040730767)) (lf 1693418338862825560))) (node (node (node (lf 2483101701) (lf 3309863) (lf 2483101701) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 7084261372214724771856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 3825655833) (lf 1044920335097200652) (lf 3825655833) (lf 3825655833)) (node (lf 15101272279) (lf 127557308317776) (lf 15101272279) (lf 15101272279))) (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160359) (lf 6641602569237720039448) (lf 128105521160359) (lf 128105521160359)) (node (lf 175926223028280) (lf 134149546344456) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547813) (lf 1153055656032239652) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250834952) (lf 89619862257680) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11142112669538808283150) (lf 7379562407478526738462) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57730333745221) (lf 90169483231246) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958063) (lf 1153055660864077932) (lf 1958063) (lf 1958063))) (node (node (lf 118208171532423) (lf 810743601377476654) (lf 118208171532423) (lf 118208171532423)) (node (lf 11363716797751741530148) (lf 7084360467899201519662) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1712329) (lf 792724803948953622) (lf 1712329) (lf 1712329)) (lf 17181884606))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 7379472327789397770256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 101717107875993) (lf 13288824902) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843297) (lf 135255903092846) (lf 1843297) (lf 1843297))) (node (node (lf 765696608578928779) (lf 3162479) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8560118009301034123400) (lf 810731503327019032) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1153027620096901296) (lf 936845488643768328) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911047) (lf 1044936280431722552) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570207763) (lf 1008889885857439768) (lf 5570207763) (lf 5570207763)) (node (lf 131403384971407) (lf 6715398561528040243240) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035271) (lf 8560027918612425900046) (lf 128107132035271) (lf 128107132035271)) (lf 16577880243)) (node (node (lf 48929945329673) (lf 1008905279020367907) (lf 48929945329673) (lf 48929945329673)) (node (lf 6936804533563976614036) (lf 900815590502498350) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 134151425392676) (lf 14430134419) (lf 14430134419)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 96218610196615) (lf 810727105280507920) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548459) (lf 17181311131) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 828759099465728036) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 59926403964941) (lf 6420223629252828135454) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490495621) (lf 7969930263337716285448) (lf 13490495621) (lf 13490495621)) (node (lf 128108541542568) (lf 140750777352262) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516071190661) (lf 900809546275553310) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 8265042157312772997160) (lf 106114751766673) (lf 106114751766673)) (node (lf 8560226109437932765320) (lf 118757188632596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880247)) (node (node (lf 7969822186296669536392) (lf 963875879145463872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93696104730989123407855654) (lf 963869283820683316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 13960085584) (lf 65426915254343) (lf 65426915254343)) (lf 3522833)))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 6641512492847125954576) (lf 303139) (lf 303139)) (node (lf 9076653869361651826838) (lf 698134917183275016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 118760409858116) (lf 1777753) (lf 1777753))) (node (node (lf 79791760605864921497911300) (lf 3244369) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 6715326495137909162008) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575607) (lf 9076437670186895654920) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 9076680879959936892964) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480967) (lf 864770297587589136) (lf 10671480967) (lf 10671480967)) (node (lf 130304812884109) (lf 8264925058224903012382) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933166964805) (lf 17181016076) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 1153055657374416952) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 819749701120606252) (lf 100615582834835) (lf 100615582834835)) (node (lf 8929043885775664726162) (lf 7896026213243641315372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15973613710) (lf 135249997512726) (lf 15973613710) (lf 15973613710)) (lf 1693417238545760312))) (node (node (node (lf 4630618117) (lf 3457321) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 711647913478176784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 31339638497305) (lf 936833944174329870) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441666201) (lf 17181573200) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 8264916047727113371672) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691389105) (lf 792723703497785352) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274567) (lf 1044931881714122790) (lf 7047274567) (lf 7047274567))) (node (node (lf 114910844559503) (lf 774708756306296856) (lf 114910844559503) (lf 114910844559503)) (node (lf 11142328850567594819598) (lf 7896107270340352737310) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933703852041) (lf 108861181181966) (lf 48933703852041) (lf 48933703852041)) (lf 62129722695761)) (node (node (lf 7895918115861830975622) (lf 963865988708352046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025331) (lf 810743597954924590) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027399313) (lf 140749300744214) (lf 14027399313) (lf 14027399313)) (lf 17248813248))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 6641611572038928285712) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115288604825) (lf 15838961772) (lf 106115288604825) (lf 106115288604825)) (node (lf 193520556769360) (lf 17181884534) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 1140957189) (lf 3342703) (lf 1140957189) (lf 1140957189)) (node (lf 3154468875) (lf 819738702581776408) (lf 3154468875) (lf 3154468875)) (node (lf 680003) (lf 1071953477465128968) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1107986675215024184) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 756694358199435294) (lf 14161207443) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 8264925063722461151272) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147913) (lf 891809492772634638) (lf 128106595147913) (lf 128106595147913)) (lf 958579)) (node (node (lf 10330573028832560988168) (lf 98963563118627) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9002857884217955877012) (lf 7084369478396991160372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443400389) (lf 101166210285606) (lf 16443400389) (lf 16443400389)) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 8264961079325340647440) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564827) (lf 1071957876786708536) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1044931881579905060) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 1351139264859291660) (lf 7895963155152276619294) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1613957) (lf 78074720927756) (lf 1613957) (lf 1613957)) (node (lf 128108407095464) (lf 1062968271127281752) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 810731505810817156) (lf 1008893184392585246) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 797232803100295312) (lf 1008898683024703528) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1486246156182241290) (lf 792723704303091732) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 16577650871)) (node (node (lf 1269907) (lf 1008913531800387648) (lf 1269907) (lf 1269907)) (node (lf 93696104730988573316399126) (lf 7896107283534492270646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 15973351534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277077)))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 7895891089861657165840) (lf 1351843) (lf 1351843)) (node (lf 31339772813353) (lf 747682759421771784) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401673) (lf 17181474884) (lf 5973401673) (lf 5973401673))) (node (node (lf 84122371432583) (lf 3359067) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824421) (lf 8264852997332330070040) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819292335) (lf 91268592222216) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 9076689887159191650340) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 963849490866135056) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 7379508364282998194206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 7969732107153134878732) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503521126143666995246) (lf 7969930296323065118788) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171548823) (lf 963864889196724268) (lf 118208171548823) (lf 118208171548823)) (node (lf 64325255864371) (lf 8265006130714777223212) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192777) (lf 6789140491931134230550) (lf 62128917192777) (lf 62128917192777)) (lf 3113068))) (node (node (node (lf 9463472261) (lf 3457325) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 7379454313390888255504) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362543145) (lf 10403102742) (lf 4362543145) (lf 4362543145)) (node (lf 123709622395033) (lf 134154915053656) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 7379454317793297612932) (lf 3309923) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 7084333434206809341976) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728441) (lf 792724803009429512) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798663) (lf 8560118003799113007142) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559497) (lf 810737553325326360) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015240155303) (lf 963857189192777758) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135164195684672269221896) (lf 129751902421006) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1657386792662138960)) (node (node (lf 7896026205551422750854) (lf 1008901980485607470) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447589) (lf 8264961095818015064110) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206673) (lf 11812503588) (lf 15101206673) (lf 15101206673)) (lf 3219847))) (node (node (node (lf 1543626759) (lf 3473723) (lf 1543626759) (lf 1543626759)) (node (lf 30239724199943) (lf 7895990169053459496976) (lf 30239724199943) (lf 30239724199943)) (node (lf 864792845495894168) (lf 2097307) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 17181712600) (lf 7305658340891777351716) (lf 17181712600) (lf 17181712600))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234443) (lf 864774698855563288) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 8560117987306438590472) (lf 1613893) (lf 1613893)) (node (lf 7584161865) (lf 972885283463430212) (lf 7584161865) (lf 7584161865))) (node (node (lf 3556941843) (lf 810734797835231262) (lf 3556941843) (lf 3556941843)) (node (lf 97318524526761) (lf 810740299420041256) (lf 97318524526761) (lf 97318524526761)) (node (lf 119310502109321) (lf 8781478919489890746382) (lf 119310502109321) (lf 119310502109321)) (lf 7852564533)) (node (node (lf 119307280507017) (lf 1008906383028650038) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638441930791) (lf 7379562419573154644020) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443449493) (lf 127554489745446) (lf 16443449493) (lf 16443449493)) (lf 3178765))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 8265006115321614434320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 855787295240175770) (lf 1044943975603830854) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990891) (lf 140749300858916) (lf 1990891) (lf 1990891))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304007577771) (lf 6641602572536254922782) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027736542807803314182) (lf 90169349013516) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 1062977067220303976) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650343447) (lf 783718705078321192) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 7379481350381815316524) (lf 1466419) (lf 1466419)) (node (lf 15906414733) (lf 140749300727828) (lf 15906414733) (lf 15906414733)) (lf 7986913337)) (node (node (lf 2326540) (lf 1008916280780783688) (lf 2326540) (lf 2326540)) (node (lf 105015777091751) (lf 963870383332311094) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 107764488110136) (lf 119311441748167) (lf 119311441748167)) (lf 3277079))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288081174635470862) (lf 117655261069379) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 135801968418983) (lf 8265105220901695832128) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 129754720993336) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 13745036271621) (lf 3342663) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241189) (lf 8265105194513416765456) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564735) (lf 1108013062084804712) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 8781478931584518651940) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938927759) (lf 711647910458277904) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390243469) (lf 8264916051025648255006) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512007) (lf 108861046964236) (lf 13490512007) (lf 13490512007)) (node (lf 7584194661) (lf 140753864360052) (lf 7584194661) (lf 7584194661))) (node (node (lf 30238650327047) (lf 1008898681950502947) (lf 30238650327047) (lf 30238650327047)) (node (lf 92487031301390908245950482) (lf 7084360466799689891884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 129756332327052) (lf 11812388886) (lf 129756332327052) (lf 129756332327052)) (lf 7852597305))) (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 6420178585559972954128) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362543159) (lf 10403020812) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 135253218738246) (lf 6510288921) (lf 6510288921))) (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824393) (lf 8264898033328603856920) (lf 97318121824393) (lf 97318121824393)) (node (lf 1564831) (lf 114358336749576) (lf 1564831) (lf 1564831)) (node (lf 15906676933) (lf 1153040262869221412) (lf 15906676933) (lf 15906676933))) (node (node (lf 1224988445433233416) (lf 1008885487811190800) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 61026049810471) (lf 7896026205547059920926) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933703852101) (lf 1098975075497836556) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958119) (lf 8560262142076933308496) (lf 1958119) (lf 1958119))) (node (node (lf 118208171532435) (lf 1008913530458210348) (lf 118208171532435) (lf 118208171532435)) (node (lf 64325255864357) (lf 963864885774172204) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513271052884049936) (lf 8781388851895389683734) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 16577847487))) (node (node (node (lf 11074117765) (lf 3375413) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 6641602564839673528336) (lf 125905692565637) (lf 125905692565637)) (node (lf 101717107974297) (lf 1441947) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338135) (lf 17181769832) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034123428) (lf 7084360455804573614104) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231151800) (lf 828759097586679816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 1153055656166457382) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248239752) (lf 900803493190197272) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131403519221903) (lf 7895981175048344272936) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147973) (lf 6789140487533087719438) (lf 128106595147973) (lf 128106595147973)) (lf 16443662547)) (node (node (lf 31337759301641) (lf 864790095440904244) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702859460773) (lf 864786793483468846) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990867) (lf 118758262374436) (lf 1990867) (lf 1990867)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 7379508356586416799760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 172627486720042) (lf 1044926383417786406) (lf 172627486720042) (lf 172627486720042)) (node (lf 843843) (lf 9002758795676143108132) (lf 843843) (lf 843843))) (node (node (lf 11611021453) (lf 3473785) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 963853890657894424) (lf 1417261) (lf 1417261)) (node (lf 1459221259480481796) (lf 8560172030501967134728) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608430249) (lf 1062958375522631750) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190675) (lf 864780749256523806) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783057) (lf 7379562412976084877352) (lf 106114751783057) (lf 106114751783057)) (node (lf 128107668906121) (lf 101165002326036) (lf 128107668906121) (lf 128107668906121)) (lf 7986896951)) (node (node (lf 828746454143238280) (lf 900825483422752832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 65424633258023) (lf 8265042163909842763828) (lf 65424633258023) (lf 65424633258023)) (node (lf 134154513055892) (lf 12349472824) (lf 134154513055892) (lf 134154513055892)) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1335429) (lf 1335429)) (node (lf 104464276209814) (lf 6198790635077291409424) (lf 104464276209814) (lf 104464276209814)) (node (lf 9076653869361651925158) (lf 963880278936961096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068054) (lf 17181376568) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 40134926082057) (lf 3293515) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 6346391613663047041048) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228309039) (lf 78074452492296) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 7305793448880598712356) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480971) (lf 783715955024183312) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577741) (lf 7084333437505344225310) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 129751768203276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726061) (lf 1153049060304551992) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517438318590189256710) (lf 783720896249823267) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 810742498443296812) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 118757322850326) (lf 16040648847) (lf 16040648847)) (lf 1693418338862825528))) (node (node (node (lf 4630585349) (lf 3326247) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 7379409277394614468624) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35737953542185) (lf 10403037198) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564384969) (lf 129756331606096) (lf 14564384969) (lf 14564384969))) (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402121) (lf 7084324427007554584600) (lf 128104447402121) (lf 128104447402121)) (node (lf 175926223028280) (lf 135249057988616) (lf 175926223028280) (lf 175926223028280)) (node (lf 15369543845) (lf 828759099599945766) (lf 15369543845) (lf 15369543845))) (node (node (lf 79724190736521) (lf 711652306357305368) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328850567594852390) (lf 7896071241543333707806) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933166948361) (lf 91268994875406) (lf 48933166948361) (lf 48933166948361)) (lf 62129856946281)) (node (node (lf 118209782210711) (lf 819750800632234030) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363716797751741530132) (lf 7379508373079091216430) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843409) (lf 828759098526203926) (lf 1843409) (lf 1843409)) (lf 17181819070))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 7895981161854204739600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115288703145) (lf 13959913552) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457315920) (lf 17181818990) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034107016) (lf 7084369463003828371480) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 565315) (lf 972874285662797832) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1062950678941237304) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 1008889885857701912) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 7084333443002902364200) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614601) (lf 9002749776382260445198) (lf 114912455614601) (lf 114912455614601)) (lf 16309182643)) (node (node (lf 48932092846101) (lf 1008905283517022260) (lf 48932092846101) (lf 48932092846101)) (node (lf 9002857885867424759972) (lf 8265105211006091182126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564352197) (lf 135250937036836) (lf 14564352197) (lf 14564352197)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 127005338443943) (lf 7084369458605781860368) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548443) (lf 882806692436803640) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 882802294994272292) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204107) (lf 3219847) (lf 17043571204107) (lf 17043571204107)) (node (lf 59926403915789) (lf 6715371534432717832222) (lf 59926403915789) (lf 59926403915789)) (node (lf 15369576645) (lf 8560226073697495678984) (lf 15369576645) (lf 15369576645)) (node (lf 1049465172316979368) (lf 972891880533196880) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268876933) (lf 900806791725080606) (lf 10268876933) (lf 10268876933)) (node (lf 106114751733905) (lf 900812291967615016) (lf 106114751733905) (lf 106114751733905)) (node (lf 8560262138234951729288) (lf 127553281785876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 135805995245751)) (node (node (lf 972878684850667656) (lf 1008911876090232867) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 93696104730989123407855638) (lf 1008905280094470196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 14496956504) (lf 48934106488855) (lf 48934106488855)) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 6715299469142098378768) (lf 319523) (lf 319523)) (node (lf 9076653868811560468630) (lf 698136016694919176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 127556503011396) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760605869319544422404) (lf 3408215) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10920940896786378440740) (lf 7084261376612771282968) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12953575599) (lf 81372987424776) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 7969885242734605287460) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 11745222791) (lf 11745222791)) (node (lf 6936768500368374268044) (lf 783713204097630238) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 6125057699778824273932) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929839) (lf 7674737355146901635140) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118207768879251) (lf 864785690750451747) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 8264961094718503436332) (lf 1482805) (lf 1482805)) (node (lf 130855843971214) (lf 17181098006) (lf 130855843971214) (lf 130855843971214)) (lf 25502318700))) (node (node (node (lf 2483200005) (lf 3309867) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 6420223621556246741008) (lf 99517413531813) (lf 99517413531813)) (node (lf 3825639465) (lf 1044920335231418382) (lf 3825639465) (lf 3825639465)) (node (lf 15101272265) (lf 127557845188696) (lf 15101272265) (lf 15101272265))) (node (node (lf 6198790635083801870468) (lf 3162467) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 774702706307989528) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744825) (lf 6789140484234552836104) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 1107982276497424422) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316510998665) (lf 783709901133471768) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524510375) (lf 8265042151815214858270) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 114358739402766) (lf 57729796874249) (lf 57729796874249)) (lf 13577312605488510992464)) (node (node (lf 7896026205551489900690) (lf 963865983540813870) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 99517816152213) (lf 7084369475098456277038) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206673) (lf 7969822184643240591382) (lf 15101206673) (lf 15101206673)) (lf 3162371))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1543577607) (lf 1543577607)) (node (lf 56628003282983) (lf 6715398548333900709904) (lf 56628003282983) (lf 56628003282983)) (node (lf 864792845495992488) (lf 15973179502) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 141302345441489) (lf 792724804888477732) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3020038157) (lf 3408241) (lf 3020038157) (lf 3020038157)) (node (lf 7181033515) (lf 7379562404179991855128) (lf 7181033515) (lf 7181033515)) (node (lf 1614019) (lf 1098975075229401096) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 140749837828152) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 774706000279396382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 783718701655769128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035269) (lf 972874286065451022) (lf 128107132035269) (lf 128107132035269)) (lf 7852679221)) (node (node (lf 84122774184073) (lf 98966986162228) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424645268) (lf 7379517383576880857140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14161584277) (lf 108862791794726) (lf 14161584277) (lf 14161584277)) (lf 3211529))) (node (node (node (lf 11208417415) (lf 3260741) (lf 11208417415) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 819734304535265296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1466539) (lf 972885282054144068) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 1071953479344177188) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750411) (lf 3441021) (lf 25840603750411) (lf 25840603750411)) (node (lf 1351139264859242508) (lf 8264898036627138740254) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1630279) (lf 81373255860236) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1071975470382039128) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 89620801781790) (lf 1237015) (lf 1237015)) (node (lf 864788446912544912) (lf 6641611587432091074604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15906513093) (lf 7231862348601457147924) (lf 15906513093) (lf 15906513093)) (lf 1112522164304265398)) (node (node (lf 1269899) (lf 105564055928896) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 8265042165009354391606) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 16376004724) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326229)))) (node (node (node (node (lf 1597579) (lf 3260709) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 8264825971336519286800) (lf 1368227) (lf 1368227)) (node (lf 31339772813337) (lf 828747552714588168) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 114362497499206) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 92918464454791) (lf 3391835) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335525) (lf 711652311524687896) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819292319) (lf 11812274184) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 1153030367264423972) (lf 16443580645) (lf 16443580645))) (node (node (lf 9346855575561) (lf 963859940119330832) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709974640019669132) (lf 7896017198347805163550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453641) (lf 8560027917512914272268) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648379043718676526) (lf 8560226106682844512324) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 100615582834823) (lf 963864884029186092) (lf 100615582834823) (lf 100615582834823)) (node (lf 29140480991253) (lf 864785693971841068) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 7231862349700968775702) (lf 53331750363153) (lf 53331750363153)) (lf 25502318700))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 7895963147455695224848) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362543129) (lf 738675561106538518) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627905540248) (lf 135254426697816) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7379454317793767399558) (lf 3342691) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521225897) (lf 7379481339386699038744) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197728433) (lf 6789149491433807593480) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986798631) (lf 8707691956389057855526) (lf 7986798631) (lf 7986798631))) (node (node (lf 792713258540826760) (lf 819744752580083736) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524477583) (lf 1008893185466564638) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135754527527676485877768) (lf 135249460641806) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1657386792527921232)) (node (node (lf 1253401) (lf 1008913530592428078) (lf 1253401) (lf 1253401)) (node (lf 134702859493557) (lf 819750797209681966) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085524113) (lf 101166076067876) (lf 123709085524113) (lf 123709085524113)) (lf 3227907))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 56628540203047) (lf 8264925050528321617936) (lf 56628540203047) (lf 56628540203047)) (node (lf 864792845361676440) (lf 747687708499165220) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 17181712592) (lf 7969741127546529169444) (lf 17181712592) (lf 17181712592))) (node (node (lf 9731940491) (lf 3375481) (lf 9731940491) (lf 9731940491)) (node (lf 15772000427) (lf 7896107267041817853976) (lf 15772000427) (lf 15772000427)) (node (lf 1459221259681833026) (lf 8707691939896383438856) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7584161833) (lf 1062957276011003972) (lf 7584161833) (lf 7584161833))) (node (node (lf 1677893637) (lf 810737553727979550) (lf 1677893637) (lf 1677893637)) (node (lf 106114751783085) (lf 7379517376979811090472) (lf 106114751783085) (lf 106114751783085)) (node (lf 128106595131529) (lf 9002839848374808018958) (lf 128106595131529) (lf 128106595131529)) (lf 16443662517)) (node (node (lf 119309428007063) (lf 1008906378532118582) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772698647) (lf 7896071253637961613364) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443285653) (lf 130853024677926) (lf 16443285653) (lf 16443285653)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 864770300809052176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559221) (lf 1044949473161969744) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 7305739405685070168100) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365067) (lf 3383707) (lf 87420906365067) (lf 87420906365067)) (node (lf 95119232770189) (lf 6715389548831227346974) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 91268860657676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130857723322538) (lf 1099005864239333480) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 47830836387863) (lf 810740302842593320) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 7895990184446622285868) (lf 3691421747) (lf 3691421747)) (node (lf 15839396036) (lf 7674674278363839266836) (lf 15839396036) (lf 15839396036)) (lf 7986815065)) (node (node (lf 1302559) (lf 109962102440008) (lf 1302559) (lf 1302559)) (node (lf 135802505339063) (lf 1008906379606097974) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415315) (lf 108863999754296) (lf 135804250415315) (lf 135804250415315)) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p36911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbc118508f818e046a846cf9f08fa1d341ca504f88ce413c4784f8b83e63e2c322508b843e09fe369827e8f7b125c3de508986d2132242fc46710de217a428c8e510a108462518210a10f088416e8024a0c3016c83050859e8611540ba508387c2099a840c497098541fe082814490fb1f543dcc7b910fa13f283ec5c70ea141ee00b8686a0f31b0427ec4d109f941de0f0845ea0eb134403384fea0e70e2423e5071843e1b3c343506f9ec21f52836c5c90c8941ae03490289037206c834c8ef0fad419e7b088c0a0cb173c3225063a07e2242830c4d109fa025482fc87d11da1f5282ec2db06a1415e343874b8e96191218ac6a5062a1c4c82b85d90cb541662ad86eaa0af15f435287b5093612043d0901508f6176482c84c3062e415c10e804f049e0ae41da50598982416282dc6c30dd9416662d8c510f06312282bc4810786130418b5055885a10fc5f85053800e206447687b6a0a3119c431904f91fe215a18ac3150b01413610a8fc70469412e31b87b4a093122c25650478f2e1f2647987c9208b22ac32850438ed2238e47b87910f971f2c47144e3899e138a67dc033007633ea820c819207f23b443e503d9b7a37c41438dd2a0770854118503980d602e218ac3150d4a1c4c1878c47206f1744322503580de164a819c07b0b250c5635287130f421e9418a81f508de190c32d85810f6a0c3c07484c320661d8c33b85e302ea115437683b4a06711bc26186430e8f0f142f143b598b631443bf8c52862b1e9435287130b020c3c18183150cb6191423e87b50e8e130c1da8762a063133c346852909c540be17e847ca05b1d1c322502b874a1a3c01b8232a0530b6c065811aa04f129c3d74f67893e3d9a80dd01b0ca140962748580a0471dd43d65021892205f4102501f891612c280ec653203712c4804c8b1116621aa801c1f3041d1ef616d835f06ad13363d984cb89361eba15bc21d00821ab41e182b7049d03062668469099502fe0608009017d1eee00387bd0f7540061af8fa4900323944004dd7894a1ec2411c21f08020ab413e408380ae016402d805500a6020c69a8d8b1bd6375c19f821f2026388c41186d31c4e1e046ff82a5080209da411d0131c46087c804827f1bfe102c3c08e26810b1a3c1184083824a015c02a80831b1a162c6944083824a016402a8053010637b469b8dd9067e1b548098fdd201238b42058e010f0238ca041c12501060204042805900b601540298fe120021b5441190092006162c809901b1a75400e36a900910460cfc801901b9a721e2c6995009843e406a411c4d91045400e10f86d5067e34ec2a682a92006402280dc2a5080209f2801d00304f940662e2860ea02f180428750158baa1912809c21f0d920aa413d501181960d2408d500f8d3e1bb2806c6d10e8a10143bb500b872211f2804c4d90a9a1b1c28750078712103a802c14f0371400e0d18aa4a003162c6974fff8b8a19123f8c8ef0fe1233647688cc90f3229c43c4ffd91de206a7e5c7450eed208e301854b0a1d1f1e3e388228fef1f1c3fb40cd83ee033219bc33d066e11f244dc8d31135203e7e5880e902f16bc2c047d1902e194c3e888b49fdb3fb44074ffb84fe1b3c36987b09ff31b4c13e4ff7843e09fa7fac15303653fce0a781b29fe30b6c1ae83569fdf1cb408c83569fdb23fc4544feb82d205bc0124fe98cfa1d8a7f3c35f06c62a827f2c58d0b1e387a7f1cfcd0ca53f866f68d310b1637aa108c1f3023208427efc72d0f5d3f7610f86d504fd3f6e2e285e68fbf23743ef4fd98d1a1a4c39f4fd782ca21dc3fac8d30fe9232646e88c89fab23bc4394fd38daa09f27e8c8c911ba21d27e7c805115520ee47a883a9f9b3d3c4554fcb91fe23c27e4c7cb11313f1e43c88a710413f162408f9c9f87212c47288069f8321cc47788c29f7f1b7c1138e749f7b1be43894fbb86c63e8a7dcc84b11ca23da7dbc2db06a53ed636286ea9f670b6c388823b06311bd637a87850f0e380a37ace050f1238da379c6f30cd61bd27d8ce0b1c7a1e2c7214faf886e089c6df4fad862e11f4112837d07593eae3e788fa9f53033c3808f9c91b3022464f473b9f021c2447c873b0f9b1f3446c4fa79e9e3e5a7d2c48109853e8e22a84c29f4311447a04f9f8442088c23e4f9d85b60c727cdc6df0e793e661438dce8fa71f4c42683ee9f2f1d6c3cd4f9589123daa7c9c7cd0fd604a27c8c865100b23d44024f8f9eee12b27c6c23709060c5a7c5c155041d212647a88489f13136c3224f519ea21cfa7c3c1591f0b1d4c2f24f838e120bd27c0c7090f393dfe1c48f7d85b6120c23e4f7b88661d6c2568f798f323dde7a788649eeb0c747b9c23706f13dc6245848917713dbe199846507dd3db612a8dd29ed70dfc1f74f6982e207c27b3c1f30336083a7b2c2bf06f13d8e40c8f6191da20927afc0f51a6121b63e8886c916f1ee445b86689087236c4214f5d82e207aa41fc8ff107d3d6e0a780249eb307cc1084f578b8a17927aac23d05953d4e39d879d1ea3235c7a7c8f511e53d3624684b11e97081c7a4c8631e8f23fc4074f45819e0c727a1c44f1e8311fc2614f3f89060c6279ec48b101712c406b886b03fa1f3e3e7880a9e77035c79cc1fd02523cde40288f50fd13cd633e867503e6083c0ce8f3383361dda798c649091a0812797c0b503e1) (ReplayFast.packedGroup 6 0x1382273c4cf09cd227e20d8f9484d3085c1344261842e098227fc4d109fd099610b826484c7085c131489d86ba3eca280c4d10a0121be296917690ab21bc42a480d90de20323f6c86f0fd9216e459885a90c322cc45847c590c21f123edc8610fb5211645388448f87229c3e14885914e22123f0c8a70fc1222e46d888a906b236c41a47eb91b61faa444c8e51111212e472884a90672394419485991ea21623e0c8f50f81217647f885c909b23fc426438791a60e1a2bac8dd0ae9225646e88948f6f23b43db4669917e19a2447c8bd0cd1223645d86688c832294320485d913a190242dc8a30c81216644f86408aeb22342ba4845911e15d2233c85b08cd20de42e84668f8321642334387908a0e1a16cc83705b1001e3e080068f7f1efc00347b78f6e001a3e1c7c3000d1f163e28006a31f19f4389510f80c2443a8c6c62d0cb542f60f290bca1df019c877441589b21052885c5232215428e10e90a284631a54118507980ce41e267dc03719f540ae148902aa003125c800501180e640420abc1f502ad0b9611082e484f7087c13d4279843e09e2128c21d04a1093e10e824e84970874125424d843a093213bc21f04ed143e26c850e872b088c1ca4249843a0922106c1f30419082e0f9820a9ff301dc7fc514d8da24532411c07710454436110910ca22301cc88850238942408a7eec07b1fb9462e2e2860aa313064c0125187854e04cc05d5185857a460e09b80b681ff03fc012518185563f4a190c06d043e0a9c19f827a86370c6c2368320a2ff0af409980b6a2fb04cc08d517b8a5a13928bcc13321c545de01c84e49eff12747bf517580da0aac87e482f90c220ba8b9c2bd22e3130422f511d851644728b7c0c501f545b61fb847ca0cf419c37250918d6a42428b5c4bf08f93fe610f840b1ff1436686c86e4a2d31eec43f5167864603f28b2c21f08061b4c13c427d843e09f413d83f7066d43f610f90fca2c70a947e951619f2212aa450c4d11141457e10b832b04c9099e10b8266a23b085c35b911ca21b1bec886515d854a100422e515b868209fa876c217221e0cac876487d8d6a21f213fc077043e102c13f51598d6a13f2331c6630dc93f4e10f8fd2a2af00ac0e68096a2ab044401248a18bde13fa272c4cf0d1a139244cc641113223944504fd388023f4a412c8ed104a42fa87ec6d321f9231e3ed88c70dc9454e3968dd6a2a341a404b514f829607140c8514383c2450a862c0792189453626c80790c12143a415c0631055452e16086eea2930b043794005800a03f28a3c1ff03691f8e47687e291a32374468514583c6450e01f80bc91ab20bc43088d4a283030c07e485791fe215c23350ff8d8e43fa89fc2fb028144f624183d4a277085c1ec83ff088609a41918370a27344848875137a266024a89ac66109f944ce3ed8861110e13ee26884faa2630f7c877512f83c600fc05c512d89363d0a895c77707b243a603390e921dd44a610f8fd2a24f075c05e50db80ce436a874d0e9105d44962408316a2471a7c82d512181fa1f9c44051018d3e23be36286ec90e721cc4778067220144162af9104a23f00e40a584e5032221c43fcc8ed0ff119963328661223b0f7c133511b86461c7286dd0e721b60262875c05b21d6025a04cc2170131446637b870c87ff0fec1ff82faa22f1d3423e51158d4215aa889c6a10dd9083e107908ea18b1b1c26c85512189444619f9012a1a313441f490d121de436e86d8884a1ff1a8487f501789b21b142a89016a21f1ae427e510d86720bf406582e4a217016c8734409880e102423e51098a8e1bba45cc8ef117219a2883c21f04f9441635086f0a20741a4049510190fe41e2841d0eb0125026e10b805901331afc84140018132000404d50ff8a8e1baa87ec40304f940160ec9004a1eb133c87a50fb900a204287cc2e308f941a68348872a1ef00bc86a50f5805e1392879c6c921e30aa437650ef842e1b0413348238d92208a876c88521b60992875c7db21d321844439078a1cf134435e85ed09fd43961a09012a1c7079415e80bea1c3129c80150df8b8a184a17dc30b05f611f286ecfd510fd436e453882c8f731ee443850d9a07e230286bc30b21414356267869709c9406631890188d571d143558686a1a70fa485f418f89a213fc0c787fd1105434635e85f309fd433e04b87d9914e1f62866c1dd00d602f220ac6d100de143a209c41308e21052865c69f0de140ae10a902aa17f085c85f50c989363e82863c8290fcf23743f350c58c06143a861c00d001206ca860c009036942fe35b806304cd20ae10b814b03860f7c133819110561ff646987fca17b0b0c2b380bea17716dc32d43d7847a05cc1e9c3d708d60f4a85cc5030c153f4e03d8fd28b7316e48554fdf894a3f7a85bc5570d421baa0ddc1bb1ace073470141bb839607446b641b7837600540db50b5a16a42dc6e4828f1c0942de14982951b7d42d66558ca10522326a859ce531ba20eac6b950b1843a011c12450af891a192480d50ad829e05d2855c6370cb542a617a90a791f220f646d883ca14b0b4c19950a38d5e09422ebc5d70c8923ce19988f311ea2102850c0c701d5427e3a28762a13b1d143558762a137043c012509987fe0fec23e5097893a103284ac14f0369231e43088c6a1271a9c7de50918f722302118c2150066)) (q (ReplayFast.packedGroup 6 0x17415e82810a2235340bd88d51cfe229c46e8e8b1d0e1e8474648d58d6e0a042a98e811d521e143688e891d1a1d143bb87a107b23a1c85f832b0e66235438f417b8d6e01741408511223a0f7c4168f61110a230483c878b12d6154c74791a10f021ccc0bd496b92d63a426a6c05d057a0a0428885490aba353473f8e81114e23748748e8b1d0e0f6436587851f963a226a6c05d223a20b444290790f163a5a331c2bd013202d414085110cc634ac6a18d4d1a8e226c6a48e9b21d136864608d9da07e41e244dc55323a1198e15e8281013214446e2889b1b4a36646ce86b71b46368487486631b521e846d54da39b4a0af46ce85530f16368a74dc3d920b206da0bdce9d02f63a6a44dc89b0b25369e3c58e5e92d71e0475286b704ce3d8475388c123421e843998ea2928f3a5c72f8d1d00be0314090907921d222041ec87e7036e07fc07d489b8132029405a85530a923fec0a781550bc5026604c806d1136251c05f80bd007a3e548984947a3ae0262414c16b02ad1f9601a903082f71e8474f40999b7a452404c41799f82137a04ccd2d1b76026444d918702f21f9405f811d105205ec6e191871b8a41e444088951b921b7c2d348298132360a3f2cdbd02f2461c04c82bd0502360c6e18dbb236e36fa0bcd187113602646e2806f233e20a405f80bd023a009c021803d007e05e20bdcda7239a464a0bcc20d1b0601743f28179166a25bc0bd896b018a33f20bcc05d1b9236ec0bc817f19fa370410b89f9018a46a23f2c05d128e36ec67e8dcb238a031419587e501f9464e5528b6b02fe2bca6d3caa516d606045af482990520af46de4829882a464a331cda51b32369c02f832b0e6609944148f6111a22304331871ca32b472c07e5187a32a1bcc8c3519b919a1c7a8cad195230d433636286f09137470c8cd919d219a026444d91950de5226e01e91af113601b405d91d7854e36f28d7c1e5235d475624c820aa3a700e486a51c3813246748cd91c3219a226e09b8dbc8c57220c44d862aa387371432d91c3238230342d18c0ea3a31e2c6a551cd893e082a8dbc3df21d1466e037841511fe466c0f29193a32636fa8cdc06f11fe466a8cecdc5236e46748e68dc4a39f0abc03680baa2ef45dc73650cda19a16028d4d1a9206125ae07d896b239547366e185131b81467603788ff2339472e3f387bea393437427f47b9806a40c435a87b8a38f0a9c036911ea37b225443a50cd9a5a46dc86686a12376471c0f181e50bb237147d885971176050c8de51c7a19a1a848db8dc51f6246ec04c85971176050c8e150cda19a07942ec8dc91b7e1e1c6e651bd87a6299c6df8d6307523732866d0cd237a07846e28fb1236e02648e180af013a050c2cb91c7223e36ea8e3cdc309a241e443f91c580be085c6b18cfd1b06052c01880c50f7546f66e28fb1219a46dc8de806d238a02bc898d1310285471604c91c3950247066e18dc70bde360a8ded0cd236e02648d7cdbb1b7e46f48d790e91b851a9e3538582a37f37243c58dbea37b0f7c6c151ad9d023a841458e5ea19b01bc8d64ea99d5243328cdc415233546ee03788fea3731b0c2cb51b7a36e01bc05191870b2e1b0c88251b7a30e23fc3508597236b1b0c37551b39176165a8c3cdc5236601bc8c351b39b8a46b48c351b18ffa001a8d7c28b1b9146b68cf85949b530f7c1f08da8a3573f542705135a26a138a8cbc69d0ddd02660359197013146a63db8870a33300347fd40998132164a7d8cd2d024233f204cc099001a01ac7fd914d03b607747d89198a34f3f5427151a587b240128d1c6190c4e2b7a8d0c68d0dc9467e366850ea33b37242948dc0813336f404c806b233a02f40ed8dbea33b0af46df519b9b92371c3bf8dcea3333a04866ce8b0efe3a0a04cc06b013243347d8919791fe164a04cc099232b0b046de4099813201ac7d881dd017246546de806b054e04dc6968ffb1b8636ec67e80610292053c268821720f203146b1887f00621eea8cad14d232737243c08dce9d531e0c3c58ea89f63371c3c58dc8813301ac04c81dd1f6243460a78ffa9f6301ac7d8809903ba43428c8c7510d0d434647f85970d863fec0aa90d09f63371404c806b03ba02e47d88419058e3e548c3cdc90a3a370a7d8c1dd083201ac16082a706ca34b46e48dbb1ff61474294814f1b8637046b1850f0bb21b341e98dcd1b960ea4399832b1769026620c806b1b8a02647d888ff1b8e146c6e14fb1858e3e547d8409985020b041538fb1229a02642998dc8a30b3d3c7c0517f81fa431c1324fb19f623a5c28e8ea0a2ef39d41458e56a263165c88fc34121e31b3c13d50ed9faa45dc73750d78072138a868c6eb11461a7c2f35059894e3d62476c7f5000d02666a58ea11cbe3a9402f88ed01313fee0da81b9093e3d62476c6b700be20b444288ed1d2e147427e4fb38d3a1baa7d8c5330a363a627cac6d50a1d23fe363850e91eb03dc3dd48eda29a1e0475248e5838a447a13ec2a504f9063e032818e91bb1ae487643158df20c5246dc21f1ff51bd637a8fb091a701cc8c348bf807a461245ec06922fd22ee361914a8ccb018c33248b38d3a43c2458c13121ad1aae26b86aa914f019c86848a580ce44c2042c2150109228e3509058845f08541174235842a08d2116c215045908ce10a823289bf133c26f44e1899e) (q (ReplayFast.packedGroup 6 0x224602c828d22ad12de3da84b70f61138601c84e081ff053c07f909491030d3c87847e7804a069408d418d8296070c0c646fb80ca2282373c44b0985000e0018d2c86070c0c37d86e68b4f00d42d347b98ca2216445545a78b4e224c4488fd5207e44d238fc38907991af6369827a84d3177c1e7409985c61a1a001c003013209a438f91751b9e1af42b38dc70ef6373434f90f31b791af6030851122ea373c35e84fd10fe3f546e487e70ef2371c6e6855d1b821a342ee84e30072358a38fc26900c2371427b8003013236fc38f85671b8e1e0c3dc471f9b7e01b42888dc9237e1ad43c08dc709fa373c6e8855d110240fc36987a11b8223444608dcb0d1a1ccc372871f05020c8c13d48a78d3e43ca44dd0dd221d0efe1df84bd08bd1b9e06482e484d3026413486e68fcf1f9c6e442698132000c1348e710aaa39d43c5877f1cda45d473d4269800601b4134911f1136165c04c85551b91226e00186d70fcf46fc3bf91751b9d09a615782ab054e39d43c58e6c831f126c264417b8c4e186457340ef89323d62052c6c31b31000e6de8d2d1b76026400185671b8e0264288817b20f221fc7ea80030abe029409b8dc119fa00d427040a5831e0264288817b20f221fc7ea80030abe15542b380a5113609a43f38dc11b0647040778d63114e373c36286ed0d12137a453c77b1b9a37441e2917081df1b04268805f042e052c0e280ee8fcf026436b851100fe229a0c7c0990006159c6e38099016206fc288817b20f221fc36084d100be085c001855f0aaa159c36b80a500fe1f9c0ed81e11b82229c6b18d832382052c077c0390f7603bc0c748a78832229c30c8d451af5229e2d28dc48fcf02640018555014a09a613487b99a963742134c7830ef63a24891859682f7026400185551b85000e052809911aa000c134817b1b76371c6e480990aba14446e29079110e20bc43f86c100c21ee408e81211b82360c3f3911d11ba36fa3dcc0990aba14446e2907910fe3f546e087e50f7204dc67e47b9813214446e2907910fe3f540308887105e15746e087e50d821ee46df88a711bb17746218cfd1b9a1de46e78dd1098235da453cdc50fcf3f546b1803920611ee614590e9085a283a0bdcdbb00c2144483c8887105e371c0f2817b1b911b9e3738dc684d3026413486e78aa6370a134c8d51b8d03ee8de85a68007235405280990a22371403588dd104a3ec43738061114e000c73087b91a2d000e04c84dd00c23714268806b104a3ec428882170d8241e443f8881110e3f543f3882f1a3e09a434680fb0006138a453c8a71cbe157472d48a780c213dc268806b104a144410b86c120f221fc44088870fce20bc68f88a70aba3464134916e914f251c6a891ac8dcf1b9c72e85531cbd1b9e45388dd00d6085c02f86e70aa6346c74c46e780be085c75086e71a39229e6a18553114d350e74b85491d21237628881dd03b63a8472f91ad1d021adc02f87811d4e3a943d08ea311ba0cac3998e9704ca15247b08d431d2123560528da311aa36946dd8dc900be371404c861509ba15a403788251f621e2c6df8d4719f936966dd8dc91b8a1adc3bf91bf1b9e37440f087a11ac6372c437832b0e66466c4384da389ee37246e8877f1a97352c2cb48d59b8202642a48e990efe235474e45a5a0f2418c2d24d9f86460dd26ccc69d0dd9226e035889a9aef117489d845e99f3128423e42699faa017c10b81ff036a06dc84a814907b209a407b87bb1aee346401c8cf89aef1f940188d769af313041bc4d1b8dce346a6a8c06b03b622fc68e80c501f607fc0da9095029235446bc4d7b947e29ec14d883310ce12ca68fc06b104a347c06280fb03fe06d484a81491af6354601887c49a9f20140fd4d4b8f42373a1fcc3f903713526031911c9a8f03143f2803510e221d43f187df01fa036c19182e706e635162608dd09a570f142f046e7899e03143f280350dce21c244dd199016d209601e91828dcf1f8c3db80fb0292451a331c0ef031905ee6df911d1b05029604c8511050202942b3855505821b9c161817b1cb2397c3c18e69104a39aa0bdc17b1a8e352c6a487890f06353c6a88745225505ee7398e711cda436c69540a59b9205ec6a28dc5013205ec05286631cae0264140889a914f1574747489b80ba144473888a711ba226a46ace9f104b1e842cb46638a22154c2a48e571ce60a043bf878511aa1adc7378e7b1cf246843688fcb11820f6441240a582f635146e2809902f60b1c3318d9b014a395a6a6c6270c3228726a1c8c1234102962888d43014a0a046a683d9200a39c47398d7520f21574876887e9a9b14448748e709a870a043bf8d2b9cf6017c7388e7d11ba1e8473b4663814a0a0428885530a92350c3318d2b1a961dfc3c28d51201a353a6a1cd991cbe1dfc3c28e69201a399a331ce730d6e017c3bf87850cc61a3446a86e5118623047ea8f6110de099c6ba91a51b352356399889b9cee39ec3d08e7c8cc7367c74a900d1d2505ee04c82810a220af4331817b1cc23a0c8db8e990aa63a847548eab0f4216520bdc663057a0a0404c851102f6350c6a383df21d2226c6a4417b8cc60af404c8dc502f6396446a86b51cba154c6d348d5857a396446a8e5b0d1a017414085110f161e0472f8e691cd6154c72e87a11cca25ae27e873321b123562ae8da682f7) (ReplayFast.packedGroup 6 0xab437652c38b5a1baa1e5c04b07954b063eb8090a0e318c428744ff80b613fa37cc6f920e134ae2f181f50c8634ac0ba52bd80b60a3c95e52bf85124af60e88096a5771f1c33452b9812a46ac3eb52b78d3a15843754001800208c295ac043007e178a959cf6304614ac6626851718a54abe32185e2800320843ec8000a55b1b0c85b52ab8c924a2a954c6c904f54a9e3008410a54b123425752a38786092a0d6c85110cd069e0d381ad00494a862e2862f0bc50f2e1e59282a53f0b841ab529d89ae15fa94dc49f035e400a94cc49f0336082a94bc19d04194a560ce9002a527127c0d5820aa5234a1c7e78650a51f4a1c7e78652a51b195409487ed8fda22d2945c20725133fb4328528781ae07f2791cf1f19de146479152858b621602941c6ad04a10d66285859886ab0d642398354a50301d4287527f84d6104a934c77524d149f63b287aca49f1d6c384879911ee23e4425883d249d49c624d87b324e149ee3698278a4f3126c26141578b9a055a7dfc227086e1b7c7df84c11d053eee24b8fbaa4ef142c2c952758b5e196a939c363098549c623f8451098d49be0398276a4db45347ca840ea4d716dc8c6526983461042933c6df1e01499642583aca4c7125c1b384c2a4c31aa4126525f8e1249143ce520182b24802921c497248523d616988f4a4bb11fc263525b8f6647d2471c8e30f3549663d9865ea4af215c41c82f2a4ab1aa4125525384aa0cb2928cfb90759493e11382f308ca0eb2926c5b10285492e236846908d609ac1a987a1081d49261bf84210759491e3b287b0a48b0b4c47888f9107e20f43e6832f05e60a1c39c524386ce3e82920c2d305e909b61368024a47f3e9c432523d8ed20fba139c273212d48ee3e1888e8dcf1254373523982160d4291bc3692463112426140e381c648c291ac2db06c2042c39684a506ad48ce11b83cca4630374012522f82060332916cf8f0f3548ae25692299eee1e72913c0e7028d489636f8792a4470dfc90842098922192c0c5876904120fbc910c8511025487e13c8fdd0e4e165a90ec6cf04f1486e0398356a4330a1475a52179e9e1e6a90ac6a9049d484e36f82551d8948461d7884b11ee1e6a907c6df0e7d1e5e7a88796a41b1c043ce520b846e0f3a904c7cd0e79481e240835f23bd48162e2860ca40705c4900c75307a147fe12a83eca3fb18cc32d51fb82e20f428fcc639217547de03980249e1b1b7c3ad84371e1947d62db865ea3e7210c42951f18e123e0485382f2906f0dfc12a883710860cba8ebc4a323ad47be30c8654a3db033c1128316a3d705840fd51e986fe1d6c7cb81611f720eba8f3c3d523cb11dc18c51e3898611cc18c51e189361ecc26451df892e13228eec49706ad476e0c583eea3b30dfc42b51d7820e3d628e8c6390cb9472e22a836f01814716316865ca3871b2413c51c19f2e2e3a8dfc6ad04953d0624a84431e8146f60258248a37709ac1a851b788921bca8d8c6a3049546be24a844b098d46b63f58814a353016429186c1012e417c27f51a583ae42528cec6a3233701041265199a32615540d180bca32715548dd51098d4244227adc0711eb5461e360826491ab1a3c01687d70faa3ff47b080850466235416991828003025c0418000a3071adc02c88d504ce0dfc247917b8666210c41b5175805e07448a8d15121a945c635186eca2df00ac8ab906922f545a608e9060a26b00bc74e488180e6220247ac85710720bd2333c02b226906363ea87f91ec21f5c10b8e6b07be052c333826111ea06328a4c3a50459451e43984e29037024440d8232a1b3012c86c513b8d36237289ac52f09c544c603b8401220d44ae02586ad0796093a2fac8970be9447624a8fa08dfb1bf417250f3805e025a7e0c33f1f8143c615883c3049d43b601486b3024a231e39988c7012917f62fe86449b07360c11950db89820a941bd496b8d6625aa6bbc04f05470a8c6bb50d985721a8c1e0824ea0df0e9c83750bf8d3e1baa74fc6bb0052047c74f506f8d3208ca831c69b09c5403635c900ca073155c377500d805204948304fc7871210427e0c13506e93ec628886f29d53053c8014ea78d760992752cd9d0fa91bc6350855b0de13a8e03d827c9d431aec02c81231d3f0cac04a906f04c93a7674b80969d3715843794e998d8e154437840fd818a0cac07e4e97a34e1f5a74ace9304fa19ac127824d07620be419b847d07fa09da749c305077a0922748c6d504f53a3e17c847c9d1b0d0c25a8f649d1700a408f8e8780aa443c82f80929d0301b405e4e7f8f6e1f7406d4e7b83ba40e273bc4e31f821b92739c039074a08ca735c06307be099a734c6ad049d399e1c4849d08213996335824c9cbf1a8c2aa8e5d8d8e1bc20cbc19702ad396e0ca90869b8701ac0ed80bc9b830aec020806d1aed36ae351824c9b5321ec3e382329b4f00ec34d91a69b4b367440c4da19b421b926d1c5c902ad360e40f87f502c935ee81d8fc709c535de36486a3220e09ec1278f7f04991abe357824e9ac71abc1264d51a36206426a5c06b03b602da6a3c4d122d21bea6a1d1a710fd347e02082489a3b1f1444385009a373ff421082329a333ff41194d1780de155405d49478086157c05d48dd8076138a46ac6b7051a0992450c7d70faa3ff47b0823320760994133839f05a6123c3e0884f07dd)))) (q (q (ReplayFast.packedGroup 6 0x15d2422c4d310894bd61ae92f49fa701bc7e952af85524aba8c3c067230d4a8e35692a2a2131b1c88450f78a5e43da8d2c06b23493a4e1588e929163011445843138d520c4a6b1c04f1ac5467615d919c9f2b01ec7ca50a3809e428a97dd02722063d9c3658776a5ef126494a52f5894a1ca41378fb6a40320147a781fb24021e6a976c26b212d4b6e2d78594a5af128c08c820a8c0f1b44303850e8d4f1a9c2c052cb8f6a3f7a95cc7b5204d486e3238650a3ef10fc25951cd835e47327b9c38909063dfc7b983cca3cb081c8d6812aa393031401888eca377192c0bf8204a34f0db4264516782123d62885c49d2375440e25387aca1fb066c24f840ca1ab0d4c1ab80c723ed433e24191e5079d43362d78582a0f701cc8455041a0821652833c7d1040d410684780750b210f6e1ed832ca06701b415380ba9d3b010415992ea8627011c189825087e700bc3468e9d0d6a00bc34686212392138a1f8c3f308c20fc27f1c3ab02c93f4e2a792dc9f833ffc8c94e739ffe23fa6bdc6c9055e1bba643cffd0461320e31486270c423032640cc27023e30ba63fc57d18a931f6033896a98f30ac41e84c758076469a639d06704c931c62d6859298df01c40de4c65857e23ba631cc4b18a214546264c3f8d3630fa61dc69b007630ea62fc17d187930fe01d8d7a987743541d58da8986f00bc95c4c33803241ea618cc2d0396433c4104c2d8d3639ca27ed04109f930a67f1879c800b00146234c1f88f611d48b2921b21f9001662a8c1f0009309638a87b0983f1a74140847511de02943d8400598aa001435482810612307c9518c4125d6013c611c04b0bd100160029302916701cc8664005800631846118005001201cc6188c25023a047c4598c2c984b0a046208c1f000631846128c3f18463204002807b18fa17bc2918c63005a072402b9136800b0a046208c1f000631846128c3f1846318c0168c810392015c32190fd190e183c61480050faa024c28885231f2a31f2002c5f10392015c140903f0fc61fe48858c7d184244a4191833f07b230c400281909853000c6308c23023a4334618811f024630b42bd8c7e984b07d432181f300ee3fe42008fd30c1606f2611c2931885307e0018c25183e4bb497e4c1f983e4bc46114c2580063074620828125d60c2402580470012009c027911f18be3f0460c8003183a0a046198c3700aa30946408c73185a31e429781d1018a047c0498e870faa31f43f191671841309602a8c25052a30ec6148c6f18e20734437811f2205317e60e82810012447c6324c1da5ea308c60e828b183d30de63a8295190530ce61b82951865306e62f8c1b183a0a0c60f4c419882000c14092d720661a7496552d785024bac023804f0b0140ce1408c6125ae4b6c8198c60916707dc45952cb9d324b2a632d2d70b29318697d92f7184531663ba841698834c042da8c6126060a0462086a906123a6c1408c53051a0a546228c4921fa4a8c62d877918b1310698192ff26060a046204c61a6060a0400492eb18c9310696f8c60986330dc1498c30987f31041498c3ea607000c60c530180063064140930106120dec981930589823172981c2811d364be6624829518a54bd697a92f8a6030a04632d2ff25be1584630d2af18bf3184147828918bd3186632828518c14bfe621829318a54bf6639829318c14bb614a92eca5f74bec633828518c54bee146829318bd4be6639828d18c94bde60e828718354bd614a828918cd4bc6148829518354bb6611828f18c54abe3649196a19b07dc0f9833f023534ae0eb80b691670c3c07543b58d9222ca001cd2b0006311436488b3188d000e0018c4905020a0c1da4e5d9cba0a441458c5e9cbb31841438c649a57000c1408c4918a60a441dacc431cba311a001c2810006079469590cd21fa0ed434e92c8a19b000c0ed81e50502190c97692af0d3a15548669192a5db4abc14092ed0de54bbe0998c46a5db0a042b292ca9a570a04034806d00de34ac957c281188e4bbc72e8c428007000c6234d2b814a1662001c2811cba000c0fa81f3187a01ac0da81b3080a10046218d2b25dd397602092ea9a571bcc32185550ace182a412c69d1cb9000e4128281017e000c01e803f008616042b192ae904b000c01e8c47008604f42c0400382ee0a0469592ed188e22f497880bd104a000c2c052f3a5de310a001c6430abe157496685490c1a087c97780028cff07d40fb867f0d020092978c06f188e22f46958592a5df31141438c52a5db0a049758c469a5734ac09e8c469a5715dc1408643017e158c69552eb86124982974d06922ad43c635690f0a5cf21c419192e69b071a641d58d82a5cf3d8413252e58d460ad437752e39ec640ea970c51909f94b7e15f8e9aa5bb04e401e80baa5b7447c2ca52d982360d1c2c852d7867e01cc88f8e90a5ab0a1404a52d39842164a8bfc32b0d7645fa8bec1f703e601a48be8c46a5a31b4428750ed8d160a343724e919842164261ac125184d30ae7a484ae984b14c429c8c76984301ec7484c178a6e1a3c14990ec982b305c60a811f0242308260acc15024630aa60bcc17184a049461a500d8a3e4032476c8ed02c94b3e0e485ef23514ac69588c4aa59b07d40fb84d700860092965c0a50b214b2636486eca58f1dd420850cda19a183a962c6c925893fa67f48712a58b) (ReplayFast.packedGroup 6 0x213411788191ec2099413384a7204e440c8018f590e2a1d940bb80ed1edd51063da8c5d0906383c9dd93a50712127c245847d05a2407c431883f204e3d6438a80ed066550fe3ba87b0a42f485c432541b88e2506aa1ec19321354de65d2864b26f10b8e17186fea8771b743ca54398ee21ec2a1bc7230dfd50d681384a71eb2163471a54338a0615aaa18c0f5270d50be40893cca85b192c7a6542ba7ca2d52a14c0d71a01509e8a9937b0da60d4aa12c23d07a5508e369933aa8431d948a9541f8dbe37c29d0d21d27424ceaa0ec2d70e2e0ccaa0dc38b27f9506613590fca63b05b41e652fd823a4bf422987b52639505e7ef8378a82b2f2c07a8b36a8272d5407a8af6a823077c801540da81a2c1aa07c7b51bf550369848b3ea5fb4b2c97e540ba6122ffa9f5c17107164faaa04c2f1044a0f4aa03c43d09654e261119388a80b129495c83471eb13eae7d581fc9fe31cb47f85403988e3dfa7bacf4f100a120c90081fb03fa1e6c3ce847702b2033c3a98f74a7a70b7c23e53879e8e20fc9c38856a31306648c452fda5fa4f4c1c492691ece4eac2588865100a4fd49f7540186561cf29f6d30917014f4e9b084b110ca4bf440293d327d94ffe38482d305e54ff684d8f58a7f74a1c5d453d3823a0ddc9cfc7b5084e3b5a97ed3fb25fa0e249d584830962480443252fd89420e2424181f321fa066c9e98f9f08fa094c367820d0e2a0b749cf80ed022a08dc1e692fd02ce05b44df8024a7474e8c5e94f758e023dd29fdd361096221947a7879b0ea61ed470793b9046e4ea29fccf9103f54bf6245833525fa407a98dc4a726354fde241847d079a090c84353f590c621947a3880527e54f4e241838926761dcc9e9939e9f273e4c40a53f3a7e24f349438ba4a7e34a1c58353efa50e2e029f6d287172d4fae0c98da2a137045484d53e98316192c9f3c4ab1e9208129e1c84d107e095421193c2a7cb2bdc9e68b70a7c70df442b53e188ca0c9c1f653df8926081a9eec7b518b94f6e1c49269180e192c5e280f50926081c408838927b3120c9005155822e45529ebc1f507163df29ead3c903f54f4e11b93c4a7a318540f743f5865a11941fa53918f6a440a089c11327214f3e121816d07a51d2e3a58776a79b03d42499324a73f43f40cd939f04f5487e937921ea79734cc9378dd4a7933eac3cd53c7907a20229e2c17107994ee621e93b8a78747fc232832ca783140c2c852a189d24a829dfc07704f54ef60bb83f0a77710fc2138ad2a773109c5b153b788ee0d4a7c8cf9109614ed67a484b0a767123421f8c2b23754ec643284b2a75f0f4c6b185e8a75b10f421f8aa6a757122c2468b14a75305c41e953a7834e400a9d2c43f15854e8e07a8b3ea74309fc46d939f80e608329cec8db00e63d629cdc4a10f614e66168847c9eeb3dd41e95379972e2e949bc8b06a72f11dc236847b01314e56572818b15394e4e23b846d079d4e460868024a71f400c7c581b8a71b2b4c5fd817f16514e2e1e783d1009609327f8c4a526760b6c08c92d71fe23fe41ad538987160092993d341264d4e1e19683e504014e1694393839f561e7282bcf8920ad4e069ba922aa6ff1d4c1ea537d82e24cfa995c77326554dee1a9936f06ad4de60c582049bb338b46e282871bb14dde6978d2d050e34ea04ccf9f013211f29bac48d09122ca29b9c0471b554dc602390a0a6c3122c9b0536f80e6441a9b6d28726d73e4425953699a622da45e28bf324de3db26f0cddd1bc61de46f053679a0237b40908d30a6cb40a48478f8ca6c723f443684b2a6c312245de535f824a34029aec0c71f194d6e1c6847ca32308741e1824523214d660c58200a6af19bc3358776a6034c041ea481d919220729aac47d1f3e0b7c343471b919a1c6a747c48307623a3a9a9d0791c514d46034820ca69f327c6e9934d80da09da9a0c7b526823f7c9a4531d9fbe4c729a5c465065d4d261bb8dfaa68f16b4988534586f637ea9a1c0cb05c94d067ef931d050208dc173851109d2387461f8dd0a67f13a431d85e8a67b0ec423e533b894e1ec299cc7290d0d4cde1d8831ea66b48a480f532b8eda1a1a993d32b0f6a2f847ef8bb3203e21944028f4f266a13a4993533597c22b2c21f8e0ea6670b7c37f53318b5a161a997c4891f1d4cb691484b2a6571ed47ef8bb317c2106425988651e9e13a440288631e8e4c9c5f0848b15961164250902317d646ec59091032653101480153278c7607ec3cd81590ea617a27b1c2331ec6099a992c64b040d4c8e2d69024a6430ac418f531f8b5a160a98ec3791bf54c6e0768f58a63303d498bc17d04014c5624f847ca62705dc0f5531189d215fa987c18b261b192c102530b8dbe391a984cf811f564a1a983c43b09654c0e3848e4aa60311dc18f52ff86360c7c16d8378a5fb20fc431418d80c606328a3c5a1228d424628990908b4f144c2d34e95853e3a5297dd2f725f50fce28b83f29fc700dc7f14d7b8aca35ea63ec51d18f945fe02f917ea1db1adc87652bf80b24afa95ec523257900060198000a2df14b48b74ea38daa3a8a89cc061227125ae28e896a9d3f017c74f52e180b64b82934c4a124d1493e21b924ea417120c90548918a7222428a4c037229140e63509038a0c700cc83143f982a60fe28d1c62323450e1e10d838685b3086416c457589a6)) (q (ReplayFast.packedGroup 6 0x13f40938327098e0e24206840f0f421dcc71d819f032a315c4dd89bf17a64fdc36f81f718a60094376869f279d38ee1c4840f0eea1dcc2068cf31c7651b460d4c57871210340cf819518ae3e249fb4c5783ee311462b811b065630ba193c127071210340bb84fd11b6120c5aa941315ee124c10092011021049e27e88db064e049c08e8ff5177a2ca456980f5011211046998ca100d2361405b4ff5823a10ac9f28dd504aa2b0c044817d194236240358ff519e518ae376905b0d8a1eaa12cc1590799049e19384fd11b60964315817717fe1b7c5948bbd01ea04740b881e728d201fc5fd8127279951a60f594690c6a1bcc69d546983d6079c31a943980d202ec6c2c00b023518ae5948bbd01ea04743158c451a5e3614038811b00363ffc0de462b96522ef424980f504022ffc36f8483023a049c14482851a6638146c48dbf00e251a4122838b0dda416ca1c81bc824f20543f5812b024e166c2d080cf204a2fda12cc1bf287a2f4c21586df1baa381412c86f30a2252142f585030c6a37fc701862b09f552165e78769290a3832923c715248d4f96a1e8b14864f13f446d8483023a504c5b18af7064e2a9c0be842d1b1234cc0388ff528d10c9e46d84fd15ee2d8ca098b55064e37549f2817703162dc40b8863103d54f962478201102220544098f4f108621441fa877d0f350c9e57b8b6316aa123ca09832727ca08041ef8c491ffd0c9e5ba8483102220544028f4f0f9a48043cd81fb06fa1d4c0ac87c1267e0c9c5b685a1290f1b7439e5483885205f46c48ca1218601ac05b4f3783fa3cdc0935481a9020a3c1448dbaa90332741418c9aa8ff51fc1458289195551fe6ee8295193913f6a3088db023a07cc27e8389081a43f40d78cf31c77120c1c493d3081e131c3b987a11f3e11f417c82fd079a0f3c2ee8e3b201e42d271dcaa713162dd45b8932b0c421a7c71cce391c761cbc71b44fda8c2236c27e9481290e27844ee8bff0dbe520c70286f327b602b4a3f548397fe1b7c4ee89e127b6090ca3f9483015a0a0c3798dc8a90f4bdca1e8bd3179e10ac36f87691c1a3814a42c6c50eee19bc3765483848602b46dd86f305223772a40c4fd28c2236ca4092f716e226244c590031eb2064c0ee9483015a426aa41cb750de62db436e861d1c6d520646d84fd1312262c8018f590326426ca3fc24302da03a4a39c4f500a113f646d82e7072e0474a398ac316aa2ef404484291942375405f900304b609642888cf300d60e2c05b9475004e090c0218dbf1bfa140c34d823509fa37faa39d47328fe50f4569808908823282a3fd4610906131ca3988db154e2d8c2168ca101162db47ac900316ea51fc2d68e091c0204943988d03061e381aa3fc10f1312262c3d0858d1c1a38043b4812516e2340c07481a6a8fb1684095547b909a200aa39c1f311b604748018cf300d60e2c7ff81b8a8c3236ca22c11d06f150f612a946099e7120c0358cf3016d4f6e801943d1eb13c2e1488dba99e7090ca2248db87660e5c08e8369178a302ca3982a919e62cc407a8f0b264e4f6c60188db00e651e636e8d3a9e170da41d98bc519e62cc4a3980f50906047456d8f0b07123dcc23e87b5202235027b9c8b3185d3c2e5e280f517e605f446d8db980e601dc6944cf3a8e60ecc1b489f5023a33cc0f9836927023dcc1c4827102ce4fda679d473076604741b48adb03e60a9c9c083891ee6482c3da9103204e408c8ad8c070bba18847858db9038e33caa39c36928e60ecc6058bc5166203d411b8397023a4c9c60185a11eea1fa446b812b00fe0b2c36b873d0f6a1c543d7547787662f145988493023a2b6c98c8f75102151ce1d98369046e120ca398389081a482c1e690fd0f6a06bc56d8c070bba1884720547580d606e2a39c3690f6a0ecc4f889f52206409ca3986cb046e120c23b82dd05be4e4c1e687450eee1a1c34f82cb007e4e9aa39c3690f6a0ecc81391030d962fcc0f9848308fa0e343bb8e0f252a51c62168adaa8df1cb47db546d983a0914376546b8936131a9fbc48308fa4fdc0b69086a8d33124699847d00e240a2867c245219d519e90e927b0f55519603686bca8c701b4883546188563752a2fc3691e8551761b480c0a11701b4845545b887e379a1d9c4a9076551668618d4aa8af06bc208545582fa0fbaa29c715066551467c684770799513e1be83cca89b02240458b6ca89705f46c3537f83f61e6c0ac937ea893213441f8f59200603b40bb832d08ca0faaa23c08b193d511601f83cca887510c21d842516c5510e5698423154d50c6044808d15c10ece96583b2a74b0224650539d8f6a383a9c0c4a727393dbe432901e903f0e2c0a783cc8767047497e82e7072e1ed462e8dfb06f20a0411b8dd11ede4eac9d28419054a0afc22282bd096637947238cb110c61a3c35b802d00b220fc426822f1032207c7b0903f0fea099413383b327021e9c72a90d31b2e06dc2f585011c52163c2c48d41024638d29c0c4b310c64eac7278327270250c43978b3e876737ec24187af0f5a1c543b283b308fa0bec1688d15023e0cca1d9c419072e0df41d983ef1ae6052c0e08164a74b383c9dd93a50712482c3a99441a42e407a7b7c7b5023a4bf46fd8379046e374414082e7072e510420c82a5057e111415e84b31bca391c9b08cb110c61a3c35b8059107e) (q (ReplayFast.packedGroup 6 0x26fe64f89bf01122b0a649ccdb1d720a1473e46b189060ec43584c8d996a0a1c65e48318856110456944fd8f5e1eb4391932a876703d412a842b2795052612a93ca8147028c25280a3090e0ecc1cb811d0936129c2508bc516622fcc0a48419264e300c27e845315b64c640be8e5a89fb0474051849b072e4c9c1d98bc5094e2cc407a84a117e62da427e8255106202fc64e926f191d20c61d980a309362f142508bf304aa0e5c27e811d02924c9c6018419094e2cc407a84870dc60a644188f47107e213410093cd066a0cb40bb8c0727c21d9480c41498766028c24d8bc5094e2cc407a84a117e611c424183970292323411b83cd02e22b6c0be8db91fe610b46c44c8d97e62da493d926f04ee4d3427e8c95192601dc1f18c8c82930ecc051849b094e12845f984710906052411b83cd02e251da0a4c3b30146126c5e284a117e62da412a839709fa129c59880f5023a4c9c64e94391a5d028e0a492cb0145410e396835aa05337941f08e0e89fb0474046932718050526051835f0292110c22784fd05b633a639691530da64dea46cc51719d113f6051835f28de028a0a4d0010145049e1c4840c81470ecc09380a302923fdc81488d9055a13f2814c0a3029240a42229380a05345949d084011c764cea7fbc25308a2113c221934d04ee49bc03b93a120864d3c698941301ea022454e4f5f811618a40ea4e5b9026022c314880103a923665e28b69166203d4241811d26d2311c6988389088e11f456d906b11b1052609381491bf534e60359350829305243da49e191fa1e7a358c30108f905260518443089e114409381490d6227848458ff700d234c4a0980f51eda2ca24f0c06b00e2396a358c4830886113c228811d1ebe1ac44f08317063640a469c908b977a2b0ca258b149a7334e469880a5207a504a4f0c11d211e34a44f0904396aa2ef45618b15011205f464c46b188a2113c2218f5f023a090c05b86b11fef26fc5538b6328962bda7afc11d218606cc05b801b0236396e35889e1937e504c6984149834e05224dfcf6d11b22b4a0d3d00300e23d620a4d003029227840f981270146113c22189bf0906114420c82e7072e396c7cf847d034e003401381b91ba6327c6de8285045a2a9c40c808b1b3a2db42818dea834f0b742419087034e053c1ea87531ba6327c6b28dbd050a2a9c5b18b71039a410c3cd4e5b85ce0e5c08e80bf016e14440068027008606e42818dd31b7a37a46f590790d3621fc7fe82348293400c0a48f589a73374c698832b1be91ac65aa88d91585052608e80a3089e114412180b707820f0c4f081f3024e110c4df84831a721ac423e908705fe0c040a480ed1ba6327c6b28df71a0237cc10b8059005604943488ded1fc216342688df50dee1d54068923a9a7304742278451048602dc122848303e64f4c264847d210e0c040aa91910f421bb46e98df1193e37d46f9828d0e5e2dd24f0c1270146113c2218483044611dc1c583b1062e26fc7ac80c71a7126fe4df89e11eda262a69cc0e9004934a601e80b699e7426c10548a7a0b61bb440fc6c50f611eae1be87c0881709542158eae84e309542148eae81470ecc093840b09061eac051827109862f1408e88a7046e120c1c483cd24160ecc261929b180e3d9c56d85dd0c4237ba3d5c40b046e028c24184c3178a1eac16786c91fee01cc03b820b1cb51eae24184c317e6102c11b80a3178a27c44fa811d00da1eac56d8cf316624d9407a817d1a52207c0d94cf3a00634e411b8483103e51d46798f589a7308dc241803f007a5142679c1a7210e4d723d5c0a300da422c20582af1fba120c2618bf3178a047405580b518061eac598936501ea34d469f8d3b1a660f8c2908d2903ba34e2205c0a30906130c5e289f5023a2da46f38c4708160e2423e8cf308221b4c13d80732526396e69880f5166133ce6f3840b071201dc13d86c91be20a4414a8dbd193e090c72d8cf28817094c13c934f0d920a546f840a38906130c5e289f113ea102c11b82c5058e028c5f98389081e103490583cd0d8a207c03587450d3e00fc012868703ee4f4a051c4830986028c56d842d1bcd315e01e80b88147120c2618bc5081608dc162811d0156028c3d588a796624d947af47ab93e227d49ed440b8906130c4fa811d16d23db46f38c471ba62fcc1448389081a327c0358cf3032a4fda093c12708160a94a2282a522ca110c260921d0f55102e093840b088a110ca22440b914e102c093811d18ae0de27fac0f51a5d3dce034811b001622f262bc4c118ba13046f28e8f1ba20a1c1428e4719621bcc2b2855f0aaa38d470e8e290d3600ec8a38bd311b709545ff48a7824e0ecc1b482bf09fb302c3da811d1c8e1b749a08c028817049c1d982e7072e2da422884c1154e379462e8e8f1ba2102c658808b010e08b440c903f114e504c6a0907909fa1eba453cf59204e163c9a944fd8b1e38a2205c11d017e14442058d4b117a400ca098d408817010c61f8e1c824f236ca30812709fa315c1c4821f0906131c20584110da61e8413d801900da3dcc1e788a721693dce12282f906121bfc995440b80ee102c88f87b098af0e2408e8b5518ae504c57b849304a6120c7b9847d05a20cb490088409c7722041064c57a0063d642058881267513f646d8127064f487493d87b0824f518446d8483023a) (ReplayFast.packedGroup 6 0x32455a8b49286213047ef5431823a05f40448d8728b2327a65fccbf27771ed49dd53fba612302a9ddcfdf0191476e9dd9470997f028c9a88cbf08fe032425284c306c6028ca0694832862526c8ed8c4915d205f47ff81b71b1132fe05193fb197e50329fdc0a326a132fe23f80c9094a130c1b180a32932526c2158cbf23b71b7c3848e051fee381a65fc0a308fe032425284c329320d8ca4d842b189212449fd920322a63ffc401837d0eca32fc42691daa9374c245ba5499814611fc06484a509860d8c5a48ba908561b7c70286f326fa1a7c4535497a7762fcaa41d483172d52561ad91290b31520e08e8ab516925184a414cbf98264c245d248eb91d632fa901d20326d1524e96b872d22a652462ca85990b5a4532a47c2eb0f31523634e862aa91707ec8e481fca913140c2c95485830205f459d51ada35a080233ec67d0cea1ddaa3cc801102551de27485e291d71a94389485590aa23aaa39c6d30eed502e3d0940aa8db0b84066544d8442087c1a9543190622d8c2168aa69a433b3c73682ef1a4150661e693ed049909b68aa8351019a09b2a05c34b081d4ce63929338a7e7171431784e90bc13fde34e86ed1edb19d438941ab835606940124c9d8712506237ed3c903f9032605180c9023a1bf4221844506e2111c1cb93f3193e4c9c05f46fd8146047437e89bf86ee503a37ec49b023a028c064844f06ea1bf42288ff7023a0dd4991811d017e327c4df8f6c993732ac64e828719351bf608e86fd01460ddc37e940ea7e7047499394311edb513455346fd8146032408e844f06ea126c064844f08a2028c08e9469193e518437e940b1fee4c247b68b748dfb4fcc56140cb81961bf2a34cd29007a004c0755461956a02245a44d399a7202e2a2dc805250d515e2e68644a7fb3e249fe544b8b5a3e52a21c813284b20040e952c7892603d49e68201174a05dc96353ed879a1ab41e8538b893e103a9b2c07903714c5617a92fda14e1e7a95dc389262948ee1e7847d044a0b44179520b85da1f0265fc3cf0d524e2a476c253081d0a763548fbc84e33ffc0db422f82da5092064c0c927da3cf406484a9197d032605180c9178a2e7406b928705a6202441e8f83181503269f6847f11da032406b82d328860e249b240c9a7da11fc47680a3023a08bc1c48495079e0f44900804b02b220440fd880d11fa1e74380827103e6032423e427188fe23b41c483cf044a1254051811d160e482c7a0849304020dd414e8177024d08be05192fd17522ad44d089a527da23b49a8842d28960df4238838b28ae4e0411781fb03fa057c0ad80d104e223c43cd879d0eb21d54381923a84e3123c42b82d71c1651243ac875504b908be9c0847106fa028c55a842d091e26844d283971006203442b88fd05aa0b5c3cd87590eaa516c1db8271050251246df825f257608baa2dcd6702be056c91dcdd504bb097c12e923aa8af2ad458380f502fa34cc6c4945180e206caa25c48f08fe23b4051811d079e0f44900804b02b220440fd9319101a2c1c47e849b03e61e7423e87010193175c2c280c901d54d961e783d1044a05649b2544582d60f42a21c2d301ae4a1c4018809107a0bc47c1822517fe0f3ca20c48f27c54e867ff8ba484e312645cb8ab5023a0dd49d0827116914d969b281f8a81301a405b53ed81464fb297ec8ed014650245e28b9d250e035c1698809107a4bf2a04c8ed014611fc9f6944105a647eca04837d07120b4ca05848f10ad510608e80a3093611fc261837527da23b44d389a302e20f4c1e88225047a0acc15a83890716079c0f893db1752482c318933f037a2e8c0389478a7db4fb45e9540981ae20e497ec171281132fe08e80a306ee2e7497e945b156923b64768753014632fc9b49441173950be84780092141485e90b84b0a7ef0e24a2b53f381122d5279bc5a1025923b64768f3727ca028c0f98ab517524fcc05187530f3623e447d87eb0f9e07f406786450baa16042cd85ad0256022c5d153f381461d4c3cd88f911f61f343e781fd019e048432285d50b0216142d6870117464fc636e873ea78f11040ea535d9842165a79bc8ed0ea6028c9ae849b281a4da424980f501462ad43cd88f111f63d1c3e7931904024fcc5cb81770eea3f1a476c75326d2028c3a98f3708fe4f1c24c8cbf25ee06fc1cb89a513422e943cd88f111f623f441f884d0f9e07ec0b881fd019e03540688f6720063d645cb817701da1da424783f504ba4fc442f838511d94fc605189a3134e07cc168847d07724f6c0559472a78f1d4c0518cbf27ca4f1a9f7c38924d14f963a99368a78f028c23f8b0727ca0e2493493c6a7cb028c583849301ea26844d281bf0ea60e5c5cb879b11e223ec7a393870f9e080416a81fb03fa061c0a580d511d94f1e0518ba5240250ba9d6cc471ffd4da69e49286a6cb4f1c17843db902220543e0884307b54d763a980a3197d4d4e24c8fa0a6a3502c5cb534185223ad290cc80d13c13cde08e80a306ea4322661c0d71e6d32fe9e493ee996732fc65982911985482e07a93f1160e202406b82d3107a0bc28c8d47f194237541468e04903f1b0c40f508b85b60d7418c4e5b850a33fa646cc8d1cea48646684c8d991a0a341498e569b73140c3064d2fa88620c45b44cb5850e375212cc22504b109ce0cf8272992b4eb45b4844115b5))))) (q (q (q (ReplayFast.packedGroup 6 0x212c3e782d123d93b2e24d8481295607f40678c470eb63e5c47888f71e8e212c765848f06fe108442b82d11f593b2e59493cd28b134e6380831a8f23123c8ec42ffa70212041b48fa303e6126c0518ecb139a27445d98bd91596123c21682ff1f720b44a5981fd03f6034406a815902b653143c887550eb234e4380879d17de23c447b883f10ae512440083e504ba075408f941c9a7312041b48fa301462b2c08e831b0b0a08e42748be71a72511a3c8c48106d23e8c56594c5085a123c24d879b11e223dc42b87cb28920f9c3c854c58c4218a45f592a117cd51262479448a96710b40f980a3100e203440088fd0f3a1c047ff8beb0c4206040ea808b0b0a13a45f3523782b2179a17fc0a317b212041b48fa3159610b40f980cf03fa201c40087cb246e0bfc7ff8beb0c421da40c0879303aa1b5c03f82c8a46f12040f9849b1f7311f41a686449d9712041b48fa3246e3b2a3a4c7490ec53b2e7dc8ac31d963f0e7e191ea9f73120424d81f329963ee416894ab29de52a6247837f256f217ca544fb98eb63e5c7dc8faca46f033ca5581fc9d97532c56194c5177931a624d86fd090248da451c0a317de2ecc590849b18d252cc0fe81fb019e05642ea8fff267e2fac5f385a10dba18747648ecd1d96207c45192b70b0940b6343932b0e4e1ec22eac645205a17543b194fd8d4a1612a7dc0e9062d1d3e3a785cd072947b60fe91ed07594e86a7d93a117c153ee219842117e553e61c8840ea9ef0dfc1d654f586ba09ac24e8fb684db0e4c13646ff85b609bc1a786870e1e1bfa1c9c39308f953ce3418023072953c68f58ae8a9df47ac56954ed86d248c624a9230a9d73e9c40854e98862539e8b091eaa9cb087410f82c6a9c7163410554e1a9423dbaa67c46506fa533aa6ed4dd0896537ea528aa6a9bb3e9437e4fa389323e8aa6dc481246153661c78410a9a3120426454c9a94a2b4aa4ec77522a5526e1768856a4cb49942335497807a07b2a25c3410b32512c2ca5283858e4a0c166543f886610e456d542182c23592a05d299154d1ab6356804704a14fd6250943e8ebb125422484c48eaf1d5c3ae8668a6534ca422c53a1884e2f629bcc39f05e14b1e135910b06aa11dca0548eb98ba3ffa37ec8eb25965344a4e8b070dfa2e5c47580a3171a1244a4d83631f4e20449d6937891d75274a6886fd29362e040518b8d023a4b1ca64837711d6311c7ff93f4a58f2c1c07a80a3171a2e5c1bf849113461d6c2108fa7041250849088811174a11540ac82010b8a18c40bb860d0bc63ffc0f6850b25991bf6a4e94d1160e028c5c686fd134f1234a6b46fda9a2526c5ce92c7173a0d8c24a89a3134e028c5c6875b1f2e1bf447d80cf0f9e311c0fd949702b24e829dbc20302ee49fc97687a1276d4e8613591530e5a19143b9876d06a60d542e4939722aa13cc12080ab00a14b1ea688b812936112424a949d160e028c5c68fa710224b1c9e6847927415096a128806a9af3e9c4328433095d53265cb841b173952e61c792eca93b5324a5c949d08663e5c7bb88eb896623aa1a6c5c90b8e0e52065c34d0195535622480c0a99b18840e954c9a99a5322a69ced31fd23b3aa66d4cd29a34a1c40688fd1f2e52e2941c0412505533e2078253065d53360518b8d1f2e23ec3e78f67292d5326a4d94cf29925332a67c211014651c45d982d301ae4a1c404883d1f062fbaa66c0a3171a2e5c1bf875b0842508497b8ba50ed2238c90886150c3a05647978ba2a99710e42108ad2a99352e420c8455089253224f0c85f13c15326a389420a98f37cc6fb8fe98d4a3fa2a10c0a3172e2e3455a949702c20dfc3ad94208fa71f4c47854c586fe1d6c0b083aea9871234258549ba9362d22a15c0a316b63e5c4788f47285640660d187752031530616d8f9d063252fe02394bd8d46093a19acf1528623c3a198c33508c60cc2a5dc4f30b0952e60518b8d26122fbaa5bc69f0dda19dc3b154b58d460c6aa59c0a3100652c67a393cd295f3ffc5f554ada1461aac74454ab901a52a647e8f96a94f068c80c54a5a81a3e5aa51c43708822b2aa50c8051e9e07ec1d4879aa6c32f149b0923f0955527e1d5879aa93b51c45ce5499891212ba7d4c8051e9e3ea2a4bd1eb250e2ad2a41c03f02e951a616d9468a61f124498754718eb64da2a37c66b0ec551a6674946ea8c3200c4788fa983fa3ea43ce54599ffe2fea357c04f0d5d48860c5864b07de488410254318d3e1d8a211c42317b210bc5f94423883a108c5f054219f860ebaa06c8fb0f9e47aa9fdc00d002a02da90cd21903f932d665a8e04a777136c26b85e0a6a3048c64f4c7998f20f527f7c4a31fdd32762298c9ca63b0f4402583cea06708f498e40c9807a40ca051c0c90422028a8edd0590946476c264520389ea05cc2f151db868e409a87cd1db292d32fea0c80410799028e05193ba91d74fec5ce40a388fe32fc22180c9093a480c7a083630712028c08e9351293651c42208c4921f223ac9d280bf28d24c7a9a8c0a30192047455a8b4928c211046248ca121f202fca3488eb263d480e23f8cbf088603247a083630712480c05180c917522d240b892010dbe0f44a0c83cd11c21d4c02081f10c2a50843c64cbfa776028c9a880a3197e5034227845101925164a4d8fdf098250c4a38d30915d15166051844f08a2) (ReplayFast.packedGroup 6 0x54c2e68e5b0c6a36e272dc015001a0a0408e80bb19620234a0a8d409c77126c08e8dd928c2132c23e858d184e45f462781251831318624d81f3222e4bea619d45d07fe0be48ad84810936317423e83fb0f590ffe24d87ad22b6082414083ff28ba0d7c24d94671c7630cc63086f30c561b14337877718e3140c6384c33a2b6082414083ff28ba0d7c24d94671c76120426586cb0b1a1c8c61986f30c5602943508f729867082497980a3023a3764a30902f1865376600d8015023530ce1048dd9023a396c9bb8c329cb7047418f906b1936049472d8cfc9867423c17d874d18654dde33791159ffe1dda1ffc49b0f5a0824a2e835f22b638ec140916507fe318424d862b0d421bcc26580a51ee716b42bf4c61a6ee4c2c9d143ffa2b651741af8209050245943b2844b1c76126c20c811d1ee6132c2c6858f18c218ac88a86a10c2a52cc60c83ff014a161aa59c2090146022456594ab8eb6238a630cdd918c2326c09283ff1a2938ee24d8281014607cc88190271c76416480184050b1e163422d92fb2822076c3a6911519360bec6ec81251a29456e1048281023a52aca0b401f9866007c08d4e3ba2b638eaa58c1dd1c0552be2c484ca8007000c18f54aba8ba1204a35549f858e0b1405a86eaa22b1bcc88a862aa8d3114c11e80ab058951863a68394a4431244910545d9fbe0824140811d06ea37eaa2cc45528b94d2e12a842b269647faa2ac277269a01dc0f35449832a52e2a23d1f3066150fe9278af6a857493c5b148f385a623caa09c44f24b94d863798e46a66b0a3475c53298932400a8f2c0f523c94c9e5ba822717514c8692a90b12146161298cc6a70e25278617483a70732278291fc2271b79227e0bb889e9ef71c247bd51ed90c612c28ecc30f06ed42765d9841b1779422616987c09fdf0dfc20f945498df107c1d749f59e9e1e6441d87c107420bca476c2d310761f041cc93fe84db204440a87c110860df4476832c841308243da826c91471cb4a7a41ad86fe1224a4c81ad07d908e611c94fa84db3f7c13646fd8c763cba136c20904da2da45aa848b0146535c5ad42b18b1a160a136c2b108de0824051826d0dfa2c845d98be11fde407a37ec2090f6a1bf4158826d211208241368c6f04122f141368b3101ea1bf44f889f5114542269d584b11bf6219418288051e9e17546e8505381ea50b2136c26d04121ed22ead49f03f509b66fd82b108d21ebc38a8209014604741368bb317c22fbc245932709622f9c43485a10f9a521a136c2b108d21ebc3d686cb0412028c2ea826d252a1ddc3a2875b1ca53fbea588862856308243da82b11bf53ee60b081751ac93eb600e801702353cae250902d0e461ec2765c7190db21cf26a8cae918260584a6646ff8c76207c85f42b18562082408e86ff0dfa028c6a88b2117662f845ec8bef01ea124c99a93270e022f9c25885a110c621944348f47270e20143f5931904020b440fe81fb02562b2c0bb80cf02b201fc99081e69aa30ac410486ff18de4eaca6b4c6f8f6a2f1459880f517e631746a08fff0c8a301c2e4818b18de365a158c3d90dfe0824051811d056227344e88b2117662f845f780f509264c9c5f384b11e9a1684431886510d2192c7a388050fd608040fe81fb0256052c02b80d101aa07046a84ead8ffa0642158c2090dfe1bf475693ab0962218c43288051e9e52840fe81fb0f3a1e6c06787010746215c168831f05624e72756c2090dfa2f144fa89f1166203d43da88a38942350427e87af09e61c442c6857e8dff0824051811d0dfe3ab45f7932717ce1ed40518be117b22ecc24784b110d21f342d088a29d5b082437f87b504121bf417380a322061d949d09361295607f40fd80d101aa0574756848f29ae0dfc4f789f30eb63e5c47888f7109a212c3e583ed07de0eb43c7806320a60212756d23f177a407c5f9426da206129c13646ff8412028c08e86ff17662f845f7848b264e12c45f388690b421f343da88a3a04e1c54a4346ff84121ed42eac4a703e60824051910304da1134051875b1f2e23ec3e781fd03f6033c0ac85d51e2a10cc1d28c0b1d5a4cfc15a8c030dba3caa136d43f2652383a104c6fd04120d7c24d88a304da51a437e8209114609b40518b5b06be126ca6e426d9d96126c240835f014609b44e989cf16422f64a308f47261e22745f591530e5a1dac3de86ff1f6d09b6765849b09020d7c44e92f505b6028c7cb88fb0f9e07f40678c471f3a0c5c7cf847d0e1e08e4a79826d0d0d3b2e24d835f29b5228e37e820905b60d7c7f743db8902422217fc41f07dd082605182ff16b6228c5b1837f16aa0f6c57b849328261d6c21082091f2e48445b888f102b205842e28f47154e080431881770c1e31a62f1909d0bc9228e1ed82ff01462d6c7cb80a316b623ec3e791eb28562a9a1edc2ff16aa0f6c5b1848f01462d6c5b1837f0936400c0bb875b08423e5c90888f102c2213455383ef25ee1da45b843db85fe028c5ad8f6729bd0bfe37e8c6905fe0da40518ecb16422ecc5ec80f509263ee40fe80cf188e476422a88a323da0b441ed8faca3db311c0518bd909020c74380879d11e23d1c98794aea3b3028c5908bd9159605f41388d869f73028c59088031e8e3eb698793ad17d53b2e17f848106d23b2c58a8bbd0eb63e5c1bf8491084223c447b88fb10ae)) (q (ReplayFast.packedGroup 6 0x4d62a24c44d2891032609b80c8845f114c11747258d3e4b12088c11128d90b8e39282e2a89b00b46e248a1806e22828c1c28d2305235614688d4906f123c41b50d5a89a43526a3c0651a8d03fe03880fe8fcf01c43f348e5899e2392936c07924d90e4e0fa8392a9bf22ac90d50cf8d3e433a678c60329a13396672852919e145868b081fc832f059c0cb54dd8bb615faa6dc0f52425535624691ba9e8b48040fe84771e89505ea0b8a26a7bf03d49ef54d180f2143aa22c013001203aa741ce830ca50dc61088370a8371954a0cd0090965420623f90808717120c1c583cf07a6088c0b9941a8717120c08a810f043a090c84d9389288905ae006838b02d65062a66c623299920a62e48828a99b189c50d54cb811e0752a64c08b03a9531664f8df1051a374a83ec38d20f93c762988f1ca57707cc95d54b9a40222aaa59d0b5262952b60d18126a9471a7c35183ce809b013c026427f84fe182aa42c17719f151e610e821f05951bf622981710df9065e2e48196a71b08749c654678c921f44101545d847a0142797c45302e23cbaa28c623180103960728024a87f0e24a15c4a1081920a61c58828a3371aa48cd41978716065aa0bca57261e2972a0ac77122a550363b083cea0fb1d7c83e521f80e6487a65accb51b7d4f0e005800902354e8e99d84a7229a400a9cdc4df20d24afa9aac48326a94e5671b8ddb0516380a9c6c21f05894dde24593c2a43f487c35e939aa3cf120c8f3535182da014299ecd331c0204846814cf599ea4cf4684811f194d45fe062828722fd4cf6090812319114a26037804101753a0e7f6820499eb34dc67a8125191d398669893511bd933e632492890409337699587b099730ef499e4cb7871233e25c8cb91252229ba659ccb919ba32dc14382931965337665c8295051632ca65bccb7051a396265cccb919ba0a0c1478cb299bb3af41428cdc99733a0c730828919714d7e0b6816721354c563138623154901362418049009a4c02668cded26be327a663ccc71d5e3ad414a8cbc998f4c54668828b198d4c5614682891d994bce0388073024d4a5e1418dbca5170f0c2f4525f8c92081a615c48d1856081a909c493255547fe35d882aa3e3123c8ff51af8c322cba8d3c649091a4a2a817c8610ca93c4e31387929d8f191c80d453d8c4a022c2cf853c9d1318643118b6a9b6b042494b43eb89260faa6a8c0e7131716c42c14853893e459a19ac10920b1063e0c78fdf23e20cd45f7898b10a62e324c5c49b1b69214e8be8b211fbe2ecc2498b5b09961c5492f43359fbe063c24d91f11b6a063c7ef8853066a3544744818f1fbe126c265871510a60cd48f8917d1aa2262c24991a70cde519c789902f172e50c43ad82551d8d469ea33862b205f3c4c9098b969e270b4c41b942a9aa32d8c5a4931516a90cd60c78fdf23e2126c6da833491b7124c8dd4335831e3f7c26587230e4e47c48be849b0f5a1db442988db086e214c0c78fdf09961c8c39391f122fa126c3d6876d11b6354436f844b06693a269278b809aa3493c9c6498ba87e2c1a46dd02315ee262c4c48b4916aa2dc4249868705a6236c2258f1291b72bdc8179377154d214e7ef8bd3031e132c8f8917d167e124c5ba849b0f5a1d9438a8d5117fe236c20e837f23fe214c42191e9175236d624091a69aa33f7c5e9818f09961c8c39391f122fa2cfc2498b7509361eb481184371aa2112c8d784810eb62dd421b8a0b264e52b42d88db51d123fa42bf4d5198262ba40bf91bb28f235428f8c1531482297c535849b0f5a1d948f88a75083a0dfc24791ff1f4e213a8f8c15314822a2c535849b0f5a1d94811876d0dbe10dc8f8844b14d60cd63ad8334a3e3054c5208a6b086e2a1c50f8621295547a6169832e9b6b358c92a90b10b0d34e65ba843515d11d7622580c087b7089c138c2d323e1063e1ed836f031e1064060418f87b645f41b791cb1fbe063c5f78b2115962ecc249875d04e131b64028f4f03fa1e740678d3884e32b2c5908bd902fa36d463682708ebb408c3ae8beb090246ec5c691851021063e1ed917d06de472c24d87ad1fbe53543b292f3031e12049ca8bbd23d22b0a9cad4c9262a4e36a528ab4a6ef0584310817f288646ea979cb3f15d22f4c24992f317fe3fbc427880529e14bce5749023182646ec87d94f087b7132c3918fdf02a62a2c52f92f314ea29ac24d83db14a24c56169848f06fe1c2442b9257100623c43cf83ab03f54bce494892514d6126c3d6844926564bcc7b383db1466294424982d31e271d6c7c087091e2623e498a883d13c24ffa789c75b0e123c543528f12a5e7408c5438a6b09361eb43b28a1f0c42287c21c94aaa4231d6c908517d8932459a1f5cf47109a215c100832507d5456e1359238a22f50347c0506ba2ca48743d44407880e0cda817d4a316b610e45534c6198c24e32808c69d1f793dce24d94129cb7126c3d64c31805e30c271dd0110811007e7d6801f0d0d36160348d85017137666ec945098c352149ca442388462d8c5ad841b16d1236e5e988db16e9054e0a98dfa9867340464f811f1a610ffe0ed9002849f126ca684209808202da0a9c20905020474a0b945d07fe0be4183915b06be120424d82090502028c619845b0f5a0a0424d80a318c238ec62e847d0e9a0e54006824f0cd6028c3a683950eee) (q (ReplayFast.packedGroup 6 0x178280ec5a3203944e623b846d07990396062913881bf004406f80e48df3004435486f8a183003486047458e8a53e2abdc5b50ae555e62468cf8aaef127c0cd84471f8d55d643192a4aae7168ca0d55718b461952ab7c2db06c20d5a618c28f186155b625087aeaad7166c2c855699e8e559e45494eeaacb1d94aaf545b892a516aab1c443200d5586623847caabf126c3d84fb7892e0d7c7db555d9bc639341958d3eaab722aca845501a30a22aaa2dc4431f8d274e4e98dd0a683516c4555177a2ee54041419340aab3186494853e391e24f8c23e555582160d52a9ec1e503b61842670c51d0a6e3382a8bc49f2005540675782871d994b1e7c9820689af0d7c26b4f49a9aa3d2495252b18a4a338a804d009095d3e9e7d388aaa05f40bc47d529d8926540278ac75b1e29488622184c683a705840e94fed9fda54228f2c49323c9478e36b8794a25b1d8c82ec75b1bed41362d881469faf0b6c8b64fc586de44b27bbcf7725493e2623f8d689df7129c94a4e838a3232aa6c8c37f08421da49104d6f816207c26b4c38908860f42631c3890886125420649d399620a146f24971a902398a4a8c57f1253160418787128d070d7c7e246799df63b92338cee71ce20bbc69144db8902478a26cc4512101135e24b905c8273128496340238076413200cc64909223a0a008c4d909ae25c400895551f12318c626851313a500464b8851109b2135c94e8679027238447098e170a4a14846518e15004619544558f4f0f3600440f287871bf9004626b80190022136c05c40238272135c26c8e1112e24a7433c8e170a4a328c70980231252136e09e8de8804704e426b84d91c2225c433c8e170a4238542928ca3072e008c6b4816109b625440f28dfc8047008c00881e302e9136e1cb86710d06135c1d487631c3104e64b8929d0cf2144400c92b10a32145428b8e2d1c6e32aca9e8e0509b6033c09c81fd225e20144068d6f115623f432a879b075224a226dc9712562145c94e86790a2238b428a8e370a3232aca9e8e050032004468680352a2e44bc73d80b91ade36440df814b1fae22ac32a8929072e136a7ebd4a11fae5562a8bc971253a19e495885170a3232aca8b8e2caab33d3c3cd869709cd54f600c801103ca02e4a8bc13d1be14ac64b8929d0cf2144426c80190022387c71185310a5a329471092b11bfe079405c813d1bd54ac64b884d90cf2388c2968e2109ae4ac481b897109b219e4a9e8e228cf3144433c86710dd5236629888d889b719c4341876309ae136c2f3858502b21c049c1d38303f548ce1c484832465486610c821b0f8127f6249951693a727f46278f8892e325c44e99218a7770d9c7a05219a43225c49dd863b12a25294494955911f61f3c0fe80cf09ae16ec2c05559a43225c49dd863b12a2529449484d70f3a1c042dd857eaaaf0e242219200a6630dac11b831aa4334a744b893310caa18542d69218a66325c426b88ab100a3d3c0fe879d019e1c04998555589ae312c7c4529d8b364a724e9c637277524a649480a313a525c64b893bb89ae136c9dd85e3246f1d4c0ac93d492e318544b849fd8cae31747c44971a46e4a744fe897103e63e224fec6490b5e27f291bd29d1f12166c91b89fd0cae317291bc4d709b61944a8188ab0ea6201491b81faaaa720147a7955183fa1e74067954f8e02161294ec4d7253a1604aa6c7012a97033caa4cfab0f39486626b84db0bc215fc2c087530e02033c90c4efb9df617cc6d855478aca1bca8b6c3fd22d9450e0369142aa8b047c048554380aa048c29b8094aa7f015ca9f55418d1e1b92a9fc02d038e0a3c04b547583b651d2a97c6932a5d362e37186dd15f117b62f68d8b0be2389a2f6c5ef0bda3652a9ec7871c4921ce2898873227554ee2af86a1117554e6a9c8b750dba2db2a9cc6df0dc63042355c6d10d5554de0738142aa6b079405e4d2b80d634aa639c28d00b231ca88dd11b184154ce2a7813d2511169e03081210b4d54c60309158aa5f00d4271552d80b600ac0e58096aa5704f405f409b8512026aa94c6c30ddd1c3637b872f0e194a9e89492a71f29549e02b81c721e554963eb90f59faa1a3429890f4aa473a948ab40fd80b2047c07e5055a0aa2b442138ad6aa4300a40928094a1e714c487942a180da010415080baaa3f1a8c15a83090495547639886f705de1c32a8dc4c106e531ce35b8c72aa33326c149828d1b75545e2d180f520cd545624686492039544e3848c28a0cf192483355118c9230a266ec49d19b9543e2139498a09b1a6c826512780d600fc893550d80d202e244cc2b511314b5601692d491330c1c9b945fb913217ea993c5eb20e9452e2b2914aa0eb1b0483a4ebf8d7222da742d03f0a0135fe1d58d7e9cc736fc6ea8285194134e601d823499bf4c9c5f74cc59a722fba65dce631976337c1418cc49cc73a1414782891cc53a1674282851d7d413682684e6aa172dbc554808b148554263138654a74f12649d3550782fa124467c4f578c5a3d5aa82c483046e4c0299bc48308ee4cdaa81c64f1f9a1e6a87dc1fb21f60812a80d1eb21f646ea8fdc389088e47eaa7fc36909021b9a089c4a320b2400c0c98112a9f71c24914d229096153d60f98ffea9e71c9c2c854f18dbe3812a77c6470c321942a36c07325510fce02d83f2a57b00b495e53598922) (ReplayFast.packedGroup 6 0x884111887306e2309c6478983092a11f423f845e991f00041b8811d09520dec680487390e6000408e800f003a03ac6474d09a52e379a647c21f043a33f467f82831a0521ce000811d0cf619cc10f800f002e08741ec837119fa33fc6478de9050e0a146868c891a2e251c8a58d071a0a21cc6844c8f8002106464784432bc2260a647c00106e2117e4bf86730d0a1d8c3ad8d1086e30474007801d01d50cc63ad897e8003035c000837112f6117c2268449126a2664198821112b255d47a394d5293a2672198c00106e225ec22f844913321284226893507b2264424584ab10c6219c41f8801191e4a6c4ce862120b2400c0768177080a53240ea87b1024a1c547f290e90661323e4c8811d12b23eb407a8d3088bf000408e845f1322323c24f89591f5a03d46994c8f88be0004624811d1f3e379c1bb84bf1c1d117e10e80011b7e087c6ea837112f61a04339822307b20c8c24e92ed081e323c4138ffd0462117a647d0ef04c609846ff86b70106453470285551941000634086730e26035c20c821f04464cf487e8959037e0dc44bd821d2b6626743258d350a2202d416284a1081a05dc00083632bc62662000c959023a08744c88fad01ea34f46968001191d34d606b8419043e088c99e90fd12b256cc4ce864b06e2047469a92b313223eb47fa52b3843e106411190fd12b225ec24e92ed256605dcaf1c48d2bbf4ed41024d35802e19ec20c80d7267a56cc287821f044643f41b8822107b234d424e95df01da410aaefc41904460dc406b897b07b2087c99e90fd002e19ecad9850f1a6a4bb40bb8959133a192c1018f4710c61274a6192b392f61064339821f044226641b194e5236a0d4a69ac959023a08744c88fad01ea34f469a8d2d256643baad9c22324d14cf606b89350832088c10e933d0872264c23f9481879a48dc1e7533d926a10fc4cc52d98e12254a85ecdf31cc70bbc6de4e0798860bbc62a4deb988e3e7a698c3771a6136ee10f822328550dc66dd80d706e1117e3898e0686e30a0408e800f002e37ac1b892d91cc602dc49a8089183242f44cc95df08bd42f624a84bb1f3d117e140845e9cc70474225837a86e30a0408e821f001e005c111821d06e2398c87e80b686e3127c0f98281023a3e7c25d83709bd704741ec8de71bd3087c6e9821d1b7a087c81e8281001e005c1428c9f1a9642f405d80b71a2e251c6c38def0a2207846f58de900c617bc6b2869b11c936ee94b8281023a003c00b821d043e520405d80cf1b760a0408e800f002e087410f94810176033c1418291267a377294bc21f043a4a5c6e94dbb9b760a2c6e4933d9a2e251c2b285872b66164296cc281019e047410f800f002e087400e8cb51cc6345c05d8de70aca4b6499e55df8952577c140811d001e005c05b95e2abbf087c10e807f0112520473184472bbd578e1bd8c9eabc3007400b800f023a03ac10f821d1a0633f467f8445088e02dc644828526da25eaaefc0d712690bfe1bf82fe8fdb04ac3f68652abbb028c54155db81462902163c2c722ee25eaaecd42503f53dae0c584210ed212447b555d782e23d5aaeac389088e0f42ae9c48d276a4f7aae8c70113150d5e3968356ab9f1c042c155cd82fe186c67c55cb82120832ae4c4a3020e082aae3c4a720b23e2c84d55c58b3e54223dec72d0f79570e24b83631e8557063f6812aab7f16bc32f55bd8ee21dac343556f8c36486a7cec64927bd1be616d956f06c20d447ce86f9062d56ee82c858d204d396e3d98e5a9a9f05646a75443891a510c1024f87900a3d3c0fd8f870f3556e605781f0ab6f1c9c3918686a5c714acac34eb788024d32188c02d050a0164971826686030c04188847c87c70f8c1ef8eb69b5b36cc1f08dacab6b0b04339905aab670b040524011818e011400855b19ac6466c2c355af81be52eaad6c3d32b1f358c2c250698d86465a46ec69b2b1e41a446e402980aa00a4aa255ab9c6634fc0918caeab53161c8518dc4ab4f23c447d8f470f9e522c10355a5900623c4acf55a3a2c2567491555a1894e3e2aacfc1fd0f3a567606787012199566e076871525b5067e0ca819f01bd5666367834122da09e27adccb70eed00460088f5a99bb004466e41138022044a9d3c011274d4d560089354a71300449c4438b80220e2a9afc01126bd06ae00881aaa31300448c4502d802240b2795c0111e554ce6008933899e7004467953db80224f6a27ec01109f945560089154a137004484d4099802202629cbc011272d4cae008932aa1ab004486a4feb80223faa071c01101c503fe00880fe8fcf00443f350878022421a343c0110d0d00960088024ab2f14ac89d4ebf89a23afa68dc6b700b20a3c016959704ce346c21680969a371a3c68d87d6ab2f0164347828f005a209c4168ffd0fb208cc21c809691ab016446a92d4ab2b01bc2a48fff0a1d550609190608547012c1515533856654ca974d2e90ccd42463608067228e4244aa04cc399862e22ac9c06d054e4512ac8c6bd082209daac7c02d00ae025aac6c69d0e25562e03682af2289562636482af28c5561e83190692a413a061538e80a5ab016496a5585826e438aac1d08910c954d6155953482f305e43724c75a34231d44614e859d0a2062ac0c2bd2a5555fe36a8cf0822f045c2874f91891a3e440fe557d88623d22a7cc5c50c5a)))) (q (q (ReplayFast.packedGroup 6 0x192c9f3922d245605dc0c58d0d1f5639e24a9c9032b46240c24689531bd612cc4328f4f21661e6a4a9c48b0912121c33d86730d0a088c0f98f6720b24d543bb89af0ec6317c99d83471bed240e20c8427087a10cc481895305ce32744bf89d7133a26b264ec97d131a267624594fa92ff12a433d8673043e0874a4f8377015e51e4375863d1e5d254e481867b0ce6087c10e8953293e25fc4c8899d13262654245901f287e3d9c431817712b23d1c986497f86d64a5c4e589c512223d9c696942d12bd254e4bf929712f5240e4818953193a25fc94bc4832209327633d8673043e08741ae949e92a7087c4ce8993132a25eca1f8c9d02ee2564246893d8c96577a481c903127a254c4eb89e3125a3274405848d12ed254ea7d9309091a24147b38912927b263498489089207475c4818955131a24d624694fa920719ec339821f043a0d94a4f4087810e360489e92ed086624f4241893512a64a5c984848b1206475c49c52eda27a021c6c092b3191e120c49a833526da240a959d3630f3544f621f84b31a671a6443240878042005c0da84a91a6644f420c8dbb010d44f689e88fd0f3616fc647848d1e9253a44e5513d90da203495281fb126205844af4d339a6607ec0ac913d0ea61e6c47e886d0966008400b81b5043e1064a1f91051bd6120c21f92969a67008400b81b50952087c40688fd0f3a4dac20c943f220a120c699513d843a0f4c89e8419256612344bb895925b34d8c7c052b3a52e12bc4328f4f25663d244bb94fb12b14ace4ce8f81140944f6111821d22794a5e49a94fb12a5452e31c92749a9f1d4c4328d4f07a54416111821d290143a6111821d278942ce3a9821d1ece16fc0b8844707a542163169274a05340a472a504f88de3ffa7f2c64927cd3f36a7c845f23f93eae10f8223043a111c093846927893dde7bb8f969dab3f34a774e799cf226522efd38d0166177ca724eaf801e0074075891328522652699cd331cf2109496c4e77a17a343c6ffce631a01128e244848b1bd6128c4d74d8183e6360262cc49f043e088c0d78c589bd7123424489629b67192431386509b5f3e5c4e54dad82b23d5a251c21f0442128c73b4d81894e3e7a69ec2e910ad349e302863e810f021c6934d33933224d421289949a4f27144ec8431127d0f8e69383e31b5a36ba1f1c3e907c63aba693ced507c636ca684c2d3209d0b1e24d82c698bf1d6c4e245bf8eb6257a04dc63701350cc62df90aa858f19cc3428d3d1f560b1c62f8deb08fe12f419887631a12349c96c8d8102c234ca693c7091a190cc67d582c71bd611fc6848c5f1a7a19ec339821f0d0a08740f284550ec6349c19885e9220a40f2693c6730d0a1d8c384898d13ae089c6ff46798bda19e262fc2c70442005c01082231a4e11447a0847f126a265423e81f312b206cc62f4d27858e088411195610ce61a1425e876310e63c1a684c00f004207840ba42c79f5634f4380867b0ce6003c00e8d09058e1bac7f286ec858f087c10e82c69a13130c6848d269feb0a047b1c67b0ce61bb2693cfab1a7a19cc342821d08fe3fd44bf876306623e5c7b18d269feb1c2434294e5286219ec339800f043a007468686eb1a4e02cc0754fe58166157c2b280eb0b0d39e638489e29a4f349c1778e789f5737ec69e82210446558425e8fab043a087c4b84fab897a4e344bd870913193d8e0678faa9cef041c1a84d3d988e34f47cf4dff843a39e26f4c5291ced34f669e821d043e40f43408de89a7b11fc33986851a7a44b44bf4d3d9a7a1a04a728de9ab1a37ca69ec47f001e008425e90851bd234f44c94de98ce61a143b1821d216534f6aa486810ce6087438990bc9a6b1c244d14d318442088c24095609a1b1d6c4eb4d0b8eb62442683c21f002e008411181b5271606e2682c67b0ce6087c0078017043a02ec3778c9baa32326c6ee82851b9133ee33d8673043e08746e88de5050e0a147238dfb229632c21e4cdd11c1e0e941e44cf7900a3d3ca5085d51b7d3226057938c8d3320147a7959e8cb324b407a89c28b67122424589ae88bf15dc2bc90cc87930e9c9ea409b8b661962043c087083e106c4a14087927a10944e34001823a003c00e800108be021c1e4809b01d6340c68082c10f0e34321b8c49f1f3d026e043821f044650ac10e845f043e021c16583c90502000400b83d906e233f467f8d0319121a641d3802d046620644108f610fb243bc04d8d071a26405c8a68d0b0a224afa2efc67b0ce61baa1e4c4a11a62021c22f82810002047410f800f0446087400e83d9081e10340758cfd19fe340c1e485dd0bb233dc6828cfb0d3630b440c88211ec221e487784e31a0e14448a643c980020474007801d1a6203ac613822108be021c111821f081a11f46818cff043a33f468583c919ee073c2ef81f10f1634341608d008bbf4da449a43c98792177c8568d0503ae00ec34d8c890a5e4e6a699c70913ad34c600e800f023a00040758d109a5b257c07a89ac810f117c222844d023a003c00e83d9000203ac04348738eb6264a043c6730d0a1d8c6888c8f1a5a21cc0438d01057a3222696c21f19fe087467e8281075633dc68082bf057a343464486b70f0a016404582671a16209c2ed8da71a09323e3ad893c90e7087c67f821d19fa0a0468082bf057a3434644868f0d6e01647b1445f8002) (q (ReplayFast.packedGroup 6 0x11ae1b5922687231274235838f0722038c37c4f938072139a7abc2952a4d1c36345870c91b314a446c4d31893a34c2695c03f1a553d2e24a95629e5f159cac542ab8556450a729c2c12a8d393e28e95309a731a6c69c4e0988e64e5a6f5c70f2665278617789e084bb085c12e4ddf891e4e1a6e5c1a7271d36ee247934a9b5b1184a674d9383e64ff21fac48f07e9353e01c91aa835b106c0d64ce9894a33a2698c36522b5319619f944a9857128481649b5891e4f824d7c69d219d26b62488fee9303114c81944fd894213f24b6c4e9016218ecabd49638b623ffc2c981f703ea142c06f802512b713d42c049518b621652481d5bd0f591d461c887509203167c2d18b6e90e7402432847a7871e065484b47a3884248f21f5c2210446126c23e43e5a94a271a1d0c21f1bca08746e883a103660cac6fd8d41026604c409a8cb11a2a38d41428059182e4b8c8068e471c3a43fc71443a1a2ce084c4bb87af18ba088c10f8de5043a374424584a9064619ec33986851bf6407c43188651e8e3d3c3d38d41064a215c8fa879b14160e8479889d707ca4d5448189e3088a0dca109d01f10ca3d3c6fd821d1ba2317424584a9064619ec339868504460fac3d181b310e60ddc9aa8995042521ce43985b11c6921ce6fd867b0ce653ec3cd879d0e6a391c37682bf06d6240c43947a783fe087c6f28017003a03b42c6858f0236081c71a8e29023a04cc32485a50a3e32c23d1c1ff203e21947a78dfb043e37941918017003a0cac6a0811b026a1e743988e3487d737ec24586730d0a0d141f587a3080a383c48187631ca624042df47a3868a128434086731b76400c6328e4712da13a42d68950868b1eb41a287a887d7317433d868522290f9e1108c5d044611f410e847f191e26b425d83c887c311d425284a709423ffc4d7895b002e00840de89b50316365a0d9c3451c9e0d140d984b91be906ce1a284690f46393425084a7094a08746e5821f1bbe121c0d98e0907c22764882899512fd06ce3da8419043e377c00b8021010e26c44b389d904aa0f9c1f489831b260fac0d988f108a61dfe7cb897e868b1e941a246ef844208740738316868b1a04339821f0efe391c6fd8345093612843d386ef0e260dcc72582bf205239e2377c21f1bca0d143d38e550d7e1284253849b0efe391c10e8dd1090e11a411082e70dde392c18f869512c60de4ada82bf196240a41884963843a374410f8de5026e0dac0988cb11a820a146a746ef843a374410f8de50cf619cc4b1828119f60a141bc86ef19621554099859292c70c3c68a8e55043e37944b18cb11a620dac8fa8983130225546a783e1185534c610f83791f5a0afc6a09029023e244a3bfcdfb043a374410f8de5050e121c1a2849b094e12843d38e5512c632c40168d310efe04741bb8fad05ce35040428123103238d46ce85891c51258e10f8dad06f23eb415e8d412052244c4d780f512c536b672a821f1bca1a0433981331a82353c1b582bd0e2640a473c8e4a9a9f260c4be8981064a0f9c828901e8eff08746e886bf002e008402c802d1a62025483087d51c523d84869877f1b2e390430181bc9a63149429b8e290b1238d24b6c9770dba25b2696c9c7001e00847dc8942985712cc4318f471856080432483e913b9323e69882c698bf31747cf4c599f32378a4ffc48d0c92545425881211e95273e252847c93974a1c4d446598cb225da4e2c9d9091e26c24c4cf9d01ea3e4a494c4690442087449480e7063d24a6253836b097224a42cd85b7027a272c4c189552a2a2622494c30f138a1a0433d87a508ea19cc2cb81412b2a24a24e2c36b0972121c23481330262088410e831f01da04244e249cb8cf6087c10e8d9919352716380879d11e23d1c4e2867b043e087491489f11306205c93a86f119352716914925f12cd26569fc83ab242d25fe10989c692a713046f2491b8962219440281fd019e21ac43092170ea648a438093f902b2191c90d86330c2a17a448d84e913fd246e80e931f123524fe94b910508fe26623a3c45121d118ce30b921a8427021c4e7863312fe2714109950f03e621944358f4f10c253bc7ff8dae8c67021c4e786330e8e240462c89cb0c32506490d4901843e088c20c843f21fa323a3a3c087139e18cc2df848d042610643c494851b75084e04389cf0c6616fc324848d1202084c7f2916127f242bc615814b0c4e01748e446339202084c9ea879b11e223ec47e8f4710c221b4a77950f1396271462c895f091a19246d982071e6201740a595a688bf33dc4324087810e18b4319808708be1d1c62f821f044624fc8828953043a34b44ca92d913c534b624494991a9e48b249fcd2d087e109c49f4d2d843e088c882895388d21dd420747478c66021c339800f00421a144a9929708bf18cc0438673001e00843428953010e171432d845f0e8e53e264ec7531b59317e31980870ce6003c010868512a71d8c0ba8f568c67021c319841912a6111c62f95d70ea648b262fc487252a37aa4a9c6730d0a1d8c7e6463392a6021c33986850ec619ec31986eb29f242dc85546338c6619cc34287630de925fe21984271389254e10f808721d211a4a5692951bd6240e10e84b11a9e485a043c0871206254c4bf95a3091a122499687091cf23d9c4ac497f92a6240c50289a926da24b419a8977091a) (ReplayFast.packedGroup 6 0x1bc207ec6a11d310246091802b00aa0a0415f82b5055238346e78de306e20e9404887d7031a3ff46ca8233218a1984713851f2a8101f62ad8d3f0af24b7c6898e0d0062394c657837100fa0a0415a85571b9d01f62bc8d130d4240e4a9491090d9239347138de3051203f2014c1b91a7e1a846b88c5b1c7e00a46578fc10086157c16088bb1c4e393426880610d7201f42bc8d7b027a344c6f180bb0062031410b806b1b2a17b40a58d1c80fb316c7e086a10abe46ca014ce3f037234fc6b8807f00aa00ac0e68029041e0a0415f82b51c1a07c46e783a50aae38ccad58535012601f43eb8e271ffa151c1198a1b0d2a39a40a045579a7e01542bc8d132a8a1f5c7fe82310aee3922107cd3f0d42083c2bc85572a5244246898e4d1c4e148c745420f9a7e01fc71995ab0a6a01f48848e2680fb015404987d5207e41e47438de321ca3932014cd711c7e073401581b91a7e015403f80291b2a01e403b8e271bc6148c360807d041e56ac841420f8d4215e42ab95291a263a2c726407d8a4600ac02a8281057e0ad48ab95411c1a373c3eb8e331ffa15e42bb91491a260bbc72440299ae238fc0e6802b037234fc02a807f02ee07a403e8281057e0aa47068de3031a00a40488d130af256aa03ec07f1c7e083c6e786f91bc601f414286c70a8e2a9481c85351c651be669f805500fe1b2403d90391c4e17b4ad58523226d083e004807f1c7e34fc44c8d13023e083c03e86110bda1b2450e90390281083e44c92eb0d8e40e42c141b99ae206e4004807100d201d40398d95195e389c6f181c10056083c6e78df9056a36aca5e86f91c7e4034291871b20be41d237cc2b50ab61bca0dcc1b91c7e119e2e78c5b0c8906e662d81b91b9e1be47138d771bc6013c6b88467195e00ac0e685231bf20ad46d594bd1d4a1c6e02c8c5b257e024c706811d1d1a3a3a37cc5471ce5119e2338df8837335c40dc8de30bfb44446fc41b99bf2119c65782850bfa389c2a388ff0b1e162c2f58e4d1c661aec0dc81311a261be47248825057e3834458882b0a6a1c6c6ca45fd9bf2119c657803718b617f471988c511aa148c8328e3e91ab0a1487548c58396073470692df1c7d17f63608df908ce32bc14281b90a3e45a2107cdf908ce32bc142802d00e201d46ca8e27259e38fc2ed85d91ae239440e0814b1b0506e66fc820f1c8a119c657828503720afc70685fd0a22147c29a8e271c7e23fc2c785db0c0617ac7268d7123fe36522fec20f1c8a37e40dc82bf0bfa3832460cd9d1c4d22c66fc85fd88ce32bc016828500b20dc404b87d71ffa41bc7288c5b20290dc60e881cb1c7e176c6b841b9841e391446085470ab6462c6fc820f1c8a119c6578285005a23042a38e270ab638fc9678d950bfa23146b8814f00b2316c46a87d52a42025c68981bf201222c484a8371037123566fc820f1c8a119c65788c10a8e389c2fe8d9c918b37e41078e4508ce32bc1428e3f00b2548a460c20f1c8a37e42338caf050a17f462d8a3d130a04946898049018e41b401245fd8d42147c29a8e271d3238fa233c06902660b044a3420f9bf223546898049026215f47248735041e32bc03484670a2214cc05d8e3f057a17648598e0c88cf01a46fc813100920a1c35b868f0dca230c4608ffd1ec236747138549017602e415e8e0d205639ac83b420f91aa344c6fc81310afa392439a82870d6e1a3c0768c5b00b200b429b8d1b21da31cc70688c3118223141918ffd1ec21f64042823304ce025c175837f091e119c3e0918310a2219463e82ff0956389c0bb81c9030201d41078e3f096a15142fe8c0091ab03b44b58caf00b214dc0928c1711a925ae143868f1bf201a409980432156389c033896b1c9a0d1c863855d1c7e433c45e902ca19f38fc6fc80b50f1638346bc8e54a18f010c6fc80bb057a38343c58e3f0bb242ce3c38e50a157010c6fc813300d2316c2a480bb057a383483285aaa0ef35c40eb8d94a06337a47264fd18b1e34fa734c57d1c9137a62c48e329a7316247264895a276386a3fcc82110f244ea38dc6031c7d1c363598733050214a48d088c31faa1a346f4913b005e373c65783c7856637e21dcc2810e1a1c6c72892a3237e0f1c1dc8e0d197e1f1614a8cae8e371acc34684cf0eaa223c10b911b1bc51c3689591bd1ca20f043c38e0c89bf1ccc35985290d1a137c37b871b10e1198e8e38e4d1c1a0a9c1488dcf00823a7472485ab0aba158c70d8e330f0e39448958e69078e0ee46b88cbf00720b9c8188fd10e1916ae3c58e3e8ad301b40208e94877f386c34684cf1c7e0a042888c5b0dbe1e2c3c28e551c1a394426082b71b9e085401d82871bc642ac69f85690a9e46048948ea31c6636541ec83bf00ba06fc0f08d71227623940a5887110ea21ec30c87c50ff2225433185aa8ad31b5c26090ab1a7e471c7268e1b1c7e14447138569221e04f443f90db1faa3ff4173886f1a7235c41cb9076a15704cc19f8378a12f04cc830d0330f161e1472a8e0d1ca2130415b837b1b9e41461738c3ea0670af4816c78b1c1940a6ac38c311a2640760088d70a01b01c403a85eca01307340e48d71002236527f7c5c70c893f962bf84f51b253f36017852f22a13eb629791749f57003400481b89f33195c2b0863e903b1b0c97246f98d2a08c440e951c81fb0cac07e90c7230d))) (q (ReplayFast.packedGroup 6 0xa470d80611ae200e43648df9222234fc02a81d70fae3f547fe83911c1a07a48b88dce83d30a3c61641d79f62024a090cdf900c235c40148e1b01ca32bc719852b024203fc01c91111a7e01540498d4f0fad04862fe95aa81ff039465780611ae2072c0e08e0d10463652072c0291c3601846b8803918b637040368dcf25520c8c07f8d130bfa34fc06281d71c6604846fc91c71c9a07a406d82ef1c924abc288855501ca389a0f4c69b0fc21f7c46588752a3a418c7248511255d075e7298df881ff00a470d8c5b1b82373c34d806d25521b24a31849d07b201846b8803d03ae03fc8888881069204bc86a8d17239e02dc71385110ace065471f8d9500ca07a20ebc56525b903fe69f803d1c6603fc0eb8e270aaa1bca0ebcd9500ba00a470d8c5b1b82373c34d86c928c60f6403680611ae213dc28981e91c7e159ca9a81d7017907a62f688e483af01846b886c903d6075c2b390cb1ca103fe01e80291c36316c6e08dcf0d361b24a31806d00c235c48cc8e270a2603fc86b41d78052386c28991d301ff21c481f8df9221e03ee8e38e4c80c31b2410f80610bd603ec6578f2f00da518c01f91931c7e4aa424e85ed03ae34ac8d280ff1eb103ee0f48e330052386c62d807f005e14ac1528d9500ae03ec6e790d9054644ac70680731ca2071cad586971d2e024a07dc2a51b2a07a4719807f0d92316c1558e0d1bf2444469f80fb04f20ff41fb8e552a3644fc6bc42ab8052386c29581c7051e2372152c1e91c661b2410f8c5b029e208c03b93bf1c1a0a8c19182a51b9e0aac71390c51c7e07441b880291c3614ac017805502464b8c04b8d130faa01143f1914100490aae62d80770546373c4118e0d0d924efc15280291c3607a4719852b005e01fc10f805b205256ac04a8da70fad07a603086c90052386c0f48caf0de615842a68e3f1c4e17b402d8823277e38341528fad201e39420f4c0610bd63cbc2b291931c7e449c2f6406180c243646e781e9076a32bc2b282aa876b00a470d803b1046365402b839110f61f6c74d8e3f0a5e0724049811d1bf2395426091531ec90e460148e1b1d361c9471f90f71ca107a60148e1b00c243646e78e3303d24aa4610805300da389c657851909f621fc7ea959683d300a470d806121b2373c34d803b104636540f48caf055614442aa8e2700ca350c27d41e980c243646e783711c6637e407dc1230052386c29583411c9a03ec1da8e4881f744ec39880fa80c3018437940c3a5ca37e2030c061195e383462d85110186389c2a8807b184238fc15182a51b9e17f40148e1b0d3632bc0e88d3f00aa44d2061c5110052386c0308caf005e383436484f700b6030ca3692a9277e09e469f8d952526071c0f495ab226d07a62b081ef0c222b0454d80f50b6a2872061c5fd1c1a018465782a50a2207a406142a598b60a3c6e78df9009636aca5e833d076e3df20f4c061195e016c2888e0d0052386c2b08e3f09f621fc4438fd50fb643dc95e8e512256373a061ccaf00b600a470d802f2b5644cc04a4061843e01b401f92a9064607a4893814f1a5614442aa8025023a040471380c31a7e018489084fa83d301b495486c928c6127462d8dc11b9e3654733841103d214442aa8e2700ca0a921b8c5fd1a7d0a960148e1b09f608d66d3887e83d300fc10f806d0d92518c1c780252552316c6e08dcf1e5e38fc0148e1b239e02f4080839103d2389ca53919283d313dc28a861116d62f941138ba0837332bc1608df881231e24728407d9ffe5342014c02918b6175a027c7851c7d00de73d8cf1027a1b3471987331c9900ae35a818d1c4d00a62338df90052391471f80911c1a013c0148e451bf201f471380911c1a063471f8037195e35c4015868f052606e46f18059112222843eb87d502ee3ff47b081e90466099c1cb83d908b2130472a41b98052391401b8caf05261a3c6fc807d1c4e0244706818d1ae238fc0e685390056458c03d82a51b2a07a488f8aa51842015c7268543067e38ccad588c6831b1adc3598de31c9a01ec152911e812300a42d58e4480fb35c471f8037195e00a4722853900b601f4706829510fa54b203ec0291c8a35c471f8037195e37e403e804f9b9e013c878809080fb106402d86b509ee073429c802b0d1e0a4c04b87d70faa39547fe903f098208cc27f86fb072e17b44508de3054a100422b40379c7e37e40148e451ae2010c0c68dcf0d1e06e403e8e270d6a1e2c7068e55057a0dc4260887f1106221c7fe87fd105e151c01b8d9503b6457422e8de307b20a1c8774037806e08540a580650bde453c6a383d90186117422b80b1072e08d417380d301d6344a2a3ce3f031a373c0dc807d1c4e37e40148e450f16383415e837111061ff443f87f11caa13046b880370086370c6ca85ed0c22052c03281c5229e30045b58165050e06b21b8c0291c8a1ad40218df90df636546e18d4b0ab204cc107ce331c9e34fa03ece3f031a373c0148e451bf2010c2a4806f18b61e2c70682bd0176565408e8133026e01f43668d3f1a26378c8bf8e4c8373010c6fc80291c8a144429085331c4e38cc037813d206602ea0c6c0291c8a38fc81682b7012103f683c8de281231e14728407d9ffe3e52014cdf903721a846b88c5b0052156c03e8091195e3f048d940919ae206e4014807d1c6634fc04880fd2372) (q (ReplayFast.packedGroup 6 0xa470d80611c8a1a3415380c9064244a46108d3f07b2044401a8e3f009e35c4437887b0f8e02140208dcf205638348c08d9500ba2392042c06d043e3a0401281a3071e055a027c03f224e00940a8860e806b03241538c2102220cf4191912907b21b541908d3f1f2a17ac036821f00c23914ac986031ae236540a5805d006a383495381c3071e064401287fb00823ff48158dce806b032468980c50052386c01a84cf18b615a48718dcf023a08548ca403780c2391401b8dcf00820214140828b1c1a0adc72880ff1c4e01bc05e81e5009d03fe0148e1b006e373c0308e45010a37e474e8e4901fe344ca978871207e0a04020828b1c1a370c6ca86b70df638fc8719179027a083a07fc0371b9e018472280850516383415b8e511bf256140274085806e373c04280e59c92024e74e8df8810b00dc6e780611c8a1adc0148e1b0d1a021437288c31faa54bc68980931c4e0f1c94481371bf1024e0148e1b00c2391435b868d1b42021601b8dcf0082018472280291c361cd46fc8e33056654cc09e8e27017602147ea952f1a260c1ca22408580ce21fc8ac403780c2391435b80291c360a1c0428e27054a230c8d080371c921cd43979030806f018472282871bf20214713806f01261c0401b80e51c7e1e2c7068e5509822d9c7bc84b281cb00dc0308e45050e37e40428e2700de0a940498e51104e094c8a28d71018638340f291792a5634fc02f81e9062a3952061c0611c8a00a470d87f9205500de0308e450d6e0a1c6fc80851c4e0a9446180291c36468441382bd2066383471f8d491b2a180c0ee80370c7e00f440b40938052386c0308e450f0a30ec3c38e3f1ae2383415e9144812300a411a8e1a810b37e40148e1b0076018472282870d1a021415e8e0d012221fc4438ffd105e08cc21090ee81230184722806722b102160338df90052386c0308e45012238cc09e915900760a1c43f88871ffa20bc042918705ce367a048cdf90052386c01d80611c8a0a1c3469091147a04dc0998d131a7e1f9486e8e4e80c301846f180911b9e03940498caf0052386c89d8871207e030c2aa826081fb226c7264091812632bc0488e3f0ace030e06186f2812303f46b890d9012103f60498caf0186397c71380e500c2378c0148e1b20f2353c43f40919c1a030c895809081cb3ec4061c1b9012700a470d80c31c1a024c297852b1c7e38cc96f8df88127030c70680611bc600a470d80e5012603f46b880ff1b9e1a8c15c905a81ff016434d828525d103f604980e5018638340308de321b2373c6fc82bf01fe03f40528e4881ff0afc89140fd850a00a470d869b00b200bc72890f71f9a30fc43d81bf03920bbc3e38d951a2608cc0a78045072e05d2049c0e5018638340308de300b200a470d80fd1c9237e404980ff21b219cc34f8dcf1ca20a1487b8fcd187e21c40e482ef1ec23654689801103d103fe72680fd1c921bdc0148e1b0d2601846f186bb01ca030c7068059005e085c267809321b2373c14280ff1ca243dc7e68c3f10e221ec0e48f61116e1f1c13282670e8208cc1949089109e0bfa07fc0c31c1a024c15f80ff0cee1bb207fc3c52861024e0308de301ca00a470d80fd1c921a4c6b8866710e240fc02c92e9050a373c44c8d13005e073443d87db0126047c69f8125054638ca07ec0e50c2a030c70680611bc600a407e82851b9e37e486c928b2a3d03f607280c31c1a01846f180590052386c07e8dcf21b235c497486971ca20f0ca8f8df881fb01846f18e4d0d7603940618e0d00b200a470d802f18b61a6c6fc92e9057e35c407e8e330af6344c74f8d3f0b16443409a8e27259e36540ec80ff05ce369481d40ff80e20dd41bd8323068612ec132847d105a0fe4442932681fb01846f180590052386c6fc80c31c1a0afc35d802f2b0e3a846898d3f061e04c40eb92e706e9039671f80c31c1a01846f180e51b9e37e496f8e33057e00a470d86f32b2e1544460887081cb38fc6fc80c31c1a0ae43798e550982412a061c0611bc601640148e1b005e0a2406180e5105a1f6444292bf012e38fc0e38d95218a0982061c0ff1b9e00a470d85110a32389c36380c281cb01846f1828900b200a470d802f01ca21c443d87db257e025c71f81c71b2a431446040e580c2378c14480291c3600bc0728d950cca138a072c0291c36039471380ff1b9e431471f90f71ca203f42708d7081fb44ac15a8df881cb03fc6e7821d00c2378c14480590052386c01788a5230e43bc6ca832307b203f444387db257e039404b80951c7e35c40df811d0096053c090909b1bb1048607f8dcf00c2378c144805900fe56ac0f48561103a37e207ec06101f903fe07f81210fae0a967ea81d68547162c130d0791c4d07a66f18e4d2aba3a9a0ebc029112904860308de300b200a470d80ff186235c4144802f257e54fc71f8d95218a389c0308de31b4a41bc2ee8e5081ff01846f1828900b200a470d802f0a221464297852b1c4e38fc71986c7218a162c6ca90bf07be394483788191ec209842c4955c80c301841548df881cb1464a9640618052386c0308d7101ca32bc0eb8dcf1bf2444469f805501fe38347d88c3081ff04840eb8dcf01fe039465780611ae2208c1c887251b2a21dc728814b0fea3f8a0ebcdf903ae03946579111113234fc08f8d1283af048407f80e5195e) (ReplayFast.packedGroup 6 0x1cc492846f1ffe246c48f4073895a21949158805044208743808709121a0c7c06781fc80b7087402d891700e64414488807b08be12c203dc48d1b022412039c05b00e624b448687090ce61a043898917010e1ed4725407380e6242402d8917043a0d74241890f1222117c80f407380b6245c10e828106f601cc2418911085e33dc9d8407380b60a041bc80730cf619cc3428223094a0262039c21f043a310c62282831891016e33d8673043e1a1410e805b097e01cc03d890907d61bb43b18d0b1cba321203dc92d0d0219cc1b4807a80e712fc49686810ce601cc03dc713121a1c2462a83ea80e712fc1b4890900cb087c0078017043a0fac3a380b71835016e02d806188fe51aa02dc92d0d0219cc02d890906d21c4c48687090ce61a143b18d0b1e59016e488892d0cf619cc14086ed0dbe10dc78740578b36013e06795ce806f189c85740359ac6308a015c6e1011a1502014c05d018a4652009c0291c36018472280130a22145c29485310a5a389c7198caf1c7e00ac6fc80352a663162015c0611c8a00a470d80130a6232bc2948e330a2e389c0158dcf2a6637e2015c02b1c1a004c28880291c36018472285291c66145c71380c30a5a38fc2988caf006e07740f18d951ae240ac40c8f611cd6378c01a8df8806f00ac70680130a2200a470d80611c8a14a471985171c4e030c2988caf00de14b471f8df9006a04f46f1912f017235c4006902b10323d847358d950c06162c7fd402b80c239140148e1b002614c465785291c6614b471f851103ca56046fc40138052386c0308e45009e32bc017801300ae1f5a009c02b1c1a0184014804f006e016c2b68e331bf2386c657802f00263914aa18f571a7e365403980591bc61b5419f93bf00ca1c34726407380c200dc014804f00b615b42b98caf0056383470d8e451eae3654301802f002638ccaa18d3f012e54840df81cb1a26341c80e402b80c200a40278e1b195e00bc722802b1186015e7ea84e48057013c6578061006e00a402d856d1bf2015c0158e331c36004c72291a10e663934a928061006e00a4027805b0ada386c657802f002602542c795aa80b7013c65780291c3601847229525009e32bc009803700c239140148e1b00b6152c2c585030a0e38fc69f805522de43cc6b881bf039243446ca405b8052386c0278caf00c23914713805b22b243d443f406d819e04fa032c0551fa1013e6fc80130052386c0308e450d1a013c72480651c661cd40bc80611c8a1adc35980fb1bc50196009803700c239140148e1b0ac604f48308e3e809f3a746e7804f1c9a471c6f1809100c2391401b80651ca21e1471f855304c101960148e1b00261a948288fbc809f00a470d8e9d1b9e004c0308e450d1a1acc63a80611c8a00a470d8e9d1b9e004c01b87331c66158c2a78e3f1c4e425c69f8235221d004e01b80611c8a00a40098e4900e639340278caf00ca1ccc6fc8e330ac60efa027c07b1bc60a040308e4518b60a541498df91c1a013c6e740658026392403d8de3006e0a040308e450052386c03680851b9e0a446fc8e0d077e154c2b181e51c4e38cc45f8d1320c6169c4388d3f207e0cfc8ac8eb700ca3652042c01301c901ee0308e45051a0a1c65780931b9d01ce0308e451bf201cc6f1828d050e32bc74e8dce80e737e414080611c8a316c039804f238e373c1498cae802737e414080370052386c0308e450d1a004c6f1828d050e0a2c6578dcf1c1a0efc02081e50aa6158c45e8e271c6634fc39a8e4f0b4e21fc6898fd5060e42c47c983c11ae1004e01b80291c36018472280131b9e0a4c65783bf238e158c72684df1c65004e01b8073050200a470d80611c8a1a3462d8013223e3934359872f0dee15a474a8caf008e344ca97887110ea21e481f88cd1192446417383b9010901ce0308e451c1a198c3e240138502018472280291c36316c009800900e601b403d8d3f195e389c14a8e0d1d26032418382f91a26566407e952e81933a4c124824d076219ac336833704f20b948b6404f8d520c24975824b001600241de83b104fa0cdc33a82e522da09da01bc037195e00a470d80611c8a43d402740c380c239143598d38809f00dc65780611c8a00a470d887f119e37e40278281052a0a3414986df0db638346f18dcf010a316c6108ea306460d0418283bd1c9a495438e86f71c91013e6fc88270fae00dc65780291c360184722868d009e38fc1f987850f16389c7288e0d1caa0634260805721e64ba40df81c91ae236541e2916308b2378c1ec826680af016402b8de322c63652027c7d70052386c01b8caf005e395402781bf012e016402b805b1bc63654abf8e26810b4b84713402b80c200ac722404f91861f5c0148e1b00c23914346804f0dca1ad43598e27010a3932027c7d70052386c01b8caf00c2391436c804f1c4e021472687331c66195c31f86031b2a3d5c25b8e0c810b00a470d8037195e00bc0308e450b1e34fcaa18de8809f21fc0148e1b006e4b8465740379bf2018472280371bc60a9c8e3804f1c7e1e2c70687b11bae0ff49a6404f806e378c0278e27010a373c153806d228a35c406480c31c19032601b8de3238e0a9c02781e522f254ac2cb4085854201040308e450052386c8e380c911a604f47268d131a7e38cc39985a6809f37e401b8de31f2a17ac36a806d043e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x426a049c0012655024600092cc810f00047f5407b8002038a012c0010fcd007e0008686803b00040124003a2761a6c6d4400180020a047b180030002087c10e903c8003000c00f809100020074001940e803b021c00e894307ca000c110821d00f63e34aa68f3e803b000c00e86ef090634b200ec9f700061a04339821d13321c4c007c709217a5522000c001010e024410e800f019e07f440688fd1f2e1e6c4bf875308a64ea2007c003043a024c229893f191237fc9c289168003003c048800113e2259c324801d08a6024e4e380030ce61a14896401d93e2000c10f821d058a322405a891713ca167c311928f0caa266463688aa8003000404880030cf619cc10f821d293e114c20c84af10ca3d3c3bf400f80020244001867b0ce6087c342821d293e10642268453001e3bec3bb8013003a27744ed80218c323b1a00ec4af10ca3d3c3b48dae801f19ec34289d91df627ac3bb876900250006048809300060004007848909463aba007c003058e0084007801d13322764248896723ae02540759428804316cc4e240018186000c1638001122e003c01085df089a11144a18fb9138d030e0018001001e008424680c3120a177c2268445126205d4a10895e8187122c0008d811ece025449c843f00060b1c24284451bcd025600186810ce6003c10e801d23ae243407587131ced024e0498003090e19ec33986850446311c9aa912d12fd024e0018487191d024600180911306024c6fd40918006007e110821d058e007c240954d0631007e0018221043a449416340178c4e406a001c0912b7e007c2d880c3000604743408673043e0874064836b06ca1c4c6f28dd11c6a392c04a80fb0e6a167472382bf0582383c658801725aa04c43eb8c871a29005e10e8dd1005a19cc34087131c961a5471a821f1bca317400b8d4100be03940d98f9f068a12142c98397202e39040e8881a81f727dc1d089c281cb1cc419589c28193024406180031306263400f86810ce6084c4be836112f61c4c98140918006007c061809106c20dac4c1897d0916354438092291305024600f80910186039406489f681cb030c04940c981862664384879d11fa21b406180c91332407c4c840c98ce61a0438980c3019243343da40c991fa21b447c883d019e0bd49208463096226c2061c003003e1a04339836706de0db44c6897b12fa1c4c38482d313161e7406790a88123042c0484003803e1a0433980e5026e000c1b687131315000e00f80e5026e030c00180fe8187030c07280c9003e04cc14080fb01f903fe00f80e502660a0407ec09106e503ee00f892904460a0433d86730d0a4d544bf87b5010e1bb43b18f0d13ed032600f80e5026e04cc06182810cf619cc342822309820244064837300064d5400f84c1027a1ed48b981e50cb5000e110821d08de000a064c01f09720322072c21f043a3fd464d40c992520dca061c281043e08747b18dd11c8e0a1c6f240959a6a282a048c21f0442129482140858eb63c4203dc087133227dc984891680e73d1cad240658c92574a02dc5a32a25007e03280731416007c04389f6803f019402d8673001e1a1400e801f08fe1204686876301d626a406b8d10803f0194340867b0ce61a141f581f308ea02141af801f0cb201ea042c6810ce6003c10e801d0e2603ac4d48e07184d01ce032807313ee016c110821d010a02441b4835f131a270c04a80cf063e1c0400283ea812b07f44018f471f3a25dc0f984991f3d0246032805b001e007407589a901ae309c7cf84b91a290216032807313ee016c3408673043e003c10e801d097611fc24089d70e2603ac00089a91396278c06b880306fe343c67e8d0319fe0bac1ee885680e7019432684a900e612c443588610f6a3174a778fff140901ce254864d091612344e1940512ed0196042807300ca19ec339821f001e005c10e809106ba02544c18d050f6a1bb42d78c9b0cb618f405b4095810a01940494091810a01940488093810e1ed2048c07300ca016c11189b1012227c44fe896703e63604253905905f60c3415892b88123019402d89b100e61a0433d86730d0a024c0488967003e03d403d830d06164332048c22303e602446c04093810a1a0433d86730d0a1e94253801f25b5024617d830d21990216039806500b656fc0a985a31c6a33ec042898306ba26c44fe95bb12cd021671a8cfb043a374462e821f1bca19ec33986850446084c1f08f9f05f64d541868d1512fe392c11883c9132a206420c84891ec212cc13188690d6e1aec904407380ca0ddc02d8073010e0212039c073010b4c244cc4073a612268c2d1951501090196032848108fe12fc25d86730d021c4c10e8e4b0e120f244c9406587d601cc340867303e6019462a80050e260da44aa406583e601cc384895906d24c140f989550cf619cc10f8685043a397403286ed0b7e1d8c721408584222562039c6730d0201cc1af871306c6126c02d80011f3e317462a84c10e1239e4624842b12f501ce0ff849b00b61a0433d86730d0a007c03980f500f730bc7cf4073843e088410e83e7098201cc4dd85a30c92194ca8988ab115e26447a787eb06d225f44b8807f025a033c906831e80e71ecc1f3405b80b601cc48b84b50976130462f407380b61064039848909161234489890f120a41648708347080a375a039c92d010e) (ReplayFast.packedGroup 6 0xcde00081fb03fa0a4e0a580311cfd0996539817d143900d612491bf006908868128a8083430acc54040578dbe1ce2000c05720b20d1413280010c32188c4fc822113da015c0f98119034216b418f80e92049000613283370c8e088414989ed00ae000426887b506790a4e13283370c8e0d14503834305250cde19b8264868b53d402b4235887e08d2149c39100ad068602b89b7133e0cd479e892080af0f1c1328057034218644b941a1878e099402b86150c4e0684499405784ca0a4c432886b100a3d3c43081fd0f3a015c32a4293878e0a4c4b9822112d20004a87896505f712843ba83708527099426a84d30c8e1ee2110c49b0442099426784d509a60bec3dc864705264bdc82c810901ca248450385a3068a27e42d684ed1c250a4e13284d509a60bec3dc864704420f1c268897312f20d144b7863505250d1613284cf09a21b742ce83450a750bee24d8221078e099430a82fb25ee1714311896f21721dac1dc87af099e134428181ab09de3c6a1dcc61505f60f1c132822125ee1714311896f21721e841e142fb87ba126c1e3826512e63d6431189f905f61ec42c682b285f70f7413283c712e6188c4fc822109363d9c30a84cf09a20bec2748e1085f71b440728fcb09e205bc2f4422184ca135426982fb0c82216c110880d11f622ac0fe879d00ae194a17dc2fb04ca189c1ef43b78b5a0aca17dc26509aa134c3dc8647078e0f7c1db8973078e133c2688fff05f60bbc317890712de3134625808b058230621dbc26509aa134c3dc8647099e13441db94f5140e0ee432a88ab115e20147a7888b03fa1e7429e80cf0e024c7c4fc43b784ca135426987b90c8e07cc8be83b6877309940f9864722fa0ee21efc2650c8e0f1c4a594f512650f7630c8264878f134c26a82650c92216c47d920d04ca192426984d50c8220340fe80cf044222ac32983a18b36160a163c46f0c8906e639181b88563033cae8429189421db43d8426580020a4410889bd04ca27cc24584a703e6407c91488650e0220147f7864503fa17240678585054f13cc27a81ab063e03eca48933a8523000413289f3099e25d424682910c9628041d0922d0eb6274405182ef124d0a4626984d510ba23c4431800104ca27cc15392a505220e841638a0084cb00041e38a010562253c132897522fa249c05194a513a10ac600083c71402126c26784d107ba277c3b482b112ea43848b38013124e4d5c051909f13a21d6c0728e251c3213b48a642b18c96062c15843dd80020f1c5008f6712ea134c26a864b10b2204442e8803089600041ee8927250e4f344d2900113790f76225800109aa134c42e88f1056205dc1ee8765058e185430e81ef016227ea1eec00128b63e5c4e842b189a6135442e88f107ba0ac43bd879a87bb135426884d30bf50f1e00083c7129e0f2631881a0878f00041e4875b078d0f269e4800123d60f1e4e880a3124e133c17743c38a0616b42c843bf8f6a054a1dec5c518e251dc00890248773168c1dbcfff12410ed63a98f88876318bc85c43a1800210642138433087e277c4e893ef129d0e4619a8920867b0cf4870437b894e1dd49fb43718f6a1eb21a1c34312e655c445588b51e9e21b47c0901f133e3fc44db43458caa222445642ef9ffe06cc0fb81f51896041417743438c920cda19ed1030c0a1824792433789a613543dc432b89320392194d5a101290c8676a8f96863f19142e48094863321b48fb430b80de467a175c25507e1000600082eb0616452c4a2430b80020bac84289ed0b72279c26784d10c3e0c2c4b490e1061a0cd448c808b1c42384465280431cf50c2e842800105d627b432585b913ce187c0bf82b085d71ecc32f865d295e133c2688e11189a4192163c4d509a20b1a172c48f02fa03d417242b189aa13441584001a4ea0004185914b05d50c5640f86ea861b41642c793a28003129c0f98f8b0c8a16bc93a80010b9e1c04aa588168617452c89e8932860b3d3c40281fb193a1e6a17dc2fb1ffd06867ff85c503ee07d417f81a10a16481217fc087003a13d42f142fb83ea07dc26784d118f631dc28582ef89ea0072175c48d09aa134cad195a510ba10fc325862d129501f60f992d702324b6c0f4872b00f90b968d6812a858f08842fa42c1808601bc05c42bd9f2e10cc9b142b58712111c93442b3a6221c04aa590248563088444b85f685570aa43ce426589aa134c325862110b2225c13242a98e024c42153c4d509a6217443188f1254a0a963c4879a85471dd430842a181620502149c5031c410a463cd877d254909f6076872d25b5099626a84d102fe17da131c47f20e509863d0835a846b189ca0d4233891e494a111d1eb28f60bfa110c4d309aa216210fce5319510876997879a842f019c28a823521cd084e1ae910a841f04b480140038076000a0f4c5af0b25078eaee8be683bf041c1aa41d98b5e16420ebc1df080a116a0e1c12f1a5100060008fe48373000448141b38002258a008c0010021067e000819e83570004adb41a3800256f20c8c0012b8d063600095ae81bf000406f417980021aaa0bac00119b9044e000811282af00049d341518002415a0a7c00126bd04b600081aa824300048c44111800230aa07fc0011e5503f6000933881f7000467940e580024f6a071c0011b25032600084fc818700048aa40958002)) (q (ReplayFast.packedGroup 6 0x53a490b922927f22194434886b0ea61c040ac88050fd621840fe80cf09c62fb42d1812b039a55c2271d059094e069c241950525fe0de41048cd10b1a4ae226fc1a109be4c2479e8bd089bf08d45d344d5a0b2129c0f981a118124c245cd831f1b9603a427a85810b0a1634387871101264cea262c21115810ed61bf91f08107020c1da43c7869a4e62041c08304220a4a041c293078e2b0400081a115ce168c4a484df0caa22ac45788051e9e222c3e681fd0f361e7476580cf0eb21d543808703111e4c7c2c2888515be137436e85410a76020c28043c783420f1c27084c50c4e5294a8488ab115e20147a7888b03fa1e740678701263e16145f284dd01161b742a044c5a94a2fb21e3c1a109c20f1c5e895092612189c45588af16fe20147a7888b03fa07ec3cd879d019e05643a98701263e1614a828bc909ba00ac5a943c7834213840f984d5098a1c5499d87650c4e195445588ad100a3d3c3e581fd03f61e6c3ce80cf02b21d4c3808f892a0a4e041e3872f1e2611042168b6089c3166c2d1859f0566303a262c1a109aa07cc3138655115622bc4028f4f0f9a07f40fd879b0f3a033c0ac87530e023e24a829381078e1cf47cd86dd263e2daa1e3cf4f0f3a1c0440281fd019e068423f84c516e619142c283c704aa02242e780bf1981137e1db91a289ab189c154865509aa22ac4568715100a3d3c3e5933b250e07ec3cd879d0eca2e9c0ac87530e5e3e24789842d17290aa62cd85a30b3e2e9c60782a92709135632a88ab115e20147a787cd250e07f43ce8ba7019e1c0439e931f0dba2e82269d35b1eb513462cd82b2898b555c5fe445f89a25004095429383420a4c22f8c0715ca028c5f584311eee2cea22fc2932596117a11ac5a30469117e26281a108be0fdc2008bc2898b06845978a9b1626407c245886b245221843808b3d2ae218949a38b34896b2f0c4fe8c0888bf2b640328ac087ef27fc7c8429385260ed21f5c0a317d61d6c6098ba50e12493c5b88363298d0ed60d08ae5014652945f5429383420a4c1da864907d612041af83f70b46194c7d488aa87ef05ec7d4904487d719241fb8649098a12d45d385a30ca63f7c45584bf0982117c1f584cf1729131632484b5174e168c32988a911563d1c402902123d62e547a08b8a896b016c94793850b36167c3809311181d119e3139290876b06841498a9b167a168c9848b0509020d7c7d4955a8527068414984670c9212d45e885a30ca622a44558f47100a3d3c81081fb23d61e6c5dd8159076a2ec225ac9fd01ea124c25a4293967a2c4c2d18a9b26122c1424084c506d22bd40448293164e10a412a84d1aa121b7c457883505310a4ea52950905262c7a267c3892401131654d849b0992130c6f694a50c4e2c7c6f7844f1f32507c57a44bb9f2e2d6209cc26b027203b49db44b582f64aaa251c64913fa016c5bf4467958227f4573445f82fa541c00c85a302f510467ce85a31fd9100607a84930c4e4aaa1fbcab300b62b9a1f9cb0500b62cf21f5cb8b1f4e36ca1f3cf9717610f9675e881f0dda1a7c35086a31d823aec72c83df8eb6008a19ed26f04ee01dc8ea42219f1e3e020d0c22114f6068419e822114f60f7c0d0ca87034228c4253822114f6084452e8a89203e219443487cd0f6a0f1c3d78a810e2a1674a4343e1890608dc1c4948084430d140d08a3104222a1c54481a11462126452e8221143a3d9c0728a731eb2123c07683e1149e3e0416988f110ae20fc1be837f065a29a412a847f130228fa1f0c1a11462126407280e909ea16042c2859b0b5a1c04540879d0c4640ba110ca8715120f845278f810e1223ecaa48861019e54242cd859d04410f8654394a514d206fc6a681a1146207cc1f0933b1bd60f9c2168a7301261d841f243e7a6761d946f5849903e6238c3a98dcb07cb120465b8443012609149c943e183e63fbc0d5871109e615fc2c680ee867b293c0d08a311fe20cf21efd14b143a2a241eec43f25b10f1e4028f4f03fa1e740678701263d0a4e1c48265888652e20d0c1a10c922a1c1328a7b04fb1a6443294c284cb06843248a8704ca120424d87b31cb63f7c3b28a8914ba0f1c50e809b150218a436e869911c21e4c20c8441098a0da451f41a183422a1c1498a7b091a0f3c52e93b504fa081a1e7cd33203d0a4e13287b30526481c52e429380e60f1c50e87b305250f1e3d98265090251641e3429384ca120481094a514e629a406487610712110c12283ce83430a4c52e864d25960a4c52e826509020d7c7d481a115110e8602e80f7066d0a4e249826505ce247454482930e020e847a38207040a03e407b8337034322ac0d08652866f201419b43c789361eb451f8323098e45946f2825514e6112c2218a1d294a29a21d0c803115207f432980cf07410a4e00084932a921e7447888fb1e8e1f3c103820503f6017407b82928773218c45488f1095e0a961528650868b1eccadf4265949e099453d848d29f62a2219ec6991ede2972132ca4f068a09945348a891f0223ec3e791eb143a0cf454383918f6647421a2ca4f0c922a1c26685af0e462a243849549019e4c64866426595123e0447888f911f620f43e781fb02b2099452e833d150e0d0e3d98fde867b0684a8942659e8e11fc24982d327fe081442b822506fa0f34228844304c906862cd859d0341) (q (ReplayFast.packedGroup 6 0x16ce6f581a28b57145c71445a78d461baa1dec62f0b8a0ef46dc45978c4629e22bdc57b0b2e145c74145979c4614c4652457b9c22385c2928ca28ad3409c25394e28ab707d4a2b45598b221a9c0d544d989b2038400e421d85b6273a0d8c427043906a60d881a90039155e44084178712105a2a8c7110e1e007a26cc4d90039151ea5e86af0add150e16d835d062d1416ae0865489db090c1ea44eb9e4623649588f1689c311741e944df89e6178226cd0870199133e21591f08977487493d955e896b207c6cc44158a161842204c7c709c9038e75480e287e71414a79422b9076122c1699379211108a6114822b048d0fae2ca85990b5a181a0aac15526c90f9e8568d6685530b6c1f342a788121d34a3942418cde463a014c48106d23e8a013c02922960904254802684834b2c12083bf0341090601381a104821054258886b10c2219440292290e0207f406789ff167a55c498f86231669090601381a1005207cc1538f670482122c26f42a787e6009c0d087b5204e0fac153848b05510fce24181f30052129c870905903261ed46fd9103204e0de4365809508a608dc269816d2271090690b84b10ea621ac430880b27f22e9c0ac95710c2a09021f5c2bd17610aa62d18715242e12c4434886b0f9a218439e87852ae10a9e15e8bec848317a40f5c6450b923fbc25382a683af3e048538f82804f009c0f580290342075c60983eb01462fac3ad849709020b6c1af8fa91f2e4f5446b88fb02b21f3c0fe80cf0d060c5c62387010e220c043a4933f181a16849f841d78342075c1548029037e068410883f30c92090459e43f387e6194c455928f100a3d3c3cd8f97133607ec3a98b8b02b23e245ca84910032060c0c3853d20cd075e0d0848106be08442708fa91156194c32a864903ad128e1af84d887cf1cb46748fb6878f211427d424789aa13ea0f5d2cb004d052636f9360825720147a241258b3e4a3a013c029096a009c0d0812502a6304c9848ba50342028c5f5875b16762f3c07a84931f2e4f5447888f711f605647a3884b0f961f3c10081fd02ee033c095844b29fe07ac5b886150dbe10dc3ca412b89022f3c5fd8ddf06fe108416883ad044a0c5c1b484c102922dc2092c1a1025604942518241a6122c12095cbd1167a124c07a92ab0c460edc6074125890206fc0d081250482112c1e341258b46120424d812b024a1b7c1238b13164e10ac12a83e7097637b46f885ad0de512ee260906b12a50f9e6ea91c31c0904ae1b4812a878f168c32489fd0ca622ac7a784cf07cd091e2d1824711f223ec3e687cf10c23e6c90786550e2a1c043d88deb03fa188c04980cf166a13ac2c242478f363e5c3a991fb163d09062d1864913fa194c4d98bbb1156124400c88051e9e419c0c381831f2e14f2095c12b115619540ebc623076e2cd2095cf4f18da3e5c11b8b1e824b151c5b94027805206840138bcf18263d9c5fd848f01462fac5fd837f093207cc9848f97174a23c42408645078e215a072c9710a864642013c02903e6009c1238fef25f5009e24c80e520b203b47b3938121c206847d08027024a04aca088def0c460aa46f68f3b0b5a2e82095c2a91bce37b479d812b0b5a2d1c379947e824b1264072905908aa02ac16682c5103e4dc412092c319a1009e6e9849901ca009c0c981bf090203a47d184c31a0251d4a088c9f19a237bc09285ad1fc21bcc0eb4247893200a482c80ed1ece4e040d084c1048e0dd425d8ba705523cea25dc0e520b203b42d18f3b1e722e5406784bb17161d6c2108e0b09ea3fa42c244bb81563d540a7822f047a207c85f84ed00a1091e24c80e51ece4e041b484bb0b46167c5b98c0f015a091a25dd059021e039407681a703e61544095824716c22d643ad8421010e191470585d103e1091e4b89191048e229a095c07f015a010409586f30fd21fac7a788af0f3612ec32a87891969154607480ed279e090c3a9879b11f21fac27a812b00fe4d4225ac0290342301c60484b50b462cbc3da9103204e1c547a9854f8e02153636581f3094e1c8c7f781510eee13cc0cd94e30afd152e32487d11f39151e5b88b5313fa2bd22a1c6a3114d075ea6291a8805300a404181d70a86084413e8a9a8a870f3c56044fd8e3a234427e4029810644f40eb4001800200a229ec0012915141e000875684bb000412e450180021efa003c001000d13fe00087b689fb000444644fb8002223a277c00111711396000866889c7000445b44d580021f0a266c0010f751056246848b1625075e041841515b20d0c20a81a101062b645608ae703ae2a6c266871509aa16e456f44d581ea16847a9959d1e71075e99480ef00e212640f984cd0f66396c92c87150cba1b2c2cd873b03ae2aca20ac4d508290fe6045947c83af120412784c706d210147e583f903ae401474783d489ab0d1404144158106302426a81a109c616e4600808b0b4216bc3969153194e10540ec44e3965e06845e180f50b72300404585a102561a643f444c581163cda172c69d06290a4e04585a105c9020e1498211098a2b940418c070342028c5f58431179e122ca7344df89122eea262c0830526137c56c9059098a07cc245901f24522194380880503fa033c2c284f5063d137e149821101060a4c0d084d509be08d45e844df85260684041905901da135426f848b203e) (ReplayFast.packedGroup 6 0x1d3e6d688568e9b18ec0f84749813a0072307c4a1200e3f1c30787b0899b1334960474782ce05b400e42a18b6a0a823a0c6f31be119661b5823708a6196216ec2dd245d1cee318918a893f109c24f421b887a2d6a10cc2190436215a39bc24300391cd636e8736813f041404f472f8c2a478a301c2371f1a180c91b91388e570e8c42b47258916106c1bf958320911c761688357892e0d9c08583568e37024c3d8471186ca442a386cf1f1e4e14bc67746fb8dba2a922b5c5730d8e15aa37cc75b086e3b4a378c14b0a79199e8f986668dcb1b948f546ef8ed252aa2abc389041a120c2ab43198c4e0c62372c16128491b6eab98bbe8633194418c88b48db3120c95d46d58902083435cc4430e3d1ade04493c68d6b16d431f42f985f244e22eec5dd089e0aa22abcf4f100a4dfa106c23709064aec16e84a1071207cc9e982450486024c096933b0aae08321fdc48106be311c10e900107f6454a339c2e10ce5005e323848b002d1aae2e087b8885306042144693a8b63d2c03b81b484eb09d47db468f89060d847d4468d89265732345c59d0ca910a6044842903a91a1e31386608d0b54046d94681a682195233dc0b3028d19ce24e90728cdf0b6c698466d807a02f2334c4430bb9199e247825523d119960bb90fa8cc710a417546618b4619768178f808c83188c3138a98813f027c0a2463589361dd49fa815708863f1c307c727277d181e1b78f428c0b189c3118abe83a710e40e94415882a0a7a154c35f0551127e24893e88057168401541b98372132a0f5c1f303d5098e24a8262841f127c10745fd8d3a3ed22a4c049004d0b062a482c084270b6c10945dd86be42022d9c48d27cd15c6245848d162d0a0e212949884ff22d4436901e843f120c070420985020392024c5d7043e0122095cfdd04fe1832070cf4f025501261e48048816f03b40bb9466809301244754069892a488202ac4810936093c74784c68093183c0248c210bae12ec9fa87750d9e4efc86f4049a75a17142eb849b0c1e1304024805501ca18542e580b6809301242eb8a0f1ffe312421c842d1472055c51d40558936130407280bf0a060154070856705160824034859280ab02fc2818e0300aa376c2c98283281201046e340b7a56a02da20ac41518424fd436793bf0c8104ae906812a84ff3f7413f456386d212049184561890249e2024c04911d51426658828d1bc90e9e84383168373126c0dc429fa046105211cc3a71afd073e16d889d047209bc0e780c28093175c024821f86be1204a4e91530e5a0aa43b587711f6e400414f81c38aa2422a0abc7751e9503862b18561232101567018ddb0c0e0a2410f404980aa16b402440c78d3a52d2038c5710ad61a8482d40498bae142402480690c1e015403892f7211e4c8a05dc7a1002501c603481c326450126307850903a202ec2eb805501da334406380e102ae53143178cd12866012403886a111dd038628186350ae20384a19415799a237b42d18b57155203a4313815724262be205dc5d709720154307862f01751426a44805481c31a8482d93c08177140c2b89433103e444a02ac0bb0a1216342c5859b0bae183c2ee805527ea557c37984150ed61dc42d994c50aa253d407085fd063615ec12286ae8a13175c30780bb0bba183c05d81d10de6015428494c51201142602a8dec83a3220490f40bb8bae1204307805503a202ec05f85090b321e84a9e92788a133f4c28492890b12311c18d8deb0e220544aaf40bba6ce00f481a80ba83a3015430785d701de398461980e1819e166c2eb84810de603a407085790ab60074285857b03a2531420a8077092a437c20184c283a32d444c48af280ab183c2eb81d100aa1776a1c92f7017d01562eb805503a216346f580ed0b36183c37984c12abe4fd483d81a323221c441e485dc8bfb2d442a58af28bbb4c549468295819e52ea0e8c60f03a20f242eb80ef00aa166c30786f309820b9c7ff8c491832314c14a8c81060e15e42fe8c431896022c61f40558792183c02a85d7098212e42ee943901da1bcc302890101ca22cc7ff46059c0238b465382950bfa071c045946715e5177637985d725ee069c801929b017e09dc8c88901262a38047168e2b0c0a1e0400940558c1e175c077805503a30f2405f4097a38e4d7202ac4c10de633d418390b5120238b41878e2f0d1637141738ca7289a40ec41087d91a6e01540e881bf012e362c2a586dd16ad07463798cf5060e42d44808dc5194e0c3c7178e2d1c020744a8585fd0e5e072c0e3808b1c6235ac6c68d1b0f421c9c2ee93bf1bc1196689c8f8c8173171495a80b90b9701ac03792048b4f172c2d346418f42184a2d3c76f0ea10b3616685a7058918f616682c50d4646d2307c5d706d24eb2024c0ef19a2031c0ab80492865182675c8f01050e39f2145ccb50c120a2c78546099b920a0c6ee43938b5a154498841cf8726007a0ddc1bb192e32840e78ca88bef190c2fb46079c6e0a2c6ed41d199ea0c1c85a89010bfa380471581d1194d180e11b93931f1910567ee926f243a1662038d08f00e210522fecaa30a962a322fdd00b0aa117de3a7847c8beb49443cf45ef86fe058463745398a7214b467145ab8b56391a2f6c1712541177e0d187a88b671e842d944df8ec2137a2ebc64d0f6a23aa011ce1d004637422dfc64d2595)))) (q (q (ReplayFast.packedGroup 6 0x208ea7a831e904311fc2218f41004a0dd43fac23d02e61c7a18fd05921c207cc7d5831e899311fc3fa84c8903b07ac2c2481b847e50323fec399009207cc32687b5204e0e043938fef07251fee2ce95128ff31864a284233909a20fc2158dbb136a08ca3fad41306e91fc67a7880503fa07ec3ce80cf02b21c04ad647ab891e1eaa36dd311061e4092312c5ad0779067619a819c8b53189c30c8ac08aaf155c2dd86250b522b02312c61b0c4a2f222abc55715820acc2d4c617157d155e30d862505662f22106c20d0e3d105e312868a86f716ec1594155894e214c0aa42a1894e47349fa837b0eea06bc20b8445110106661b58602821336d408495cb032606642d8859301be1654150919e833b06742ab85a916ee1524a7788b510da543c5d58f67033a155c2d48b770a92191c18c8ab88b5306742ab8a5526122ed22abc5a90092009c30c84a7095207cc32683710f6a486c81388ab0e4e155c3a545a98b5206742548a450c9a1ed45308377204e1c24782871520220a748498f5324ce39f4770859d000516a60ce85a90a92186424181f3094e12a432687b5204e1c9c1b8804909a6486c45588b5100a21b40fe950f019e1fc43fa8419088e1b6a3fac47727b11fc699183808fb7152452347958c32009a3c3c03d21411d3e43094ee8e17122c258886b10c21b36a7785c38792009a1c1cfff004d00862458020833b122c258886b10c20e0c0ce94ef004d06760ce84a90c9a18c490290590b1e4ae2155cf4f05550e0e254864d0b52012482c87b51bf6409c1c0858d070516a625483998c9a26fa1c1d31123b240921c0c64d234618fc720432f8b860592192c493065d095e30a8794826b0dfc4328135109253da100d1ed2456526c8b041d1833e05a406f413590c6219442b8f4f291d018e1008063026a45f4590413580c608045f7836717660db45c68f8111f220f49ff822511e20dbc5ad8709000a0b4c24d8493248a215c38a837d031e16c474884bf0982165423e8133221a32ea031c20122fa095c100836f06ce0db419280ed026a04cc098818f03a213041c08af7130e2d240318b5487034c8c3c386f319650c962d8820104ae126c1b7836d0702063c26085950e2a1e841928af71692124c16987091f0227d4478884110ae36b43dc43258402063c2ca87a10e2a0dbc1b3859318420e0412b836d0982126c9278b070706124c7cb86df086e23c41f2883f04aa0c943a78b96870713043ad86df086e357c6ad91231ab90e0612b820106de0d9c1b68b81249e2d5212bc20122fa08041b38bd306da2ea4169836f16ea337c504811d167e124c1cc813502620e042d488930eb610dc7cb87e724ca23c447b87050e160e0c41f883304ae13ba1cccb3f0b6208041b38bd309260db45d482d306de2dd466f849b031e13042ca87150f421d6c21b8f97106e49944788bff107e36b21c0cdc524aa56a2100c20102124164100c201073a0e64100836b16d20e0409a8133000a039c6a886450b020bf42e484f5085d0e06100839d073208041b58b69000a16c42c985950d9a08a66a88fef0aa108061cc8be1173a08041b28b69249e302a100c39917c22cc45ce8bc518161c244f785b12a961e144a880ed00c7124c16987091f02552406989f511e223e4408884110ae20f410090a5065a50741c1838127fe018c38c82288f0b160c84985808bab0654a6c4399873217541b08bb30eff122c395c39d245117562ea821107322e345d9848b29f62fba2eac5d50e560dac10d43a1891a407c43188651e8e081c1d082048e570e645f78b21126a2e322eac3991642123425685d5171a2194359cf4f0fe117561cc8b21091a08845f7442f8b6248bc3b681408847262c2c086a72646137484987130b220bbc2ca8675020a143a1cec7011aa10e661cc839d01ce1dfa1cec3990baa10bc218839d06ca041ca058422873b0e74a708b80873b0e7421886b30916407c47688648d6742747b38ac2873b2f4c1ce901e8bab12cc43282b19e9e20143ce82b103f90e764328f4f100a218c5d48bd309160b4c3cd872b03f50e661ce836b06ca1752197c2d30e120cbc1cc89e111e917569d584b110ca52849d587db096621947a7883b100a2ea45e982d30baa1e12027c79d009e07f21cec6b3073a1ed407385b10d4e03223f8d20d1aa11f6e7bd87da873b108c1ce46b38ef60dca1cec7b508ae383a197d257073a1f9a12bc257065e1acc14b47e7a5fa0bca3f1c5330fc51f960068009037914e609990588a6714cc29c870c8a67149c299853519cd07266b68d610392325a3f1cce519d91e263c48b068fc301e40da47db857a2e723eccb070f122c82206d59108191f5e098905888e711cc23b844d08191f561b686e68fa3079c3e3c0af197d05a61c781691b451f1675c927b1e111f0e2ad80de8f7f428c2c347bba162347c09f478b8dbe10dc3c547b996b60dfc5b1474d81621d323dbc4430712528c37692c90d8a3d2a3b5c0b30ed51e961b79230813f16c40a3809f01bd1e7e2dd93108f173b348d88e6c8f13089c57b4787a14649542c2478585e60ac4178415583e6042410585b10c8a05542c9477f8b6207ac2c0422b8206041400e80df12b507e6402822b03f11dee085877a843710cc10d477b8e5a25423b7c22716c51db6082801c8ed716d40a2475784aa37723a8c2df286d) (ReplayFast.packedGroup 6 0x2f020a4c149091a53ec5bf85ed16f9052611985ed178102ae08e86490ca222ac4028f4f015642bc32687b503fa07ec3ce80cf02b21c0432c879f02922d3a055c6490ca222ac7a78f81100a02ac4c791a72af207f402e80c5066d0c7e094864d063e18642a489be863f192432888a91e8e22ac18f832d088e3dd2196c549261e0124a0b83f7176d0c7e32490af015505562f68bcc82532c3c58b81550252188c1db8b10825304a457d8483063e2c341c482b5088e2c4c90094de863f109c24488730c8e0c661e48b1282ab19343da8dfb137e0de42a484530c32055490d430188a211fc102820702ee03b40f387d1013a029c23b80cd271108ce30c8bc28107020c55c802516162ed418c8bb11b661a1445588ad16ee3d3c400879d0e0235440418ab9046612040128b0b06022eac0bf862714aa1adca768b4a8633020c5da8ab90466009458585eb0d0a2ddc2a4836d275908ce0418ab9004a2c2c01b8bac833b166c1de40ab8f922f1c7c08b7a8107009404180ab033a0edc302419d804a2a44324808308fe1944455819d2aae2aea0cec0251522192432888ab100a24dc2488cf92556060c0c3853c815702ac1198db311561acc6d988ab0c4e541c23f819c8467189c58b812915f60db4623849b0632486c11943198c4e2c5c0948afb06da311c23f88ab01c231b43588d5082531c247c0954911f616c40678861204a19542ce8b10815711fc05580490a9216a432381290632284c56285a32436540c45488ab0ea63d1c402930f03f62aec0ac8d68863304a405580490a9211fc18c8389088652e46d94319860205fc2d4864d036e2efc52b8d8f0b4618fc2d68d8c825302ac2a48647009216a45488a27162e168c0949503115622b424d8753100a2004a2f81fb15da05642148f89161902ae23f80ab0c920c643138db32a0e22ac0ced55703390c665098ac500b62aaa180c6272a0d06765bc8685177d02ae5488a27162e1a1c57d4083804a020c32687b5023a02ac17380e7033a34541808a91126e192424693b51e62081c02e80c5066e2194455950f0ca22aec8118556860300dc62e83190c8e08ce7ff8b12833b02ac07384830c9a1ed45878abd178e189c6d9950711562edc7a7838924021e742228701169e161436f84e926c102ae11980ab091a00dc0ce4233961e2af45e3868516f5067656294fb155502ae5488b1707ba2bea041c399009219340418379050208dc3da83811ba2144400184e91c39020e326940e804b0cd4012819d010602ac5d692f7176253bc45687cb0c3208cc0148b4b1ece2eac5da82cb8ed220aa119c19d004a020c0558bad25ee2ec452a8b77250e039640288ab29dd02ae05584991f424bdc01384511ece43849c0823300520b2c5df8b570c3210aca5880e485974164323830114ae28dc30c876908560b2c4714301a0b2168c32988ab1e9e1e6c165c753071508ce82c80ed0c8e07cc1ba8233148a2e0c2d187ed1e7230a403f80cf0e023da483285848467191c119955914c108ce32388250c323e0447d88610dfa193c2ce8a5a82ab3dd445540ab94b205545bd80ab0a9105569848bc68107055404141298caa168cab78bd0808f19dca374025866a00940ce8083008e01240948a65034200a451c8f6721c2298c0bb8a6d0c320c7a094c0470092020c012819d0a92191c16580291ece416487080ed03260cac11985a30ca61fb4457807f0fd604a4067816f094e07cc0f58fef00a216141ca830084672f6c5ae87690466559a165c64717c6168c253864d06e21ed4614854f204d02ae26994ee808f020c012819d008e299424c8a4705a607cc5368f6720b243849c08a6301da064c2478f8111e223e441f883d06560ccc19693ff0e2a0954112933b099628e4a3084550156053c8b582c4808f020c012819d09da4bdc7b390e1004e4e040c98647029e0b2c22a832b01561b542d186bd058a30a485180472a9d1b563239559171d1af682c80ed094e07cc79d9435170a12fc3b4847d28c2004a165c19d004a13b404192f7004e191c82c80ed1ece4e04253837506560b2ca0886191bdd0b2e6f38dd30d7a167c2d182cb01ca2d7235ecf3b0fda0a245a044ed970e2f8c2d1931b1e750b2e03f80ad1985020e012808309da0b2c50a44ed810600942a4864709da2b342d184d30ca513b604182cb89da1522041c025059607cc3268fff010613b6ab784d391560be64028f4f03fa1e74067870110390b2e50a8acd26122ab2117d1771a3e331a012c4a722ce0092106c3d30bb24d420a7d059094e4d0c0658f352675009601284a703e63bec1178483041a11447d09059004e191c195814f279e0be43a9876126b606ac99d84d30da21864ab59502847b1c043cb420d845e009477d864d02e2083424193eb094e0dc43da9357204e41640d58095071a1d7c276420d8906111c106422f804a129c35e84511ece3e8482c938106ea0cac0a7823d015608bc16586ff03e11af601284a70c9a4fac36a83892532111cabb92f3012a43f43da86bd01921d8411746d59df6193425383710f6a19f49ab90270e261532012c33500490c7e36f817282ab07cc7ff8154809f20147a7804e804b1ff4012882082e71da421582eb10aa1e4a012d059021e438418f86d502e6009218fc049063d20ae2159224904b168c79d48218ffa4164870810f1042)) (q (ReplayFast.packedGroup 6 0x193c398879c804718640ce40178106005c011805508860e2423f94b90c8e17ac32891ef02f6168c6a640238046020c02ac12929dd008e00b849b0156020c2f5802b004a031c264838118ba0b9c02a84e90045031e0c09569018d06062f5864d0936191c54f8a95141a168c15286190ed253bc6148a8f002622ac380945f26ae1e8402788a70b5a18fc71c40c7a61e3e7450b406988fe01a2055c083002e00ac01280aa81732cac7c08afe81571a3424d956f01560e2423f8264815717ac0db80c70bd606dc05c956f115e02ac0b2d56f02530ac445540ab8bd606dca2f87cd0fd602ac5778a2b08821b7c04485a308bd031e06380ab15fd031eab788ab1e9e3e0405ccb2b01570604047c42d0043365c6c484c11b0d005e041802b004a02ac00b8021152e2b744a089fd1432067430b837b15ad005e00b861b0d1a55bc59988ab115e20147a7888b03f607f43ce879b02b2033c38087532a0a161457884dd09d22cb42ce808f0dc21502055c0830c8e00ac01280ab0172122c258886310ca3d1c7a780c7264a081424584b110ca201490c8148818f059454f40b98c8e2b7455787fb2a26134456b40ab8d1a55bc45588b51e9e21b480f8b331f022c02041c02b004a020c05c80ab0a920db486480c70a920db40738493072a4aac076924c8157009401580830172031c1c584510926192401382590156194430a81290733188c6074259804e047422884930c9209644cd819d0c2a04a43118ba084b3114423f82588717009401580830172031c1ca838a84b30b4c2498f8111e223e447d8857107a1f3c1be93ff04b207ea1c5c49307150e56013837b23450e2e01386490ca24aac45580ed033320140fe80cf0b62060e3c28594818f2cf40138183160a0db407390c9004e066454d8b3d15ea009c1b686df08820e2c2218b2704aa374c6f880c725890e2e57a8b3d0dbe11fc76689af0f6e4b242058b26830711fc16982431f021c2406788f111f223ec41e87cf10c20bcc0fd822502b20e2c228818315350e2e38f83cd28822c9a0c1d5090b3a060a1bac25508560cce36f83e4865b05140a1809d01bd02ae455880511523d1c0fe81fb019e02aa165c149040902e61e482cb05de020c01580250936012423f84c91ffe189423c80b9065a0cca05cc0490c2a533405c80f50a963064617942f18690cce32494b90ca10cb62608c46863f4a841dd93f285970f24165418786de061a053c0a70e910c662ce8e2a860312eca1e4011802207ba165c02b004a0bbc1654199889e0662177c5b105de06cc2ad84dd020a037c2c042cb80920b2c5848a8f144a189c2d19509076e22ac4578b03100a3d3c44586dd011607ec3cd854102b21d4c26e8fda85970b2c54f8a35250e20141db88ab2b8a2ce2165c2a5141a3e0447d83b710c2105c51742a58486198406793230c81090e16981d6836319249558cf90ca23f3c0a44187815e027a0b2cf81151d052e073831a8107020c01581870c92124c2eb82430296280c01b81b0829700ac04181870bae090c2498649023a12c443188651e8e201441d82071e6203dc07c803727f207f40a5803102ca1fbc3f984ff0fbe085406dd3ff01b5090e08e8c0913d216c40ce82b30ff10676249864919f24aac328805d01ee22ac7a7819c846724d41d041ed8206164a0cecf81066d061e012802b0106175c59e8b2f091653ec914839d1609060e9918b3482ab16c493b4083804e01241cc402b804a006458589ab0106055408e819d05ce060c24087d51756061c5d886190055060e00c8025161619244d58083037e2eb424683b91e8e3cc4103805d03062ec4a77818503da22aa0c1c05d135606fc80c8bab2a1e060c43281ed900a14f20cec01916ee061c5d894ef11563d3c7c08bb4830f009400c8b0b0c92020c1db86310b8a2ebc7c386232089055600c8025161619244d5808314aa05545bb85490c3253bc45588af100a3d3c44587cd176a168ca8181fd03f61e743a987590eaa033c0ac87010e06161499f84dd175e1b7429d84f90e7a13bc467872082ab00640128b0b0c924a4494786230b360acc5d741299ade02c40ac866503dd02ae0ac830080571244324865119f24aac4558187100a0cdc06281fc8033020c05580250252192400c8233005503863e38f68805711440b8874d005622aca7786510c460f245e4402b88fe3d3c900879b08e21d4c30387f08033009404180ab025200642a494ef11523d1c98788af111622ac7a788050c32114423f80e1240207f43ce879b06d20e2406787010ea62d345df8a5726fa16145dc84dd005500660128083015604a4324845108fe06fc0aa8b83131e29142d18653115222ac7a3880524020e245bc849100320524103415583da188c3ca815500b6544c0ce8a5a83db194494888ab230a2982094c12903da2bec119c36d219107b658b8f8111f62184a7783188253289c228847f162e4c2457d85490c3253bc45588ad0f960384900836907122bb41658b0c8157009404181290c9206fc05589c1178e12340d8c3b91e8e3cc41038149100a203443288ab11fa0a94952414980ba1bc40fd40ab804a020c18f81290c9202ac30a86190c4605242418233091a4ed4102820702ee03b40b888290362111c38f81ed0486027426c41b183620dec5e441b18b8a05c42f685e517721d4c0d84233876e) (q (ReplayFast.packedGroup 6 0x33c991898b165a1c042ce8734815708e405581b30c320bbc5d341b384721dec05580190c3216c40d98bd117da407c43281f9019e409418140ab847202ac30c862306f60d1a1a6c1f70c890d1e1778ba0815724d405543038c320e62100c6190c460f2460740ab847200f43bd80ab0ae24fe40ac8619167a4a843118b38815700f400c85b1040202ac57d848b29ad02ae2ca8785019e02aa11cd0af0ef600f411c85712036191c1e48b3c84731dec01e8239071a00f490d86550b3a06cc1bd8b3484730064100cafd133a00aa0eec37f040104863b282530359043e21b873d248e1e4a028c051236215ea07dc3470672423499d403d894e07cc00c80fb1ece08440f586451fde0cac0a7834d02de4bec23e84bd021e17a40f88fe9007a1612087c0fb03e63fbc19a821125f6129c00c8f670c8a0d340a7847d097a12fc195816f2702009482c810f03d64bdc013864721c218540ee863b061a08e499d85910242166c7e488ad0c9d08e632380190b1a1e140d5863d0afe4dc434e822f0e0208e44808359147508e66e28239208d03ee0f98fff094e0cd40f980190c9a08440f586451fde00942e48485072a0dc43da839d204e166c393854d0b021ddc181819b213203ea1cec4a706e20ddc3da90271de21c9c7998568872b07cc3228211094e50442e885d30f6a0ddc76b8d7d07523c1a090c76502ee066c09085f926ae13d42e0909f0bcd03ee07d816f09ea525c2c04201883608021c6c43328310e2e226927e86b3186421086ee86a305c43a64015802a1cb4061835885af05c4a2a42d584561652080c0ed26b103f611580b983ea41b200cc2d5072e03f4012810101060064a7788ab116a3d3c436901f01723e0459940b9872e03f404194ef11563d3c001817101720e547c440b985aa0e5c001845108fe03f40418025020253bc4558f4f00320b4c90087ab01710b561cb80fd004a0404041801929de22ac45a8f4f10da1e743cd86910ea61d5416a901f16010b56080839701fa009404194ef11563d3c3ce8701100a07f40678019115e222c30c8957000605c4323847f08a23e241e88aff06fa11e424787c105aa0b5c584933f0b0a2c0c26e859d0dba14ec27c84fb0c8a21143554101872e03f40418619072e03f404186470ca222ac4028019092633e44548493072e000c0df81008683203c9e642e18c320d02137c43d25b1052647888fb1e8e1f3c0a44259900a040207ec0fd0006490c2df4149840a04067a382070432052200ec36508a60e24135944904e651a400e810105c21c4207ec0030d9a03f400185bf094a22ac7a7845308fe0d8c3cd92010f3a1d4c1c6870127520b8c11f801f04de09621a0c6490ca222ac90c81b081fb03f400183c90f2903f61a8834101fa08441c5839d072e000c0b8847f08a232fc1c486490ca222ac7a788a91e8e06fc1dc879b1f021d4c9d78631004e4c3c53b43b99492242c24881b0873b192432888ab1e9e0e5c00181bf122a1e6c0d8875309221fc42238a6e8717000c5168451071622ac90d85c2872b1d4c3cd4351868208441a883950c921944455800308a20e2a1cac211000605c41a0835108a20e549488647004e18c49f293ae872b0844001834106a211441c588ab0caa168c584438b9e9e1e6c3a987f086a30d4432492910c9219444558f4f072e000c0df899703621e6c24887531722111c3f84351960219845994341895216fa07ec00301fa11442df4129a25204a48834181871209cc1aa874681fb000c7b480fd0c2a084400181710c6218ec0f380270de60d043238651115222ac7a38f4f06a24c3c5b28f81168503f6001838904e6127430a838b08fe1edc1aa82b50e8e009c0f395d50e3e4fb43238d630c761d7c93680fd0af619444558f4f030246447fc8dd6871719343da934486ab07dc3394341a16a464403b81bd220e003473241dd83ba4382001c003072e005c32683411efe19a49ee4341872e005c32692cb00060e5c2ee8016863f191c3bd8026849b15ac2b986ed0d3a4c420e3c5bb204904a63698610818f129407e833b26b5000e00183970ef6005a055c7092a91026639487712abd000e00183971fbe005a001c397002e129432680c70c2a1e542e280ab09be1ed4ae1824d114e04a42608003017e52ca001c47f0b8a137c05584a5072e144418f93f309d21d7c07e955f0ee2068c04c867f1892314c6258c430b964bc40014129872e005c32680c70f2a0d543da40c78c9a1ed409480c7072e005c23f95c3038e13040b583410e5a454c6328c632182030ca484341894a1934396915318ca19f49ab88a70e264d1c31f80bf272a38e4a858ca8838f37bc7a08129072e005c326863f22a616b4988867d26ae1c4a094c397002e19343da95c307160d04260812918a23ffa094c4a50c9a18bc05f86f31ffe1cb48a9847b18923064a4a8d2725f203b461e81c702510e2e1cb801706ab570c1aa908087034fcc1e292a086ab12947ff872d22a611ec60f835286834fd41a0815686a32be47c08aea869f31c41a383c28563336c99a8f00854b0d541a886c31c11099623b846d2639072e6b981cb1961096623b838d01fa0d4a0c0cb6f1f022d120bdc34f28464dba094caa9141e209455040c7872e084400b40ab8b8a480a02ac6df0c32191c3b4842b0f26237c47088e9107e21347a788611b76) (ReplayFast.packedGroup 6 0xda4515805514450b860e7830300920b84013431f839e01240138a3505c3124c19082e086331864a6d430385ba45f416e802505ff07cc7ff81b285bb000417f82dd00562b14555824d00b60bbc50942ff800200645498a8f153e0c849848a9b05de283216ec0010032192424982dd155a2b340a48f8085bb000416e8ab713fa0c8450882ef15650b7624982d305aa1c247c088f111f223ec42b883d0f9e0bcc1cf81fa85ab0c843ad8ae726d20bbc51042a78d1a28a2148c6c9082506d603581b48517199c20e83b481cb03943e1425981720b52126c3211581092e00b802515250926067859b028d08be12c886484032f8ca878bda83f31d4c9d441ef816e1db20e7c00100bb16c40738d51017216040ee822b09ea0bf402e41b1869a0bfa0c0c447030105ee140822e82ab11fc3db40158012005209cc17b24dd049630a853281cb04140aa40dd80562eca001c1bf0005005e1cb801681070e5c04140b781ba0b7201ec4a5027100461ae81ce801f11dc15340018002170c008800f00320edc1908b88806b13a40fd81fd02b2033c01a94fd267d004600085c3001e006431988ab1e9e470431988a91e8e0064007803d00224c3c4558f4f100a185c000859d2a2207f47cb8701019e0a2c5c2872d0b0a0b8c14884f3022100461908afc80030004007801900220f2405b8b8906422e8205bc3c9001e02dc5d380b7001e006431988ab1e9e470205bc019079202dc324800f0b3a194c4558f4f01ca3e5c5c540e5816e19242ce865311563d3c40285b1189e0394832955081cb185c18c40b7807a003c00c8afd07920c8458240358c764cfca3b85c70ec5003e01a800f0c4a4c8c01380cf01ca07f201ac00f00020046058863b0b7600d4812836f08aa00443b5405b8c92016a01ac5bb09d20932007c00f0c92006401a8125016e016c1009290816f02dc5334125801e00d43248019024a07e431187c91f2d04fe1e481a0816f0c842e140358002003c324803506de115405780b70b36051c0a280cf01da07f440188051e8e22ac101865102ee4f4205bc6490ca622ac40281fb03fa056406781e7016e04fa028cfb5236a557a01ac01900a200d45b78be9044e1d6c7cb832111ee303c425901924922fe201ac0510de600640d8803503de0c841c641ef844e1b8c6e44035a16246f401a41b1801e000432481bf0032275431181b10ca2124c455802b100a3d3c1b3831f03fa398c3ce40518de6003c32481bf00a207bc7c088fb10c2194418182270dbe37220f7c019264101463248f810ef607bc0a44035a14609241258d1f006a0144004866b20e10e361e48b7286070f24744400f876e003c01e8303146a2ce42cf86810c2e170a181c00f007a0e340c6d309145d003e1bd803d0002003c00c8b23093606341b78455098611bc1908fff1679063659c8b2315f2362c379822726423722007c37b000206341b78455015e0c0c16782c50d921bac34e800e86b320140fe430380020634057845500320c0c0f8816f0796094435186f4860700f400c863106062c741908b34860718541ac418d800200f400c86f3031a0c0c1c6c62306b10c0e58e830315e50d662ce865c831b006492a824904960034004818c845708ac19643478b62108a181c6df06050c7e1b3831e80ef01dc809431f82161eea181c2271f7e3aaa145c019148e536c01540fd81fa498a11cc6f30515081e9848b2283f329b43fd8a6683df124c0154011816200446b740fd88da042c8ee40d98d4a1d8a055c4a106e1021e21b83ac80bb03343a4814080030174000803d010e2e7c599864901a629fc947859b0b3e0acc602408780ba0004076864d010e192407e80ab01b2292a055c8252a261fec2cd80aa810f00f4000805d01da2c044128f81145a23ec04381f910c21a2c59641dd8b6208aa043c5b102060414115808709d218ec2e485e283670c8401341698c7607ba02ec05d0c9200040768f4c80bb03f401e805d03ba289202ec0fd007a00640b4805d145105a602e81b2821f06540b440fd8002034e2d880fc81570acc53c4001800200f432680ab01a62c045258b9f01b327f49658b7a81a7000405582070c92034c948805b251e167c6028c710f29034e324801914fe2994069837714b2124c16980d90b3616742c98a790a06068430c863b1bdd03663298ded115222ac45685ad10ae20143e58a7903f6165c1cd83a32875034e48a81bf0e5a12948a985950b321b442cd85ad09ee194c53c88ab115e22b4402888b0f9a1f2c0fe81fb0b2e0f2406980d902ba1b74287810f0a7e014c2664207800200f40558b33145a081c02d4001800202ac01e801900ba07760ee82078c8e170a0eec3f71612168c00c8afd071a194a02ec3f710164db479e848908662c8c58c802b00b6527418f40018156000452981dd2a2a166c2ce82b3149900060df80ab03ba08e424686492a2a42bc9fc84b10b36058c0ae886310ca16547a388050e5a3cc410381fd2692017406987a10432004c00080070be21c947564239803224d453641dd815600f400c8a29036710cc25983c910d61d3c0d0419989120772055c199015616c4177859504721fe20ccc1b30c9219440cc88aa847302c4274863b268e4044abd41b3815600f40d981f985de46ba0d9c03d01562ccc2d882ef0b2a2cbc38a921b115622bc40287cd03fa))))) (q (q (q (ReplayFast.packedGroup 6 0x54e00081528a9f00049d0454d800243e22a5c0011a5d152600088308a7f000464a453380024dd2282c0012771140e00085a489f700045fd44f980022a7227bc001134113be0008ab489db000449144e5800229d226fc00114bd13760008b8089b3000458a44d780022b0a269c001137113460008a08899f000454544cd800229f2264c001177912160008bd888f700045fb447780022fca239c0011749119e0008c0c88bf0004603444d8002304a214c001166d108e0008b28883b0004590441b80022cc220bc001167d104e0008a328823000456d440b8002300a200c00118150fde00089cc87e700045c643e5800229aa1e5c00115950f160008bea878700045f043bf80022fba1dec00112990eee0008ae48773000456943b580022ba21d4c00115c10e860008a50873b00045cb439b80022c1a1ccc00117390e560008ba887270004553438d80022dc21c5c00116b50e0e0008b5486ab00045a4434d80022bda197c00116c50c860008b68863f00045ba431980022902181c00116d90bfe0008a1e85c700045e742e180022f4a16ec00117890b560008bfe8567000460842ab80022a0a153c00117cd0a560008bca84ff00045d1427580020d145f7426180022fbc31c800124ea2fba100c00117c62fbc1008261159908060e7800117c62fbc1008261887e4ecc13092a4849b0c14432420197c629b42468acd10162e3c1268b5d0402228c5da905320322fb2100c00117c62fbc5ed8201093e0986432830517d909360008bef025b34cca03410d821a04b20e5c1cb1c1d083e086820e849710e43724247859a1bca11ac06f0a1d08be073904c843b0b4ca5442078c960e820e7c00123f2018ca0741c381621bca0d9d0e10ed2227a0cec4a11849063e24692a50b6608bc4314175894a1cb4061929e82cb000464d8b6c824b1f8c09281650e1a14ac79041658a6e3c720afc0010fb1046e000821b17c210dc5b440a3800229ac2198a7c81331274135838b08e60982012c7b50049020e00080a280cb192c963405b80020efa024c61d287500de000876f172d00ae000818e804b00040a98a7c8047008c08c84d6804712047eb9000803307dc08d40178e5a1294a13400f890608dc97a81c28007120c223835503020e2438f82730e6d0006000800f0b7d000601180250056012400081cf002e000c125901f10d62184ab782ef163d000e011802b009200040e78017006e19240e7811d091624ec56694fb074100060248023004a00040018019145208d459140198002000c02480230056009403282a68003008c015804900021c2c12540018046012401580010a9253bc13f802a8003192400c80012ba62852024c02300560094007864d0092073c00b8b1b158e189c346950717be0bec5ea4049804600ac012800f0092000c5f18b1b08222992024c00f0c9a01243da8c5d0c3253bc72088ab20ca554a024c023001e020c2a48001158d008ea52802300920af4007832100ab0bbc56c4049839e008e0d9804904220124007877b0002008c02a89a70eb64da45064055a8e22862024c2dd066a0bfc16e402380022a3c00089a7155d003e011877b001d005624d80550e5209d2007c015004601241af848122a61cb47db8c47001e087200ac09900320054011815f0e5a05940ce85a300b62bf43248db30c4e30a445595070e0220145c282e303fa0a540ba405b80b6081a0cec019164609345c7416582be00645368a290d0a291a0afc00100322ab450a8acd00b62a4a00ac015013308440114015a94a0052040c3630892492c9184015804600440408015153e28349848a8e802b02040af839700460c84013809922a61cb400a876507860674a4e8419209e008c24d927302c906760ce805b1562188ca55419da99a52aa0b2c0230936116c05f9107098608247f3805b141d057e16a8ab68103008c008800080ab0b6c1af84810d06311c2fd401185b60d7c240849b0f7a454c3968fb71bd600446748c471c75008e01181bf002e01541558025005604740b2808105de2c7c4e48627033902060b282ef17d9015604081f30706015404040f39fde16b41f9839281030aac0158023037e005c15384011646189c2d186610caa2bf445785490f9a191c76580810c4e168c32a88ab100a2574614950303f607f438387030eaa057c0ad80d1048d020604080f30a090a9e5148a6d054e1a143ed42aba94a008a126c64908cd008e011917d06060124013802300ab0c84012402380aa0c0c011802b0556012412642ab86060db4623802b1ffe0932011c055002e0c0c011811d0a920aac4fe832115250aae54f854b1f3a166c2cf881105562b8a011c2e100aa005c18180230a920db462382b31ffe2b22159cf9711f621841598fff15350ace32486530b3616747ff82b315bd008e1908a931276008a170c055002e0c0c5668a2106da311c1908fff15cd015618180550056073c0d9c0490365015602a81cf06060124013864706320b842d18653185222ac3818707100a3d3c0fe81fb0f36035406881590ea60c8419786470ca622bc3e688a91d961d5418f432f92ba48647c4848f12c10c7e1e384e510ba1fdc19742e189020c84a778b23115222ac228821f109a48041b4837d07122be45958769099d01560e783030092009c18f82e1064228a4228848129de22ac900821f0712) (ReplayFast.packedGroup 6 0x26c2188f768137080404d80fb81f629fa063c6292995026e0dc8a35099e396c3b292711442126c3d984cb08fe47840348f73098e29dc521841902fa06044088813100a21448e2809b03f60bac92c81b726ae56040ac8a6105e6031a0dcc4cf1cb61d943d984cb0e2a49c4510847f265203bc8ed817700d23dcc0768a6114ee290c12a94470cc5060698781a1099e1ecc9388a2102fa10b40dc809b0b8a18b43b08a850bca18a40ac95d881f712344d384b110ca20144318f47125603ec2588865060a133a07dc1a100ef4c949d9864b059501861d78fb280af0abc15240099c1652dc70240058a7e015c00281810672125c1af8367001201840a984bf05ee01dc27780fb07e60e5467b88e12032009c19fc3f3086e1d6c7cb804911f609fc19dc7cf006903ee1f9839d01f60e6c67b8811261e170a07dc1f30226416400680fa8673020c00242f781060bdc984820085ef01840048fae853b4c241da42638422107203bc06100120d7c0418077261252941f94077837e15a403b418180ae0d7c29f8355063e4c24002416f83ea1e9c20385d480ef020c2ad8dbe800b14fc02b800506ce0d7c1d08319099e0184004816f097e0604927844107ca01dc17f4181863210ac272416f80c2125c92e802a800b0d9c1af83a1063200141f2924f099d00160c0847f06ce0c640b78005099e018400483d30ea61b7c3cc88f70ec21f2c06395650f1d06062a6816f86ce0d7c120407783021c7a030c36706be13040a984cf07421c241b384c102a60c6426784970dbe391c315869d1c9500261b3835f092e01dc2608153099e0c64120800502de495435492611972002419c833b00c105be1d0816f063101de1af8077264109061d08709099d01de1b38083099e0d7c1d0831900ee05be6b182250e121e7447c883d0f9a0bdc06785870b361cfc37085ad055501de041835f075e1aa41208e0906ce1c0414e821124c200248cd8319082600143ce806104c623c4076833f09ca3d1c9ac81a1069e465c8c84061892e09041d78e0906b6098c883405780ee015c8be84d880af01dc170836d09ba1c2429f83831f0223e43e680610e2a015a030c07705c20db426e80611f0223e441e88f70f9623c442684b902de14fc1c18709000a018c23f854709920e2465b923b05a21d4c3f38225227215360ac93828a8f1b7c384800508fe124421587b10eca1e3c41587530c2a48ec1be83ef02ee05f47ae84d680c305bc03b806100c505be03b82e106da1374384853f0706130436f8f8111f21f3439c87151c96391c34e88ef0f5101de26f815309be020c29f84c10b02153426e80dd00ee0e0c21b82e10dbe05bc31d859f03e105be1c186f3086e38120b4cf510f3901de29f84c10b0205bc06e853f070610dc29f84c10b02137c1c185a31942023414a863b02d201dc85a91911842151a03bd4bd00ee25c22d1c4c10a7e153426e859f85c20e0c2cf86df1c0a1b6c379459f9ca653c22c0c4df0706135c044808301ba058421a854f9ace32849fd94828a9b137c04193690eb6037229fc36306d20dbc1a282e109ba1c249c284de886716bc93a841fa0ca15fa1d7c66b1ed900660f9801885e730e460c81c11879086e379857b18a5072e3ad841f06fe0ebc423884d24fa26b2083c2d324c9028e29f809900a6104420c84330796028c277854d020e13e449a83b4820f0ed405184ef0e123e04a7d938311f2118c2458159107a0bcc26b8225020e44e438840a386d6039c301409980a602642cf8410813300940e5854f0b4a1dd40138099010613b42678413087a192c2c680a30466137a051d449000624d41d04099804e00940e580a30436168c0a9848d0c96574c2c084b110c63d1c992820501da05dc04c45a5a2a6153c01281cb0942106400085a5056a020c7e38027082605dc49e45a580b6028a2d1c4330839153e7b381cb8a9e072c2a78427010613922cfc2ff0866020c1e54581886603720e5c0830999014e0df854d087e10e41e1853f0832020c2c0859f0f6a408c22f86212046117c20d817f01060a040df8d971c8218fc28880b3039632c42ed90951c3a014c61b459f887e10e41e18083066a160621f84cc8ac30e4c0bf834c88e311ec92482a684531ed40b3420d885611da0f7c36d0ac105e616e825508ed05b61c6834d065e127c19041678de615ec7234109988e08a205bc10901ce16c40a380b70172029a084c0e70b6202dc031810902da059c05381ef028104260bc836d06d616c408483211aa21c0400294f3045104261b08109041a10641dfcd510e020efa106c1790b62164c031848301ce02dc082813303e2354418483cd041a4e221dfc001245505e60bc8197861235420bcc19701ce16c41df81790b010efe099859482f3039c1b681971bd6018c24185b1016e050408287470f6a1ebc3d4847102f20f520cbc06301ce16c405b858f032e0502142c5b10b25065e058809d014e065c8cf427b813a02bc13d42759ba6327ca628285114e1a8c6de4201840209d45f142618eca396a100c261159a080459190e102ee167c4338801077e0cd453643bf887e0efc7af85b917d1167e13091f71599080613a8200800300049d5421b8002086a2cec0010f71165e000878880c7000403141e38002078a2c6c0012bb515ee00095388ad30004662455b8002337a2abc00118c1)) (q (ReplayFast.packedGroup 6 0x5416a849b00a6026c0e28fa104020dfc7cb875b0842484447b815910961f2c9248087044a02bc158872f059d014e24d801505aa04747d0820106fe3e5c3ad88f711f623f442587cf2492014c112802725ee105c248928703fa217c1ca80cf05a24492029c49b1f4208047cb88f1109a005416a80530156123c17040ab802a0b543b4837f0eb6108490888e307de056430a931280a7005416a8769210208041bf875b08423dac90888e3082e056430a861d03e20acc05681128097017410f403f816e0e5200fc7750155005601f8417002a1004246804b29ae080200ac04b04020054031803f082e03041708493003e3e5c1da88f1021e40647a3844d264a03b42d8832c802b026c00a801f076a00fc20b804b04023e5c4788f4720324f342264015809608041708f970eb623ec9b487cf072a07f40678014807f3d9c1da801f1ece0ed401f82e100960804200848b29d100fe7b3803f23ae026a01fc3b500b60abc04d929b007d012e02980830136055c1da8f67082e0ad4226864b0096100424683970f6a063c0a4843d0f360c7c3a993a9047e0322025c38902ae0abc23f82e1003e0ed488e8f67056a0dbc20b844d092648044089325261a03b40bb85b125a6318a01fc1bf089a055c041820102c200fc025836106da05fc870841686db055c6c4436181060f9a025c439040100fe01f8361010608040ab843901160acc041820102c213c46b3804b008a37f46df8d0301ae30fa01fc083040210e4041820102c206fc22681571ace328401f90ad1b1205fca8b841686c3020c1008161023a06fc0ab8281086a02242a7415782ae1004225801f0769055e0ab809b038f054c25487b4815712a405541578952055c0e381cf0769071e0e38417083212a47a482fb0899055e0e384170952111c3da83b52766055a0e3d0e1095203ee202939080a7007c200805b0f6a014c07d84171e92055e811844c803f529410080831e82110c04d836f063e05542208e050af6007c20b87d7038d007e041809b055e0b84221838908fe480440888db089a055c3ba93f50b8a1054367907d0e46206c00f435b88920c8c002835a86874b247db433985861bca158c4552b710abe1a180c081fb1b7c21b878e81830d9c07e80c101fa454c903836706c24eec201875d055e0ac468f83390c1103f68a983670f4203f4201955481fb454c1b387a101f90b2e16583f286d70dac21c843707250dae1c5844107950d86224836706b748c492580c0869f52dc6fb433986f646da158c2b12362324a184c3cb076a493c27742fd8e1237c47fb8df2817b430405e42f7808e432a043c31f0ab6021a179c2270f150baea5284f885971c2410042af86aa0e4c1c59117063d0a9602e8372850b1aec8af4277889e0f32130c75b054d092e10884de840f16ec33d41cd888a48ca0e4c75b1e05071602e8fa483830cbc1c5859d0fa63e5a0ddcff911021ec20cbd24f070505ce310817282cb024c207414189421c6a02ec16500b9025e12584eb11b23382038c6010a8a4b4202ec141066a01741b5836106da1ed40518e0f032e01c41fe916506e101c61b6836b0f6a025c0318071023a059c4e98de50a1214442da82451c8e38d474c81ba812f01c41b5836106da047409e8133012e1ed40b38e351bca14442a981bb8a0638a20a0c3350282065c0b2c36b00ba039c0388817219a0bf40b2881709ea205c21781f520c905962d881330aba010c81a80bc8283039c0388141102e4334620906482830dac073807100ba0db40318d5106124a142ed85d909c101c6038813d0cb601c429c836d06c2065c0a0816505b9065e1b6836b06c20c840b2c0010e5505061b6807102ca106c1b6814105de117c46d86b310210596038814106c210ec1df4141826601741b5836106da0b9c08e83bd0822135c0a08c71077614e410384f882830e4c1da8133026e04f41d486e102821ed472341418b2a54ec834858680e301741b0836d00e249d4208877f09ad01c685d836b00e21bcc1b6836106d605040ac83350376070403881970782059464d827722ca447c1fe87b083770c8400093f882cb0cd40e0814106da0d841b5805d00e2065c1e0841902b206ec610850b193605941c68321069a187c3258561288506ee0828284832f1bcc02987b50af63c3a0a0c141037607040cb848300ba0dac1b681c50ec21d7c22e840501fd07161ea838908b9070685d8062828307240a081c1039a363a0a0cca9038a3262038c05d06da09841b580e701461ed42da81411c1e1174ab6858f00e109862da865a849713ac125852b0a2633aa125cce70a3e3c62111c53305ba124c20d41b98bd215ac8078572833745f404d4181860a009a086c4172b46105c2448571165618b431b84171fbe195c8a9872d0b221dcc94092da81f70cd404dc09b0e0206e204dc0fb14fe026c53b8427091248aa04dc09b146a03ec870817720b229fc267819b253628840d0843f0c4206043ad82012bb205642dc8a8503721c043ce9549245623dc067848b100229840ea80c7021a01fc52184f528b906e604d8a35099e07cc2194181813628d4870819b144203ec53f843f256503ee26787b32b7e133a04dc09b1442133c1c880fa813706040d0817f013618841254181837229dc0be8491030229fc04d84cf04c2088a0dcc18114fe133c3d990228303) (q (ReplayFast.packedGroup 6 0x4c3c0d084bb18ce3ffa04ac09b012a0c6436f8005016a0bf41d040b589be0f6415440958096104c26f809505fe570ca5283e4812b137c2488455012a02d41f2837f08421d6c7cb88f111ee23ec42b884b0f9e0eb40fe8225019e0ba42a183a0816b137c25183a11f0223c47a3930f027d02ae26f800523bd025600a848108fe12fc1d083e50e1210843ad94d28097012c04a80992739025602580950156117418c84e50132133405a88631df606843b4905901da4ddc12540b5899a526427240ab812a02ac22988228157012c04a84591df6133427283e52a1e218c42681b30341025602580fb21c1021e23f86b88097084426f80ab010e0bfc00a90e102ee0254221844f09ca0c6436f81730095025682c90e1015611fc04382ff03e602d499d8765019213941508cb7034a0684310809504ca1d4c47184410fea0c62064c08709320f64a7a8dca818f005417380c8816b11fc24c84c320b203b426f801503e61c5405a84e5270210b424780c7074203261b4831904aa0cca063c8f31f0102d623f84c70f4232dc307945f019502ae04382ff07ca058421c8f970eb64844478922308ca118441f90e120b213940d780ed0232068426f862111c61d94a29933a810f43840bb8f6709ca4bdc0d080150932021c1f2847f08a24d4c0028323091e4e0405582e700520dd418c40ab864607cc1d0814f05a64f8c7c040878ed20dfc2108f970eb623c447b88e3109a212c3e5861d07de0fc4a7b80fd0f1e0aac2478253044a0c6436b80b5000a0b2201bc0370909014e264842101b9012ea7a81a0807f3f0c2f7402b872e00aa00ac03f076a52941008053007e0ed400a82d5085a012c01f83b5002a0b540bb817d2652105a025c0830136005416a804b082e126407791d70c0e49bc170831f04aa37544a98dd28097020c04d8087089a126c05587650f5a11fc303831f018e20147a7804b019207f43ce84c1072a033c380958f1bfd031e2e2803f076a1ffc06383b105650326041809b00ba126c303831f08fe005416a8f4f18da3ea43cd824505c212ec3bc88a70ead02ae01f83b50106026c055862906f60aca055c083013600fc1da801505aa124423f88e32bb21d4c0ac80ab100a3d3c0fe879d019e1c04064804b01f20f54ac7849b08fe017462393d3048a068c00940f98e02033c00a82d509220df499b87c105da0e52025c08301363d3c3ce880503fa005416a849124020df43e082ed00960e52064c08301363d3c3ce8701100a07f4067801505aa124423f844f266248041ca837d241502ae23f803f076a005416a87ff109e23840ea83ef07e21e4c1be828d07a2113c18f4087807e00542f58087036e0082043c0830335014e01f83b5002a0b542008425273a0804029844d0106026c200801505aa00fc1da84250912021c3da950f245648b48b088650e021d4c06785c5100a4cc40fd839502b20bb43e0837d058e31e46fd4087802a00fc22e40538802005416a85eb093e1ed420b81f32572440c365874a807f00fc04d805301060802029c3c9089a005416a8769007e0dfc04d805308321d6c7cb805b11e223dc22a884d10961f2c18f8f6b075a1e3c20b8287277a438201fc01505aa0324100837f00c6021c055803f03be105c252849106a60b4495b403f85c200fc00a82d50192087410040c98156014c00a82d508a611443da831f01f2032417040f9802a0b5402984510802122420c80ab010e114c9158701245a1d643aa831f0f6a134419180f9072a1c143cf857b0de63ca4762825b09f903e600a82d500a611442008489083212b43478864810f1cb4170871500a6005416a80870eca1e8407c820108a6114418f8255054a1f1207cc01505aa014c20c875b01f21154200803f091e04d482440f9872e018c029801505aa0c7c22b828b049e0e52043c087002a0b5417080530f6a115422882010eb60dfc2478419016e0e542ad8106810f1eb424d82e10156014c00a82d5010e0804229831f019309541528eb8810f021c20040ab80a6005416a80ab1fba4e0420b80c908aa100424f844d0e76005416a80530192114c100845502421002064c0ab00a600548b2921d0192113425b829e8193032420080ab002a4e0420b849f05a9032600a84bb0157005402980ab05aa475c20b849104a6106408980f90eca4b2c228820106fe0fb4064884e8227005402982d5094a094c2298455040210043da87ad0eca06b207cd415226244a425287ad1bae184c3da84bd069611442fb40aba3ae105c129844d0156014c20c801505aa1da424f83f10802213c22880c99e9e3e5c10040ab802a0b540bb818b2b92105a029c05305c202ac3bd809a80a702ac04d8335082e02ac04d8053019201741ca801505aa100403181bf084e0b4c00a82d509120e5c26884ab10c6219442b9387100a0e1407c853c8193014c055809b00c600541b3836f05ae005416a8053000a02ac04d836f287a0c7a055c05300b6001400a82d501560e5416980c9082e03d46ef8803250d0326029805b000a0e541698153002a0b542478323097e12e40f9814f21c2416423e819301da035c1be917b10ae1c5441c88f126760bc43cd9461044a07e2055c05b00a6001400a82d506d20c7c215801505aa0c7c12a83231baa4f2c19e80f5082d014e0298401002a4e7c16a4087802a0b540cc803e80a7) (ReplayFast.packedGroup 6 0x5640e68af30de6507a03ec07d01322fc40528b25012a2b445fc80c717ea53547a4957d126a204421d8bd717262d7c02e823718d9031e23d926b00f9029619a807d80fa2fc404cc34508f501f623d8099091a3dc403e8b24813311ec93a8639095241542578865100a2b4453894d726da48b48b0922b03f62f5c5c98753019e1c040ac950516be02fc22e93a4812b47e423d4093a61e10a2029c00500ba0b7426e8015066a24d426c403f80520af416e4029802a00fc26b800909ba0e5c0148053000a1d6c0cb8455012500fe01484c90eb600fa014c015294a135c1cb80050012112c01484dd05e60e0a049c2e700831c24a694029802a002426e870900524e140154029802a126c00484dd1f0223c4426917d0c0e136406e875b005213240298f6b24460b8c0ac8631056100a60878186804700a402080350096024c0f994a500460372049c1f30046135a025c2eb0839010600a80091ece005a014c005005200d42409231008200f60028015071600f406e4041800a0054a5284d7072600f6020941e806b0fcca5284ee805300140a98015023a002422583f309ba3e5c47888f720323d1c3e580270c960cfc01e8354802f4c241cd4009812600d40148095016e012c0048017002a0a0436f8df1296e417200bc2810132037416d80168133121424d8281064609541938dd280130a04015800509820d7c004841d07661212004c015050210dc36f8008812700d40148095016e112c1fd809327ea009c04c80a5000902b69a3830f264502960158281014a1b5c37994b7015a10dc004c75b001102b620e93cd102220140fd8159267d029601580a5086e10749e688111bd620147a781fd0f3a0504067870129750296a788014813300ac00a8099014a02ae36f84371d9902960158281083a037407a86df279a356440893c3100a31b490a81fd0d5e033c2c24099850252dc37c841d01ba4f344088f4f18da1e7435794bf2a9d024e02580950052112c3d0801505020b9c00980930dae1bcc82d94b70d461a8404c87830efa38f46e68567051e32b204cc0091b7e0f7c6fe409380261b7c7028c530f061df471b90371c8501061af84812982029434e8342806b3d9c01a835f009613040148281067a1264104832b015a010411c4035893200a4140804b09021b9c261905907fe04e40644029816e00a40088099005200d42b1834c806b024c00a80b7005602540558027016a192c269875b1f2e4f5447888f711f223ec0b1815d1e8e22243e587cd0f9e07f401a80d1052a1b742d0861d0f1a032c10180f1023e13fc0638540819716840c485f309fe14ec063c8711fb2139a055d0190131024e04c844b0052126c04a80b70056120420e838b01ba03d41b4849301264c9480c8026812720444028f4f18da07f43ce823b019e1c0418e82d105be024c13640998052005404a80b7005612040df809906d20f2401380c701560fdc20e80dd01ea4c3c248864b03161da440888151026052487d8805108621443ce879b03fa50741fa87070eaa0354068825f078e09740a68858818f108c24284c9016b0d047cb40ab8eb610841bf8f9711e223dc47d884b0f9e0eb40fe8225019e0c5c16888570f22124426c409987160d341978d910b8500a6025849b012a02dc97b80291ece4164870802707160cbc0dd81770ed2108400981c10f42123c7db8382812b02dc034c0830055012e0a980b7005702540258049005601a47b984df09361eb43b284e506320c9c21582551d86254c3e2404b812a00ac23f8049064602aa015c04b009202540158069082613941f280b501320bfa05ac1610936072a04cc4e50b8a18c424d87ad07ca1d6c210922302b231a2034c02b0092408a015c1a1012a012c209802b07ca01a4272930f102220147a7879d0e0207f40678015048202d434184de80570254024802a80d302540248068812b01240258413099a026404a81a1091a383c7a4849f05fe139422394d707c9025647580498f6a012c04a84e50092137c00280cb07ca031ca4e81a08197012400280951e821392063c4130c96104c00a8397294a1d6c7cb82ff11e2112c7a3803d063210dc36f800880930254272804b082613b424980c707ca0054a52875b1f2e0bfc9ea88f111ee23e447d901902c605747a387cb107a1f3c0d081fd261a4c940c480f709fe1f7406582ab00920e9406d40cb867623ea063c09b012a139402584130712110c23f92011022124c24a80c702b205c49c182ff0e021c2426188db268e0e841b481a104363ffa063c389088611fc9008811072e3e249f687530ebe1e6c0d593f50342192c8dd8148812b012c209809506460f6424d80cb07ca3644a5284210eb63e5c0d082ff11e223dc47d85c50c621e4442587cf02560b44169924903fa0e8411280cf09020c5c26080c68197012c209809b0936032c401880d1e8e23f49878f8103420e841db8fff28be086a065c04b082602540fd815903fa033c23f809b092202d447b88f911fa20cc41e80cb01de0e8416993ff10be08941be827681df113c1b486028197126c19183d9063212ec21586df04aa0a5c14c822500fe03241e98ebd0ec2229a064c49b098209d205ac1fb02b207f4067847f1f021e6c3ce83a10ea61c04a828585063213a421586df04aa1bcc05a8815106a0a5c1129300816b0c6412a832307b2)))) (q (q (ReplayFast.packedGroup 6 0x130400783f30dbe00e46b28df107560d3a007c00f005500e636f841900fe35d46cd8e750536562437980bd106a395c2af85551b8a239c1f48e6f1ce21e3c34b8039228d00de0b284770012114401b8d1f1a8a36f20b2c4a9005604a60418456813b07940ed809d08ae1064190832f09121634ae581e102da17147c2922c813b11441c5809d00560024a388354813b11441c5875b00c6027400483550b3a0cbc0ed81e50f3623c442690e1069a12447b58857071a0b441698129093648e401440038a5e000a0b1c531000505762968002811b023400141578c52000a0a6c5a10005052e2958002829314a400141418a6a000a09fc61d000504e62928002826b148c001412d8a42000a095c51f0005049628e80028247146c00141218a32000a08fc5170005046628a80028227144c00141098a6e000a083c6dd000503f6250816481f712a40e7400b801605d207cc20f292503c6097878680bf017c14240ef80ba052a06dc5b10455035602e810881a3149c00140cb864a005201fc03f01b9031e6848f80818b0dcc02e8378818332ac71681231a75018606082e700c1030617387bf1a4102f62b283388117022c001406b80d602f200fc01f1be101ee03d83a68133157c04c40ad824a15cc00140959c0a025476440a58ace0ce204cc2bb0de5025e04e907e812b1ccc7684089800616ac70e403d8c42074a008c0a50132004404a8083007a124c20e8089012d00f604180dd06b600f2052c0990022020c2428491091e10747f880dc8133020c03b40118106004403b8089812a020c0df811d06d2054c1c584c10112110465080ad017d00460418011083a025e17c8083002a4c241f981f3037e1fa446b94f5078a188407980030c7e022c2d083f90dba521c66780ed1de61c548c985988023020c00a801126120fca008c08303fe025408e8097101220343f588fd0f3a1c0404c801101b9026600a80f507f24d1c0014097810604740df809503fa033c99180030116025c4788f4723760f147ff8c4718320da405f4097802a020c0fe80cf2646000c2d0808b012a1e743cd87010ea6161434184f301ba4794149864b090a1d441e285a70221025604183c3012a122c246826301b9025604183c3002a06fc08e84b110c621a47a387eb012a1074a6a83c50c4a3ffc0018c4701160fe42628c1901ea035c05f80dd06ba0fca04ac083078612c417c886480fb15b404b80028093020c004804900ef003c1f94049886e020c007835500120daa007d3090029000e001800f081616bc93a8c050c722b5ca528bdd0092203447e879b1f021e743a98b990e02120c21990cd29ba11e41ea8307188d0126001800f081616bc0fe81fb019e056440b85830bb2419423c846f188e310463c8b668063173c2bf401f9bda1ccc6fa400f801e1eccadf800f803e0ea401882ab066a10a4024807d0922003c40891bb0189003e00f83a900620aaca5282a7002a20147a781fd1f021e74067827f0e024cc402e800e809300c415583350852030414a8493003e0ea4a5282a708fe110c1c49201102246ec233877527ea183c83e881b035500c600f83a9023a52940f1401f8722007c0188153055500c600f91cb02cd007e03b87b325ee007c03e801500620cd423387091f02012447888f901ae213441e924105ea0014231846526a6438415381770f4501de00f807d0f660054214803109221c247c093092a9223c447b82ab1096126c03b84512486181c14a8301060501de03e82a704c211c41bf8d3c8063002413f401f8f66002413f80151f024c243848f6711e223e41559383085220f41578159052a124c16993ff10ae08941cf8087054d003e2bd87408007003c001801f0062452c55f4031a27a007a007c3cf003d001e258886304320af443288051e8e01da001c007091a000c405877b0006001c49a809a800f000c1088b39001e007ca7d84890b7a01f400391fd012a2a62007c0030422063459c40038422000c0638b028007129416d82110006032c241803115e60d740078c4726b500c6096801e8007007c25280a5023a084424680d1004e000ca6188631e8e4c3c01894d717d1000e24693d7276a12348dd9325261e03b403e80990006084c55240d1803e527403e824d2a1d029610880a510ca0344a618a2e81a3084406392351605031e13e801e814b1a6400f4093888a0f8200fc4a9003e016c155401f866a10a42468015003e02dca7d827e803f0ea419a8429014a007c19a83a900fa0a0c4318f47012603161778466814b4ecc2334099813248d4034409984fa01f47bf8643093a4f5c00182db0db210a454c843b095e21941828f8700620432003c07d066a00c41ec80a5013224d40034099926a2e82018c07d014a02642548031039e01742239403018a2f2410f8f6e818b0174a1685b701da54da018c07d05ce029401380078c961234a1684b127f248a490b886310ca1c0c7a38219100a08140fe8189030a03140188007066e1354280905305b215d43e088590e860e8c1c340a5814a026406380cb857a2c72063c4470712120c9008865203e12c45888487280605bc00140a581322c0c05280c7133a2c42063cb03261228bc00e826f15e5029604c84a92612073c517409984fa44f454c409587ba2c0c04a8865203e4c1c588866f15e502561ee8b0300ba20148f581fb163a) (q (ReplayFast.packedGroup 6 0xc76e8eef0296333a00dc06b0036385c0898e22803705240928e1080030074000809d001e02dc07d877b00350076012801d039e000200ec00f000212840189235003a0e6419080150f6a1c24933948d1e0900c6000800f016e006a000d2cb00d200c401e800109f2269c1e54001806201a401e800105f653a420e93b3078900f620d82fb012d00c642980310056029c00890e12536201c0bb8027100200f2053c1fb00620584008409788220b741e1929d08bd01a604a8068803716c404b80a70036040c19640a78e8e03440ca819f014e051a068c4470712079c3e880af08d21032066c1ef0055032e1cd800501a2005202bc39b00ae032c066405787361c240e4839b0e121d4c3cc88f9107a035c067924100ad035e1cd80cd8e12035c69240cb819a1154065405789b20014066839701b23b3c210842300ae072206cc7090735015e356849704d61d1494182c50d3e03c402b40cd87360e5c1a690b1247d032e041804a812b003ca074093866a06fc2ab800f275901f67708eed0242336a035ce1f1c26047c71640618b8a1d6c7cb8421244623dc0ac87cb2542178c0838256806353d4011803100b6013619a802a8063129c0f985af0c8a0cd493a81a70b720c340188fef03d615641728c5700f9008e03083450046014c8be84f9188e039c2d883bb1aa2013c353870f10224c3c1dc8fef0221008e1a2806907960eec02684f91b220ee4325806100d200ac1738022809b0d14034802b03e612647f78007009a082c19484f5012501861a284ef019a135c169806b22fa13e42d880530776001c7c0824311e2033c7a380d907960c24065879107260ee42248785204a018404a40d980a63d040a18101077103363bd806b868a13bc14e802a809b001c1a2806b066a014c02681b709f23d0427782af0796135c06583db1bce11241c9406b868a001c066802b00d64c2427740cd868a12641088f5900d20f2c003802b09ae034427781f30eb60ca40f580cc81a3035c12140cd81e603a4083814d047a1612049c3cb1f2e23ec3e7875b26124f540fe84ef02b2033c07985850c7e03642f4406b80560b9c1dd81b709f2192c03480238796008ca7593de809b120419a805301ce16c40db81470f4a40940354007800e0d1400a400795ba001c0268a9e800f2b742468093019a001c57340cda4d60052049cadd091a0054a618865000e0602026c335057a080404d804d0832109c21e8ad51552024c55b93691e7a1d4c56283d701f1013604d82bd040212cc9b68865156e20147a781fd0f361e7406787530e0216140268190818f17fc9ab408f8b7a1b5c083863709d202cc0564087999e048476e40679c5a058c709402980520372031c1530b6200aa001c003028203446644003999a000c76d403b9b7a085401d86f305020b0c1568063010e019c09a80031dd63ac476c86bf0af24ab46918ee90aee3b9c338869504621bdc18888190ece138a033c063197a332c66c8217199215e49568c8b19aa019c2bb8cd280cf1b0403382150d2a08c437b88191ec23afc3b38266810f018c09f8dbd0bfa021c65e8ccb19a6019c3608119199215e46458e850461021e3628135000642dc76c406380c6333409a8ee280c7048c0a08cca80771bcc3638dbd05020b0c1568063197a43fc66480d100761a6c666858b19221bac34e869f19a6335c02f858919a9017e10a86bb00be1bdc413882f0a0e3462031c003028243fc76d8c6b027e3ffc2d8802680a7496c007c00f06ca014c02e836f002a018c16981d700f3033c1a34063866a047427b8399073608cc325802185de11ca007c06300ba0cd4010800500f2021c0b8800f0f6a059c31d84e90b7606e2043c015010e1ed40b38381011e392c1d78d992615023e00a8709073211cc27793b3073501e601080050f6a01e40518e0e80f301740318021000a03141a88015066a021c3da86f30af63c3c03c838904e610f41cc870902d2166c0e8810b0305021e1aa8321126a0d3203cc50502520c82010c01500c6017419180c508fe008422881710e9a1bcc03c838923f6021c65f93ed01c21f443af8225025a023c7fc80fe811f307481b407986460314031802108a205c43a686f300ba11fc0b5801528aa023c03c85c50c623da42e581b0811f0d54197812d091e0894a2780c680f30174031816b02e201e46599139026604dc06680a680f30174031816b02e20cd46b1808f03ce1f940de92eb00f201f409d858480430cd419180c5024e0bbc010408f80ba04f409b95b08043155c0db808f0a920082047c1b70aae0cbc0478392825b09c41aa412780c6031423f833500ba0554221849502d604b40ae816d024e1f840da807d0d6a15bc058416d80c60cd4062805d08fe110c0b5812d02ba1a4c0aa8c2128ca01f435a856f0af638dc0b2cc83027e0eea0aec0c50c6a018a096c3891ac609a438f41298a0a083206dc107013502c60588e231c6e046470b400f801e079493a40b1816204b40ae8e108163388408f8e14801f003c2258039013b016c0154039801e111c22581ce801f003c015803908a2018c04e81e103ca17942e480da813b027401c800908a2347c007802b008e518c03180b105ee40f203dc05d00f500e6007802b016208a2007c00f025100de0048f9707e5003e08e84510012347c01b802b013a076c0f0801502a6) (ReplayFast.packedGroup 6 0xac00680b30dd61b0c33a8045015e0b0c0058011007618fc0b280170072009c07e40178022155c0db8db70092028a005c00d000a00ac01a800b002e000c16180b30dd6011433a86c30d8e00b401dc5df2abe1ed2016c011036e18fc0164017801a1bcc2b28ff726221bca005c00d006a4674002802b002e00e437985550ace025400880050056003c6318dbd02be002c01f82a3007500fe0bf86211b6100ee002802b001e0e34239923f078900e6002802b00060b0c0598052802f0034002802b002e1ed401c80030166014201cc0050056005c3da800d00221bcc0aa85650aaa02a42af8567296e00e48d285e88073001401581ed035100d6002802b015e070a016c0050056003c1f1867909f5009e1c781b4801b016c013800d009a00d40048011000a00ac007802d069a1bcc1c994a507163d04197803b11e223ec7a387cf007207f4076806c80770014015879d0e0200ec02e402d80b6009c006804d006a0024224844f057200fc0088059005a012a02cc009002a0014015802307720f2c077846b0aee0182016c0050056003c6de821505ce004404994a5193e374c6368d87090a01640168811218642b411680391aca206407b8066806b00fc36b803500af0054002802b001e1c24121824902d100d61aa844f08aa00d201fc383089e00fa026c0050056003c3969554801b016c002802b001e015c162800d00920ebc02682470626081a02bc00d004e015c008834d06421234380922880af01247fb800d804e0014015800f001a0b1402e80570936017c261847f071652dc042405f800a00ac0078011069a005402483550936130c23f838b08420c9419782af07050176002801500561c24077835480af0014015800f001a0b1401386f30f6a015c70783510145015e3da838b023652dc78a400d800a00ac007822f001a015c02d804d0de5016e00280950055015e002802b001a00ec04a804d800a3f14015400d8d460014015800f23620944006809e80930014066402785020014015800f002e1ed406480268077003c2dd814701ce4dca013cdd31bce0a2464f4017800a00ac0078dfa80270bbc0154011809a0016009805b02a6047400883c9004e3d9c225800900ae0e5c00b803b000a00fc6f38081009100ee05a80568027054c08e80110792009c02d800900ae0e5c00a849b017200ec6c88769002e004c0f98211029e19f49ab94610e26054423e9347103e12fc02f403b80ba0052008c05b002200540118fff0c4a11d4083803b18a5017e0838df0802f005c00a405da6120e7202bc083038e0f0c00883cb001201da029c04505221baa022c6f300063ed201dc31500061bca01cc491262d0046a528010805f02bc01c40258de6000c8da400b87260f2c11384ee8007017400185af00c5000e34e86a10006002c32b857e8017000c2d7865b000701ac01580030d461a74005805300b5002e03586e900be0094350869d0d3e1ed42c280cf0056126c2f085e9017217140228027001614fc07180cb092603d4032400b808a126c01580151e86038ca2290a101d623fc005803b005e00a416580f500ad01ae2d8805c80bf01742d887b500061a8c350869d0d3e161402f81f70c86014c07580450bcd017e37486a10d3a161432287b500061a8c3358053288a017c396915306c60fac06380f104d60b3202fc6e90d421a742c286a300061ed402994450c8a017c3d090170bfe031c2cc863f1ece50ba02fc69d0f6a1a842c280cf0936005401286d70f621c5439e835911ad0176350869d0afd014e1b484da807b00f4709403b9dbe3b9c08c8ef4805f355c6a981191aa9000e15f80251bda1a8c15f82c30d421ba4001858b005e00ec03e87b508aa4eb431f403b8dd21a8435182c3057e000c2c5802f0cae01f2017c03b010e3b92001c5af0006112422a86a3057e1ba482c93ad0aae18fc0db803b1b61000e00187b500c5000e00182bf004a37b2001c003057e195c6fd40038d460afc6de82ad05861a8434e869f0dd21a24140800300763be47598ef5199e3b7401781211dca355c02f85891ded00f665381211c3d00ce651812b1c210096350869d0b3615fa007c033007a00940298c09001e0094029803d0b7a01745cd80b90ef607745e1806b0b2901a665181491955019e0ad84fe80ab052c70b403d866a014c007803d00662ccc198800f066a014c02e8b010b7a3e0447c87cd0e12041c39c871504b100ce007913d006500f601993b30066014c007803d0ef601545e3403d8ef600cc029805d001e00f45bd805580e6236a01ec00f00a60314047803302fe192c3848f8111e223e47a387cd0406566c39c4033801e00f431c877b00a600cc02a80530066003c2de865f00d2001c02e8aaf157a019c3b48acf09421ec4035c785019e090a033c00f00ce56fa034c03d001e1e840ec92db00ea04c4038881680cf003c2de80b903ba02ec2ca4033806609f40074033866a00cc3b28067090e122c3d8872d1521019e019876500ba0cd454780070e123e0411088f9084e1e043e68a95033a1ce2019c05d066a2a3c00780070e1224bc01e861500ce2a341b28a9109163e041388243044223dc47c80330f961f34047878d0e721d643aa906f0e321c5c204406780a60a043bd80c4807b49d400740318272329a012c025231a003a012c5b7001d00760338ca68007))) (q (ReplayFast.packedGroup 5 0x34c004800f028a050c037866c806700cc089814b1949000e01d80028083009c20f401580de005201fc6c700050066623835d003100ee361800183b2000201cc1e9000100deadf8000806b4b6c000402fa31a0002016c817000100ae31c800080531ecc00040278b5e0002011c65b0001007e32b8000802749d40004011800216f400780110026051a00ac00124ea007c40b8021025e467c96d4011802a00442ae855300430004942812f03d1005600a8011003f000400b81e925de419200bc06f0122419200ac0010b7a0054942812f0b2a0c2c2c9401581ca4a12009c001001e16f40a281050172037a008d0bb000100368668000801718dc00040098b6e0002002c62d0003001401580090b62000439380d48003000400a80050056003c00f4009801200143bd802a80130054002802b00121c2403c954880131374008839b092600441cd8005001200ac2d8804f102246ec0104009800a002402d801300450026002802b001e002c8648011001600140158009001a0abc013839b073a0fcc01b849106fe005c47840278016003424b800500560abc0048001002a003c013848505963e0447c87cd00520e2c36f842b241e1ce477e8ecd0b361c541d79255005e05149bd8349191900a600280290055009e005800d000a00ac1578015004e493c19780299f7611b41ab4027801a002c0008015000a00ac007837f08421c243ad85f5044a009c0578455059d009e1bf84210eb6005438485f51f0223c4002802b001200442cb8491002f1c7442b400d801600140158001002a003c014800d002e02bc22a82cf044a09c4004839d07e600dc1bf875b0842494200bc0050052002400080150056003c00b839d06aa0fcc12a86df0eb63ad477f804704f1005e0028029002a00ac000800f05a6507c1c594a9065d0036002800b0056002400a800f0896003400b80270dbe0e2c02f875b0081009e0028029001200540158001001e3b3402f870900ae05ec77e83af04f5005e0008015000a00ac007835501560fca006c0050056003c057810f013d002e002802b0f6a000400a800f1e0225b4083400180021b24001800506f600aa001c6f300061baa000c00d0002016c00580170de6012404c8567056e43642f44001804e0004013800b002e0034002802b001e12540e286f3017a155425a831b025e164a013c00b004e00242408017001a0044002802b001e126c0e28339014a116c2aa80a9014201ec01685cd096a18343058ff32202479a016c011036e20a2013c00b002e003403f8005005602dc002802b001e152c6368865246a0044002802b001e088c257934f02f20c8200bc003000a) (q (ReplayFast.packedGroup 4 0x44a864005829a001201ec0c1000900be04580048037004416040198022361200bccf50009005600890408013009c01780130036002400a8005004e13d483280170afa07d40618c148013004400980270036002401e80430e4e14342ca9041003241940164043800a1c04013802f0aa208d42878fef003a01d463f8c14807b0044013802f00260ddc1d78c47046a002e832801c800b004c0058011004e026c00d803f000a00f48324005800a005600a801c8037000c00d403d820e314a01dc029006d00560158014806700440378c568037004401580330036003c021803a8067006c2e7801f18ba191200dc0b10036007c04440218086008200ec033007e0072018c02b0025003e0078030806700cc01e400f801e04ac0848e22803b007402280688063387c0188e2c80430084023401580de0054023cc57005900eea8680388013012c0248009007600ac00580bf01b632ac01380468097002c379404980161bcc015800b001202fc025808b0076328c65581490091012e01d802b0016002405f86f3000e0534024c0270039011e02a801c808b0074084805480770024015800b0076011406d808b011a1bec00340458b9e002c3798c530c8900ee004800b005602fc2e78c190c89003e655812519490026004800f01a6164a007c00b0056) (ReplayFast.packedGroup 3 0x27076e008c00080030056001c30a8004800300dc01483b700120edc01380230002003421f81bf00160432006c001037e0edc599800d001707cc01380110015003600081bf076e2ccc0138003002207ac056400982ae000c002c1071c8e041c71b801f020e0014716400180760edc01381ff0062004c0008009004a003401c801b0026009c00e8017007a15f40838041000e00bc60c400d8032163c0074009804e0054004800c80031cb48a98001006a1b443008116800700fc00140118022006e00d802c802300e408a8021002100b6019802c8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36911 : (runProg 6 (evenMask 217) (s36911,get4 s36911 0) p36911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h60 h62 h64 h80 h102 h103 h106 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z4675,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1394,Z5711,Z1394,Z1394⟩,⟨Z2223,(R (R Z7436 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z146,Z3645,Z146,Z146⟩,⟨Z989,Z4862,Z989,Z989⟩,⟨(R u93 Z1528 93),Z6630,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),Z7515,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z329,Z3923,Z329,Z329⟩,⟨Z1128,Z5211,Z1128,Z1128⟩,⟨(R Z1791 u39 39),(R (R (R Z6934 u16 16) u24 24) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2734,(R (R Z7677 u24 24) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z522,Z4266,Z522,Z522⟩,⟨(R u29 Z1260 29),Z5426,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R Z7291 u64 64),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4747 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u60 Z1417 60),Z5998,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2252 60),(R (R Z7454 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z174,Z3737,Z174,Z174⟩,⟨Z1018,Z4937,Z1018,Z1018⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6782 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2551 113),Z7546,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z357,Z4027,Z357,Z357⟩,⟨Z1147,Z5242,Z1147,Z1147⟩,⟨Z1826,(R Z6971 u24 24),Z1826,Z1826⟩,⟨(R (R Z2813 u39 39) u63 63),Z7748,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z547,Z4349,Z547,Z547⟩,⟨Z1316,Z5467,Z1316,Z1316⟩,⟨Z2049,Z7311,Z2049,Z2049⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,Z4794,Z925,Z925⟩,⟨(R u60 Z1433 60),Z6270,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩⟩,⟨⟨Z193,Z3793,Z193,Z193⟩,⟨Z1034,Z4973,Z1034,Z1034⟩,⟨Z1650,Z6811,Z1650,Z1650⟩,⟨(R u49 Z2591 49),Z7585,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4077,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1181,Z5314,Z1181,Z1181⟩,⟨Z1844,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1844,Z1844⟩,(R u49 Z2902 49)⟩,⟨⟨Z567,(R Z4405 u120 120),Z567,Z567⟩,⟨Z1347,Z5532,Z1347,Z1347⟩,⟨Z2083,(R (R Z7401 u16 16) u80 80),Z2083,Z2083⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z957,(R Z4822 u120 120),Z957,Z957⟩,⟨(R u29 Z1473 29),Z6358,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),Z7495,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3859,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1082 93),Z5016,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6839,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2647,(R (R Z7651 u24 24) u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u14 Z471 14),Z4205,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1230,Z5357,Z1230,Z1230⟩,⟨Z1861,(R (R Z7173 u16 16) u80 80),Z1861,Z1861⟩,(R u106 Z2992 106)⟩,⟨⟨Z605,Z4496,Z605,Z605⟩,⟨Z1369,Z5603,Z1369,Z1369⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z7420 u16 16) u80 80),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z750 u13 13),(R Z4693 u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1404,(R Z5739 u120 120),Z1404,Z1404⟩,⟨Z2235,(R (R Z7440 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z158,Z3654,Z158,Z158⟩,⟨Z997,(R Z4890 u120 120),Z997,Z997⟩,⟨(R u29 Z1554 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,Z7519,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z335 103),Z3986,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1134,(R Z5218 u120 120),Z1134,Z1134⟩,⟨(R u103 Z1808 103),(R (R Z6938 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u62 Z2749 62),(R (R Z7687 u24 24) u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z530,Z4294,Z530,Z530⟩,⟨(R u93 Z1281 93),Z5433,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2009 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z900,Z4771,Z900,Z900⟩,⟨Z1421,Z6058,Z1421,Z1421⟩,⟨(R u60 Z2262 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z180,Z3758,Z180,Z180⟩,⟨Z1022,(R Z4948 u120 120),Z1022,Z1022⟩,⟨Z1606,(R (R Z6786 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z7555,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4032,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1166,Z5253,Z1166,Z1166⟩,⟨Z1830,(R (R Z7053 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u127 Z2831 127),(R Z7839 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z554,(R Z4354 u120 120),Z554,Z554⟩,⟨Z1323,(R Z5499 u120 120),Z1323,Z1323⟩,⟨(R (R Z2054 u38 38) u39 39),Z7318,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z930,Z4801,Z930,Z930⟩,⟨Z1444,(R (R Z6306 u16 16) u80 80),Z1444,Z1444⟩,⟨(R u45 Z2386 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1038,Z4985,Z1038,Z1038⟩,⟨(R Z1656 u80 80),(R Z6819 u24 24),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2605 113),(R Z7635 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z4097,Z406,Z406⟩,⟨Z1186,Z5322,Z1186,Z1186⟩,⟨Z1848,Z7086,Z1848,Z1848⟩,(R u113 Z2928 113)⟩,⟨⟨Z574,Z4445,Z574,Z574⟩,⟨Z1352,Z5545,Z1352,Z1352⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z962,Z4832,Z962,Z962⟩,⟨(R u93 Z1484 93),(R Z6450 u24 24),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),Z7499,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3863,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1101,(R Z5047 u120 120),Z1101,Z1101⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6848,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2670,(R Z7656 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R u106 Z489 106),Z4211,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1238,Z5368,Z1238,Z1238⟩,⟨Z1865,(R (R Z7192 u16 16) u80 80),Z1865,Z1865⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z613 u80 80),Z4529,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1380,(R Z5613 u120 120),Z1380,Z1380⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4736,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1409,(R Z5779 u120 120),Z1409,Z1409⟩,⟨(R Z2240 u111 111),(R (R Z7444 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z162,Z3689,Z162,Z162⟩,⟨Z1004,Z4923,Z1004,Z1004⟩,⟨(R u29 Z1565 29),(R Z6736 u24 24),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),Z7524,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3998,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1139,Z5225,Z1139,Z1139⟩,⟨Z1818,(R (R Z6943 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u102 Z2779 102),Z7724,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z536,Z4314,Z536,Z536⟩,⟨(R u93 Z1293 93),Z5443,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R Z7301 u16 16) u80 80),(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z4778,Z906,Z906⟩,⟨Z1425,Z6114,Z1425,Z1425⟩,⟨(R u106 Z2272 106),(R (R Z7464 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z185,Z3762,Z185,Z185⟩,⟨Z1026,Z4956,Z1026,Z1026⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2575,(R Z7569 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z382,Z4054,Z382,Z382⟩,⟨(R Z1171 u24 24),Z5263,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1834,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1834,Z1834⟩,Z2843⟩,⟨⟨Z558,Z4378,Z558,Z558⟩,⟨Z1335,Z5515,Z1335,Z1335⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z7336 u24 24),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨Z87,Z3575,Z87,Z87⟩,⟨Z934,Z4808,Z934,Z934⟩,⟨Z1451,(R (R Z6322 u16 16) u80 80),Z1451,Z1451⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7486 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z249 14),Z3821,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1042,Z4992,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6823 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),(R Z7639 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1195,Z5330,Z1195,Z1195⟩,⟨Z1852,Z7093,Z1852,Z1852⟩,(R Z2942 u125 125)⟩,⟨⟨Z585,Z4451,Z585,Z585⟩,⟨Z1356,(R Z5573 u120 120),Z1356,Z1356⟩,⟨(R u106 Z2165 106),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z970,Z4839,Z970,Z970⟩,⟨(R u93 Z1489 93),Z6506,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),(R Z7503 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z305,Z3873,Z305,Z305⟩,⟨(R (R Z1116 u24 24) u30 30),Z5197,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u106 Z1753 106),Z6863,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2678 u124 124),(R (R Z7666 u24 24) u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u106 Z501 106),Z4216,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1248,Z5403,Z1248,Z1248⟩,⟨Z1869,(R (R Z7200 u16 16) u80 80),Z1869,Z1869⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z617 u80 80),Z4534,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1384,Z5653,Z1384,Z1384⟩,⟨Z2199,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2199,Z2199⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4740,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1413,(R (R Z5970 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u60 Z2248 60),(R (R Z7450 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z166,Z3719,Z166,Z166⟩,⟨(R Z1014 u24 24),Z4927,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u93 Z1582 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),Z7533,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4007,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1143,Z5235,Z1143,Z1143⟩,⟨Z1822,Z6949,Z1822,Z1822⟩,⟨Z2794,Z7735,Z2794,Z2794⟩⟩,⟨⟨Z543,Z4326,Z543,Z543⟩,⟨Z1309,Z5454,Z1309,Z1309⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z7307,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,Z4786,Z921,Z921⟩,⟨(R u60 Z1429 60),(R (R Z6174 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2281 106),(R (R Z7469 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z189,Z3767,Z189,Z189⟩,⟨Z1030,Z4966,Z1030,Z1030⟩,⟨Z1641,Z6800,Z1641,Z1641⟩,⟨(R u49 Z2587 49),(R (R Z7577 u24 24) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z392,Z4066,Z392,Z392⟩,⟨Z1177,(R Z5273 u120 120),Z1177,Z1177⟩,⟨Z1838,(R (R Z7075 u16 16) u80 80),Z1838,Z1838⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z562,Z4401,Z562,Z562⟩,⟨Z1342,Z5522,Z1342,Z1342⟩,⟨(R u102 Z2067 102),(R Z7382 u64 64),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z944,Z4815,Z944,Z944⟩,⟨(R Z1462 u124 124),(R (R Z6338 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2482 u110 110) u111 111),Z7490,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩⟩,⟨⟨(R u14 Z264 14),Z3829,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1065,Z5006,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6827 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2633 60),(R Z7643 u24 24),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨Z1199,Z5346,Z1199,Z1199⟩,⟨Z1857,(R Z7112 u24 24),Z1857,Z1857⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z594,Z4470,Z594,Z594⟩,⟨Z1360,Z5593,Z1360,Z1360⟩,⟨(R u106 Z2176 106),(R (R Z7415 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z984,Z4849,Z984,Z984⟩,⟨(R u93 Z1494 93),Z6546,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),(R Z7509 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z317,Z3877,Z317,Z317⟩,⟨Z1122,(R Z5204 u120 120),Z1122,Z1122⟩,⟨Z1773,Z6903,Z1773,Z1773⟩,⟨(R u113 Z2708 113),(R Z7670 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z513,(R Z4239 u120 120),Z513,Z513⟩,⟨(R Z1252 u120 120),Z5419,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u102 Z1963 102),Z7208,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4567,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1389,(R Z5668 u120 120),Z1389,Z1389⟩,⟨Z2212,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2212,Z2212⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4677 u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1395,Z5712,Z1395,Z1395⟩,⟨Z2224,(R (R Z7437 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z147,Z3647,Z147,Z147⟩,⟨Z991,Z4863,Z991,Z991⟩,⟨(R u93 Z1531 93),Z6658,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z7516,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3974,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1131,Z5212,Z1131,Z1131⟩,⟨(R u103 Z1796 103),(R (R Z6935 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u62 Z2736 62),(R Z7679 u24 24),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z524,Z4270,Z524,Z524⟩,⟨(R u29 Z1261 29),(R Z5427 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R Z7293 u16 16) u80 80),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4768,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1418,Z6006,Z1418,Z1418⟩,⟨(R u60 Z2259 60),(R (R Z7455 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z175,Z3739,Z175,Z175⟩,⟨Z1019,Z4938,Z1019,Z1019⟩,⟨(R u93 Z1593 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z7548,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,Z4029,Z360,Z360⟩,⟨Z1148,(R Z5243 u120 120),Z1148,Z1148⟩,⟨Z1827,(R Z6973 u24 24),Z1827,Z1827⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7770,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z548,Z4350,Z548,Z548⟩,⟨Z1317,Z5468,Z1317,Z1317⟩,⟨Z2050,Z7313,Z2050,Z2050⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z4795 u120 120),Z926,Z926⟩,⟨Z1440,(R (R Z6294 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 Z2324 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨Z1035,Z4974,Z1035,Z1035⟩,⟨(R Z1653 u80 80),Z6812,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2602 113),(R Z7587 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4078,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1182,Z5315,Z1182,Z1182⟩,⟨Z1845,Z7082,Z1845,Z1845⟩,(R u49 Z2913 49)⟩,⟨⟨Z568,(R Z4406 u120 120),Z568,Z568⟩,⟨Z1348,Z5536,Z1348,Z1348⟩,⟨(R u45 Z2096 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z958,Z4826,Z958,Z958⟩,⟨(R u29 Z1474 29),Z6378,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2491 49),Z7496,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z285,Z3860,Z285,Z285⟩,⟨(R u93 Z1083 93),(R Z5017 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1735 u38 38),Z6840,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u60 Z2648 60),(R Z7652 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z476 14),Z4206,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1232,Z5358,Z1232,Z1232⟩,⟨Z1862,(R (R Z7188 u16 16) u80 80),Z1862,Z1862⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z606,(R Z4498 u120 120),Z606,Z606⟩,⟨Z1370,(R Z5604 u120 120),Z1370,Z1370⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z7421 u16 16) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R Z4694 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1406,(R Z5743 u120 120),Z1406,Z1406⟩,⟨(R Z2236 u111 111),(R (R Z7441 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z159,Z3656,Z159,Z159⟩,⟨Z998,(R Z4894 u120 120),Z998,Z998⟩,⟨(R u29 Z1555 29),(R Z6719 u24 24),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),Z7520,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3989,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1135,Z5222,Z1135,Z1135⟩,⟨(R u103 Z1809 103),(R (R Z6939 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2752 62),(R Z7717 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z531,Z4296,Z531,Z531⟩,⟨(R u93 Z1286 93),Z5437,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2010 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,Z4772,Z901,Z901⟩,⟨(R u60 Z1422 60),Z6070,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2264 u42 42),(R (R Z7461 u16 16) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨Z181,Z3759,Z181,Z181⟩,⟨Z1023,Z4952,Z1023,Z1023⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R Z6787 u16 16) u80 80),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2556 113),(R Z7556 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4033 u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1167,(R Z5254 u120 120),Z1167,Z1167⟩,⟨Z1831,Z7054,Z1831,Z1831⟩,⟨(R u103 Z2832 103),(R Z7841 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z555,Z4369,Z555,Z555⟩,⟨Z1327,Z5509,Z1327,Z1327⟩,⟨(R Z2055 u39 39),(R Z7319 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z931,Z4802,Z931,Z931⟩,⟨Z1445,(R (R Z6310 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u45 Z2395 45),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1039,Z4986,Z1039,Z1039⟩,⟨(R Z1657 u80 80),(R Z6820 u24 24),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2612 113),(R Z7636 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4099,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1187,Z5327,Z1187,Z1187⟩,⟨Z1849,Z7088,Z1849,Z1849⟩,(R u113 Z2933 113)⟩,⟨⟨Z579,Z4446,Z579,Z579⟩,⟨Z1353,Z5546,Z1353,Z1353⟩,⟨(R u109 Z2121 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z967,Z4833,Z967,Z967⟩,⟨(R u93 Z1485 93),(R Z6454 u24 24),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),(R Z7500 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3864,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1102,Z5193,Z1102,Z1102⟩,⟨(R u102 Z1750 102),Z6850,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7658 u24 24),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4213,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1239,Z5376,Z1239,Z1239⟩,⟨Z1866,(R (R Z7194 u16 16) u80 80),Z1866,Z1866⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z614 u80 80),Z4530,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1381,Z5638,Z1381,Z1381⟩,⟨Z2189,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2189,Z2189⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z830,Z4737,Z830,Z830⟩,⟨Z1410,(R Z5853 u120 120),Z1410,Z1410⟩,⟨(R Z2241 u111 111),(R (R Z7445 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z163,Z3690,Z163,Z163⟩,⟨Z1005,Z4924,Z1005,Z1005⟩,⟨(R u29 Z1567 29),Z6737,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z7528,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z4002,Z343,Z343⟩,⟨Z1140,Z5229,Z1140,Z1140⟩,⟨Z1819,(R (R Z6944 u16 16) u80 80),Z1819,Z1819⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7726 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z539,Z4318,Z539,Z539⟩,⟨(R u93 Z1299 93),Z5444,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R Z7303 u16 16) u80 80),(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z4779,Z907,Z907⟩,⟨(R u60 Z1426 60),Z6126,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2275,(R (R Z7466 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z186,Z3763,Z186,Z186⟩,⟨Z1027,Z4960,Z1027,Z1027⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z6793,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R Z7571 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z385,Z4055,Z385,Z385⟩,⟨(R Z1172 u24 24),(R Z5264 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1835,(R (R Z7071 u16 16) u80 80),Z1835,Z1835⟩,Z2846⟩,⟨⟨Z559,Z4397,Z559,Z559⟩,⟨Z1336,Z5516,Z1336,Z1336⟩,⟨(R u103 Z2061 103),(R Z7341 u24 24),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨Z88,Z3577,Z88,Z88⟩,⟨Z936,(R Z4809 u120 120),Z936,Z936⟩,⟨Z1453,(R (R Z6326 u16 16) u80 80),Z1453,Z1453⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z255 14),Z3823,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1044 29),Z4997,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6824 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7640 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4106 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1196,Z5334,Z1196,Z1196⟩,⟨Z1853,(R Z7108 u24 24),Z1853,Z1853⟩,Z2946⟩,⟨⟨(R Z588 u16 16),Z4452,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1357,(R Z5577 u120 120),Z1357,Z1357⟩,⟨(R u106 Z2166 106),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,Z4843,Z979,Z979⟩,⟨(R u93 Z1490 93),Z6510,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),(R Z7505 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z306,Z3874,Z306,Z306⟩,⟨(R (R Z1117 u24 24) u30 30),Z5198,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6868 u64 64),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7667 u24 24),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z4231,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1249 u120 120),(R Z5404 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1870,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1870,Z1870⟩,(R u127 Z3043 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4535,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1385,Z5658,Z1385,Z1385⟩,⟨Z2209,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2209,Z2209⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4741,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1414,Z5974,Z1414,Z1414⟩,⟨Z2249,(R (R Z7451 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z167,Z3729,Z167,Z167⟩,⟨(R Z1015 u24 24),Z4931,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6779 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2532 49),Z7535,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z347,Z4010,Z347,Z347⟩,⟨Z1144,Z5236,Z1144,Z1144⟩,⟨Z1823,Z6950,Z1823,Z1823⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7740 u64 64),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z544,Z4345,Z544,Z544⟩,⟨Z1310,Z5458,Z1310,Z1310⟩,⟨Z2030,(R Z7308 u24 24),Z2030,Z2030⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,Z4787,Z922,Z922⟩,⟨Z1430,Z6190,Z1430,Z1430⟩,⟨(R u106 Z2283 106),(R (R Z7470 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z190,Z3769,Z190,Z190⟩,⟨Z1031,Z4967,Z1031,Z1031⟩,⟨Z1643,Z6801,Z1643,Z1643⟩,⟨(R u49 Z2588 49),Z7578,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z395,Z4069,Z395,Z395⟩,⟨Z1178,Z5298,Z1178,Z1178⟩,⟨Z1839,(R (R Z7076 u16 16) u80 80),Z1839,Z1839⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z563,Z4402,Z563,Z563⟩,⟨Z1343,Z5526,Z1343,Z1343⟩,⟨(R u102 Z2069 102),(R (R Z7398 u16 16) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z945,Z4816,Z945,Z945⟩,⟨(R Z1463 u124 124),(R (R Z6342 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z7491,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R Z270 u38 38),Z3830,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1070 93),Z5007,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6828 u24 24) u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2637 60),(R Z7644 u24 24),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u14 Z460 14),Z4198,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1200,Z5347,Z1200,Z1200⟩,⟨Z1858,Z7122,Z1858,Z1858⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨Z1362,(R Z5594 u120 120),Z1362,Z1362⟩,⟨(R u106 Z2177 106),(R (R Z7416 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z985,Z4853,Z985,Z985⟩,⟨(R u93 Z1496 93),Z6574,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R Z7510 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3878,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1124,Z5208,Z1124,Z1124⟩,⟨(R Z1787 u39 39),Z6907,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2714 113),(R Z7671 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z516,Z4254,Z516,Z516⟩,⟨(R Z1253 u120 120),Z5420,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u102 Z1966 102),Z7209,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u60 Z3055 60)⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4571,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1390,Z5693,Z1390,Z1390⟩,⟨Z2215,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z2215,Z2215⟩,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z4678 u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1396,(R Z5713 u120 120),Z1396,Z1396⟩,⟨Z2225,(R (R Z7438 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨Z148,Z3649,Z148,Z148⟩,⟨Z992,(R Z4864 u120 120),Z992,Z992⟩,⟨(R (R Z1552 u78 78) u126 126),Z6662,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u113 Z2519 113),Z7517,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3982,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1132,Z5216,Z1132,Z1132⟩,⟨(R u103 Z1797 103),(R (R Z6936 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u62 Z2743 62),(R (R Z7681 u24 24) u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z525,Z4274,Z525,Z525⟩,⟨(R u29 Z1266 29),Z5431,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z7294 u16 16) u80 80),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,Z4769,Z883,Z883⟩,⟨Z1419,Z6030,Z1419,Z1419⟩,⟨Z2260,(R (R Z7458 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z177,Z3741,Z177,Z177⟩,⟨Z1020,Z4942,Z1020,Z1020⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6784 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2553 113),Z7550,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z366,Z4030,Z366,Z366⟩,⟨Z1160,Z5248,Z1160,Z1160⟩,⟨Z1828,(R Z6977 u24 24),Z1828,Z1828⟩,⟨(R u103 Z2829 103),(R Z7781 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z550,Z4351,Z550,Z550⟩,⟨Z1321,Z5494,Z1321,Z1321⟩,⟨(R (R Z2052 u38 38) u39 39),Z7314,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,Z4799,Z927,Z927⟩,⟨Z1441,(R (R Z6298 u16 16) u80 80),Z1441,Z1441⟩,⟨(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125),(R (R Z7477 u16 16) u80 80),(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125),(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1036,(R Z4975 u120 120),Z1036,Z1036⟩,⟨Z1654,Z6813,Z1654,Z1654⟩,⟨(R u113 Z2603 113),(R Z7622 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4079,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1183,Z5317,Z1183,Z1183⟩,⟨Z1846,(R Z7083 u24 24),Z1846,Z1846⟩,(R u113 Z2921 113)⟩,⟨⟨Z569,Z4422,Z569,Z569⟩,⟨Z1349,Z5537,Z1349,Z1349⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7403 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z959,Z4827,Z959,Z959⟩,⟨(R u29 Z1477 29),Z6406,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2494 49),Z7497,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3861,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1091,Z5042,Z1091,Z1091⟩,⟨(R Z1736 u42 42),Z6841,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2651,(R Z7653 u24 24),Z2651,Z2651⟩⟩,⟨⟨(R Z483 u42 42),Z4207,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1233,(R Z5359 u120 120),Z1233,Z1233⟩,⟨Z1863,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1863,Z1863⟩,Z2999⟩,⟨⟨Z611,Z4514,Z611,Z611⟩,⟨Z1374,Z5611,Z1374,Z1374⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4734,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1407,Z5774,Z1407,Z1407⟩,⟨(R Z2237 u111 111),(R (R Z7442 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z160,Z3665,Z160,Z160⟩,⟨Z999,Z4921,Z999,Z999⟩,⟨(R u29 Z1556 29),Z6732,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R Z7521 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3990,Z340,Z340⟩,⟨Z1136,Z5223,Z1136,Z1136⟩,⟨(R u103 Z1810 103),(R (R Z6940 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2757 u38 38),Z7720,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z533,(R Z4298 u120 120),Z533,Z533⟩,⟨(R u93 Z1287 93),Z5438,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2013 103),(R (R Z7299 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,Z4773,Z904,Z904⟩,⟨(R u60 Z1423 60),Z6078,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2269 106),(R (R Z7462 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z182,Z3760,Z182,Z182⟩,⟨Z1024,Z4953,Z1024,Z1024⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R Z6790 u16 16) u80 80),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7565 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4034 u120 120),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1169 u24 24),Z5258,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1832,(R (R Z7068 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7847 u64 64),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z556,Z4370,Z556,Z556⟩,⟨(R Z1329 u30 30),Z5510,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z7320 u24 24),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,Z4803,Z932,Z932⟩,⟨Z1447,(R (R Z6314 u16 16) u80 80),Z1447,Z1447⟩,⟨Z2435,(R (R Z7484 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z244 u101 101),Z3818,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1040,(R Z4987 u120 120),Z1040,Z1040⟩,⟨(R Z1658 u80 80),(R Z6821 u24 24),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2613 113),(R Z7637 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4101,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1190,Z5328,Z1190,Z1190⟩,⟨Z1850,Z7089,Z1850,Z1850⟩,(R u113 Z2934 113)⟩,⟨⟨Z580,Z4449,Z580,Z580⟩,⟨Z1354,(R Z5547 u120 120),Z1354,Z1354⟩,⟨(R u109 Z2122 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z968,(R Z4834 u120 120),Z968,Z968⟩,⟨(R u93 Z1486 93),(R (R Z6490 u24 24) u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),(R Z7501 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1105,Z5194,Z1105,Z1105⟩,⟨(R u102 Z1751 102),Z6856,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7659 u24 24) u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z499,Z4214,Z499,Z499⟩,⟨Z1241,Z5377,Z1241,Z1241⟩,⟨Z1867,(R (R Z7195 u16 16) u80 80),Z1867,Z1867⟩,(R u127 Z3038 127)⟩,⟨⟨Z615,Z4531,Z615,Z615⟩,⟨Z1382,(R Z5639 u120 120),Z1382,Z1382⟩,⟨Z2197,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2197,Z2197⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4738,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1411,Z5954,Z1411,Z1411⟩,⟨Z2242,(R (R Z7446 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z164,Z3691,Z164,Z164⟩,⟨Z1009,Z4925,Z1009,Z1009⟩,⟨(R u93 Z1580 93),Z6746,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z7529,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4005,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1141,Z5230,Z1141,Z1141⟩,⟨Z1820,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1820,Z1820⟩,⟨Z2787,(R Z7731 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z541,Z4322,Z541,Z541⟩,⟨Z1304,Z5448,Z1304,Z1304⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R Z7305 u16 16) u80 80),(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z4780 u120 120),Z908,Z908⟩,⟨Z1427,Z6138,Z1427,Z1427⟩,⟨Z2277,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z187,Z3764,Z187,Z187⟩,⟨Z1028,Z4961,Z1028,Z1028⟩,⟨Z1637,(R Z6794 u24 24),Z1637,Z1637⟩,⟨(R u49 Z2578 49),(R Z7572 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z389,Z4062,Z389,Z389⟩,⟨(R Z1173 u24 24),Z5271,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1836,(R (R Z7073 u16 16) u80 80),Z1836,Z1836⟩,Z2852⟩,⟨⟨Z560,Z4398,Z560,Z560⟩,⟨Z1337,(R Z5517 u120 120),Z1337,Z1337⟩,⟨(R u103 Z2063 103),(R (R Z7342 u24 24) u64 64),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,Z4813,Z941,Z941⟩,⟨Z1456,(R (R Z6330 u16 16) u80 80),Z1456,Z1456⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z3825,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 Z1056 29),(R Z4998 u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6825 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7641 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4190,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1197,Z5335,Z1197,Z1197⟩,⟨Z1854,(R Z7109 u24 24),Z1854,Z1854⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R Z590 u16 16),(R Z4453 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1358,Z5587,Z1358,Z1358⟩,⟨(R u106 Z2170 106),(R (R Z7412 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,Z4844,Z980,Z980⟩,⟨(R u93 Z1491 93),Z6518,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R Z7506 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,⟨(R (R Z1119 u24 24) u30 30),Z5202,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z6886 u16 16) u80 80),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7668 u24 24),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z4235,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1250 u120 120),(R Z5408 u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z7203 u24 24),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4536,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1386,Z5666,Z1386,Z1386⟩,⟨Z2210,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2210,Z2210⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4745,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1415,Z5978,Z1415,Z1415⟩,⟨(R u60 Z2250 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z172,Z3733,Z172,Z172⟩,⟨Z1016,Z4932,Z1016,Z1016⟩,⟨(R u93 Z1590 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z7537,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z4025,Z353,Z353⟩,⟨Z1145,Z5237,Z1145,Z1145⟩,⟨Z1824,Z6952,Z1824,Z1824⟩,⟨(R Z2810 u39 39),Z7741,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z545,Z4346,Z545,Z545⟩,⟨Z1311,Z5459,Z1311,Z1311⟩,⟨Z2047,Z7309,Z2047,Z2047⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,Z4789,Z923,Z923⟩,⟨(R u60 Z1431 60),(R (R Z6234 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2286,(R (R Z7471 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z191,Z3773,Z191,Z191⟩,⟨Z1032,Z4968,Z1032,Z1032⟩,⟨Z1645,(R Z6806 u24 24),Z1645,Z1645⟩,⟨(R u49 Z2589 49),Z7582,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z398,Z4070,Z398,Z398⟩,⟨Z1179,(R Z5299 u120 120),Z1179,Z1179⟩,⟨Z1840,(R (R Z7077 u16 16) u80 80),Z1840,Z1840⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z564,Z4403,Z564,Z564⟩,⟨Z1344,Z5527,Z1344,Z1344⟩,⟨(R u102 Z2071 102),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z953,Z4820,Z953,Z953⟩,⟨(R Z1464 u124 124),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),Z7492,(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨(R u93 Z1076 93),(R Z5008 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z6833,Z1712,Z1712⟩,⟨(R u60 Z2645 60),(R Z7645 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u14 Z465 14),Z4201,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1228,(R Z5348 u120 120),Z1228,Z1228⟩,⟨Z1859,Z7124,Z1859,Z1859⟩,(R u60 Z2961 60)⟩,⟨⟨Z600,Z4494,Z600,Z600⟩,⟨Z1365,Z5598,Z1365,Z1365⟩,⟨(R u106 Z2178 106),(R (R Z7417 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3372⟩⟩,⟨⟨⟨Z139,Z3642,Z139,Z139⟩,⟨Z986,Z4854,Z986,Z986⟩,⟨(R (R u93 Z1499 93) u125 125),Z6578,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2515 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3879,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1125,Z5209,Z1125,Z1125⟩,⟨(R Z1788 u39 39),(R (R Z6932 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),(R Z7673 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z518,Z4258,Z518,Z518⟩,⟨Z1254,Z5421,Z1254,Z1254⟩,⟨(R u102 Z1969 102),(R (R Z7237 u24 24) u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4572,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1391,(R Z5694 u120 120),Z1391,Z1391⟩,⟨Z2217,(R (R Z7434 u16 16) u80 80),Z2217,Z2217⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4679 u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1401,Z5738,Z1401,Z1401⟩,⟨Z2229,(R (R Z7439 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨Z152,Z3651,Z152,Z152⟩,⟨Z993,Z4889,Z993,Z993⟩,⟨Z1553,Z6666,Z1553,Z1553⟩,⟨(R u113 Z2521 113),Z7518,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,Z3983,Z334,Z334⟩,⟨Z1133,Z5217,Z1133,Z1133⟩,⟨(R u103 Z1798 103),(R (R Z6937 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u62 Z2745 62),(R (R Z7686 u24 24) u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z529,Z4293,Z529,Z529⟩,⟨Z1278,Z5432,Z1278,Z1278⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R (R Z7295 u16 16) u24 24) u80 80),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z894,Z4770,Z894,Z894⟩,⟨(R u60 Z1420 60),(R (R Z6042 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2261 60),(R (R Z7459 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z1021,Z4947,Z1021,Z1021⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6785 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2554 113),(R Z7551 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4031,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1161,Z5252,Z1161,Z1161⟩,⟨Z1829,(R Z6979 u24 24),Z1829,Z1829⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7797,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z551,Z4352,Z551,Z551⟩,⟨Z1322,(R Z5495 u120 120),Z1322,Z1322⟩,⟨(R (R Z2053 u38 38) u39 39),Z7316,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,Z4800,Z928,Z928⟩,⟨Z1442,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1442,Z1442⟩,⟨(R u45 Z2383 45),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1037,Z4980,Z1037,Z1037⟩,⟨(R Z1655 u80 80),(R Z6818 u24 24),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),(R Z7631 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4083,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1184,Z5321,Z1184,Z1184⟩,⟨Z1847,Z7084,Z1847,Z1847⟩,(R u113 Z2927 113)⟩,⟨⟨Z573,Z4426,Z573,Z573⟩,⟨Z1351,(R Z5538 u120 120),Z1351,Z1351⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7404 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z960,Z4828,Z960,Z960⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z6426,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R u49 Z2497 49),Z7498,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3862,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1095,(R Z5043 u120 120),Z1095,Z1095⟩,⟨(R (R Z1737 u38 38) u42 42),Z6842,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2664,(R Z7655 u24 24),Z2664,Z2664⟩⟩,⟨⟨Z488,Z4210,Z488,Z488⟩,⟨Z1235,Z5363,Z1235,Z1235⟩,⟨Z1864,(R (R Z7191 u16 16) u80 80),Z1864,Z1864⟩,(R u60 Z3003 60)⟩,⟨⟨(R Z612 u80 80),Z4515,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1375,Z5612,Z1375,Z1375⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4735,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1408,(R Z5775 u120 120),Z1408,Z1408⟩,⟨(R Z2238 u111 111),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z161,Z3668,Z161,Z161⟩,⟨Z1003,Z4922,Z1003,Z1003⟩,⟨(R u29 Z1564 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z7522,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3994,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1137,Z5224,Z1137,Z1137⟩,⟨Z1815,(R (R Z6941 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u102 Z2770 102),(R Z7722 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z534,Z4313,Z534,Z534⟩,⟨(R u93 Z1292 93),(R Z5439 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),(R (R Z7300 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,Z4774,Z905,Z905⟩,⟨Z1424,(R (R Z6110 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u106 Z2270 106),(R (R Z7463 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z184,Z3761,Z184,Z184⟩,⟨Z1025,Z4955,Z1025,Z1025⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z6791 u16 16) u80 80),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7567 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z380,Z4053,Z380,Z380⟩,⟨(R Z1170 u24 24),Z5262,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1833,(R (R Z7069 u16 16) u80 80),Z1833,Z1833⟩,Z2841⟩,⟨⟨Z557,Z4374,Z557,Z557⟩,⟨(R Z1330 u30 30),Z5511,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z7332 u24 24),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z933,Z4807,Z933,Z933⟩,⟨Z1450,(R (R Z6318 u16 16) u80 80),Z1450,Z1450⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3820,Z247,Z247⟩,⟨Z1041,Z4991,Z1041,Z1041⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6822 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R Z7638 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4103,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,Z5329,Z1193,Z1193⟩,⟨Z1851,Z7092,Z1851,Z1851⟩,(R u113 Z2939 113)⟩,⟨⟨Z581,Z4450,Z581,Z581⟩,⟨Z1355,Z5572,Z1355,Z1355⟩,⟨(R u106 Z2164 106),(R (R Z7409 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z969,Z4838,Z969,Z969⟩,⟨(R u93 Z1487 93),Z6494,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),(R Z7502 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z302,Z3868,Z302,Z302⟩,⟨Z1114,Z5196,Z1114,Z1114⟩,⟨(R u106 Z1752 106),Z6857,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2677 u120 120),(R Z7660 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u106 Z500 106),Z4215,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1244,(R Z5378 u120 120),Z1244,Z1244⟩,⟨Z1868,(R (R Z7196 u16 16) u80 80),Z1868,Z1868⟩,Z3041⟩,⟨⟨(R Z616 u80 80),Z4533,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1383,(R Z5643 u120 120),Z1383,Z1383⟩,⟨Z2198,(R (R (R Z7427 u16 16) u24 24) u80 80),Z2198,Z2198⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4739,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1412,Z5958,Z1412,Z1412⟩,⟨Z2247,(R (R Z7447 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z165,Z3718,Z165,Z165⟩,⟨(R Z1011 u24 24),Z4926,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u93 Z1581 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z7532,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4006,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1142,(R Z5231 u120 120),Z1142,Z1142⟩,⟨Z1821,Z6946,Z1821,Z1821⟩,⟨Z2791,Z7733,Z2791,Z2791⟩⟩,⟨⟨Z542,Z4325,Z542,Z542⟩,⟨Z1307,Z5449,Z1307,Z1307⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z4785,Z920,Z920⟩,⟨(R u60 Z1428 60),Z6146,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2279 106),(R (R Z7468 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z188,Z3765,Z188,Z188⟩,⟨Z1029,(R Z4962 u120 120),Z1029,Z1029⟩,⟨Z1639,Z6795,Z1639,Z1639⟩,⟨(R u49 Z2579 49),(R Z7576 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z391,Z4065,Z391,Z391⟩,⟨Z1175,Z5272,Z1175,Z1175⟩,⟨Z1837,(R (R Z7074 u16 16) u80 80),Z1837,Z1837⟩,(R Z2861 u64 64)⟩,⟨⟨Z561,Z4399,Z561,Z561⟩,⟨Z1341,Z5521,Z1341,Z1341⟩,⟨(R u103 Z2065 103),Z7346,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z943,Z4814,Z943,Z943⟩,⟨(R Z1461 u124 124),(R (R Z6334 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2478,(R Z7489 u24 24),Z2478,Z2478⟩⟩,⟨⟨(R u14 Z261 14),Z3827,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1057 29),Z5002,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6826 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,(R (R Z7642 u24 24) u64 64),Z2628,Z2628⟩⟩,⟨⟨Z455,Z4193,Z455,Z455⟩,⟨Z1198,(R Z5336 u120 120),Z1198,Z1198⟩,⟨Z1856,(R Z7111 u24 24),Z1856,Z1856⟩,(R u60 Z2950 60)⟩,⟨⟨Z593,(R Z4454 u120 120),Z593,Z593⟩,⟨Z1359,Z5588,Z1359,Z1359⟩,⟨(R u106 Z2171 106),(R (R Z7414 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z983,(R Z4845 u120 120),Z983,Z983⟩,⟨(R u93 Z1493 93),Z6542,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R Z7508 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z314,Z3876,Z314,Z314⟩,⟨(R (R Z1121 u24 24) u30 30),Z5203,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1765,(R (R Z6902 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R Z7669 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,(R Z4238 u120 120),Z512,Z512⟩,⟨(R Z1251 u120 120),Z5418,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u102 Z1962 102),Z7205,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4538 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1388,Z5667,Z1388,Z1388⟩,⟨Z2211,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2211,Z2211⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3493,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4746,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1416,Z5986,Z1416,Z1416⟩,⟨Z2251,(R (R Z7453 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z173,Z3735,Z173,Z173⟩,⟨Z1017,(R Z4933 u120 120),Z1017,Z1017⟩,⟨(R u93 Z1591 93),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),(R Z7538 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z354,Z4026,Z354,Z354⟩,⟨Z1146,Z5241,Z1146,Z1146⟩,⟨Z1825,Z6953,Z1825,Z1825⟩,⟨(R (R Z2812 u39 39) u63 63),Z7742,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z546,Z4347,Z546,Z546⟩,⟨Z1315,(R Z5460 u120 120),Z1315,Z1315⟩,⟨Z2048,Z7310,Z2048,Z2048⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z4793,Z924,Z924⟩,⟨(R u60 Z1432 60),Z6238,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2293 u124 124),(R (R Z7472 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z192,Z3774,Z192,Z192⟩,⟨Z1033,Z4969,Z1033,Z1033⟩,⟨Z1647,Z6807,Z1647,Z1647⟩,⟨(R u49 Z2590 49),Z7583,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4074,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1180,(R Z5303 u120 120),Z1180,Z1180⟩,⟨Z1843,(R (R Z7080 u16 16) u80 80),Z1843,Z1843⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨Z1346,(R Z5528 u120 120),Z1346,Z1346⟩,⟨Z2074,(R (R Z7400 u16 16) u80 80),Z2074,Z2074⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z954,Z4821,Z954,Z954⟩,⟨(R Z1465 u124 124),Z6350,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),Z7494,(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R u102 Z277 102),Z3858,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1077 93),Z5015,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6834,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u60 Z2646 60),(R Z7647 u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u14 Z470 14),Z4202,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1229,Z5353,Z1229,Z1229⟩,⟨Z1860,Z7125,Z1860,Z1860⟩,(R u106 Z2982 106)⟩,⟨⟨Z601,Z4495,Z601,Z601⟩,⟨Z1368,Z5602,Z1368,Z1368⟩,⟨(R u106 Z2182 106),(R (R Z7419 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z988,(R Z4855 u120 120),Z988,Z988⟩,⟨(R u93 Z1527 93),Z6606,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),Z7513,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z328,Z3881,Z328,Z328⟩,⟨Z1127,Z5210,Z1127,Z1127⟩,⟨Z1789,(R (R Z6933 u16 16) u80 80),Z1789,Z1789⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z7675 u24 24),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z519,Z4262,Z519,Z519⟩,⟨(R u29 Z1255 29),Z5425,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z7240,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,(R u60 Z3060 60)⟩,⟨⟨Z724,(R Z4574 u120 120),Z724,Z724⟩,⟨Z1393,(R Z5698 u120 120),Z1393,Z1393⟩,⟨Z2218,(R (R Z7435 u16 16) u80 80),Z2218,Z2218⟩,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36911 ok36911)
