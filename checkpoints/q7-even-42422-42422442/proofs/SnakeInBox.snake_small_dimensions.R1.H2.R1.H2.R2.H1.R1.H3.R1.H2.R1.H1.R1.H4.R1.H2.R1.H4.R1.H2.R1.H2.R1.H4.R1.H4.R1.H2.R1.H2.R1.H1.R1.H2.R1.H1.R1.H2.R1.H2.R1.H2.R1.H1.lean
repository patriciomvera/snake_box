import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s22876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 1026919682631049348) (lf 1130537657895387172) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614661) (lf 1107976775717814310) (lf 114912455614661) (lf 114912455614661)) (lf 16577847527)) (node (node (lf 1006739467) (lf 109961632350236) (lf 1006739467) (lf 1006739467)) (node (lf 16174817453) (lf 1071986464089030764) (lf 16174817453) (lf 16174817453)) (node (lf 6510223433) (lf 1044943972181147718) (lf 6510223433) (lf 6510223433)) (lf 141303419363561)) (node (node (lf 117110136316053) (lf 1966192) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 9002947931467330224136) (lf 3825639449) (lf 3825639449)) (lf 1108007568553951430) (lf 1693418338862825560)) (node (node (lf 84122774184073) (lf 123158724870216) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 1062930883168370708) (lf 12953575599) (lf 12953575599)) (lf 16980353181) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 1351817) (lf 1130531062167699512) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 1044936275599753272) (lf 1663051) (lf 1663051)) (lf 1080992019110461640)) (node (node (lf 112711552835723) (lf 1294366) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579237) (lf 8707502788712033533960) (lf 31339638579237) (lf 31339638579237)) (node (lf 7718232147) (lf 1071971067906162768) (lf 7718232147) (lf 7718232147)) (lf 16577896691)) (node (node (lf 47832447000599) (lf 131951865233436) (lf 47832447000599) (lf 47832447000599)) (node (lf 516147) (lf 1153003977374351372) (lf 516147) (lf 516147)) (lf 5973385289) (lf 141304224719037)) (node (node (lf 1269907) (lf 1130504670667014152) (lf 1269907) (lf 1269907)) (node (lf 55531042086981) (lf 8560181045397803286550) (lf 55531042086981) (lf 55531042086981)) (lf 123709958095056) (lf 3359023))) (node (node (node (lf 1543577607) (lf 3277173) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 1130537660042870852) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 891820484265033796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057873101)) (node (node (lf 86871016292486) (lf 116560312827956) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424759956) (lf 7231871349203642138632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 1071986461069115480) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706483601589)) (node (node (lf 100615985488019) (lf 9298167914032467279916) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 7674521152677973508110) (lf 2056363) (lf 2056363)) (lf 1810635) (lf 3195139)) (node (node (lf 6375596047) (lf 137998105247756) (lf 6375596047) (lf 6375596047)) (node (lf 1630279) (lf 1153055655092715542) (lf 1630279) (lf 1630279)) (lf 7852597349) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 127550328864795) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 1098986069003272260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584210991)) (node (node (lf 29139004497941) (lf 131954818023496) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 8707745983091911983112) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 1153055660864077932) (lf 1761367) (lf 1761367)) (lf 135805928259798)) (node (node (lf 1677910025) (lf 116560312827956) (lf 1677910025) (lf 1677910025)) (node (lf 12953559197) (lf 8781587005880947834894) (lf 12953559197) (lf 12953559197)) (lf 6510321693) (lf 3162383)) (node (node (lf 6509797401) (lf 137998776336406) (lf 6509797401) (lf 6509797401)) (node (lf 48933703852103) (lf 9076734923155465437220) (lf 48933703852103) (lf 48933703852103)) (lf 16443547845) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 1324114369164140550) (lf 1130511269750145062) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 114912455614601) (lf 7674728341350577111096) (lf 114912455614601) (lf 114912455614601)) (lf 16577781927)) (node (node (lf 13624254603) (lf 131951865233436) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 1108015261108060268) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 1107994367903858758) (lf 62127843418185) (lf 62127843418185)) (lf 17248952559)) (node (node (lf 117110136283269) (lf 6715425574329711493144) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 1062924286098604040) (lf 12416639157) (lf 12416639157)) (lf 1108007568553853078) (lf 1024123)) (node (node (lf 828746454143238280) (lf 9298167931624653324364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 9076861015148939018260) (lf 12819226783) (lf 12819226783)) (lf 778327) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 1908921) (lf 1130537659237564472) (lf 1908921) (lf 1908921)) (node (lf 13758980235) (lf 1107986671322464312) (lf 13758980235) (lf 13758980235)) (lf 15906726091)) (node (node (lf 774704907278172292) (lf 112161729380396) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 666607517547266056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 8707908152260916215888) (lf 16309215443) (lf 16309215443)) (lf 16577880243)) (node (node (lf 84023517438318590189256710) (lf 8264961087021922041886) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564861) (lf 882782498684698636) (lf 1564861) (lf 1564861)) (lf 5973286937) (lf 9335178535360133824700)) (node (node (lf 4093878285) (lf 936833943771676680) (lf 4093878285) (lf 4093878285)) (node (lf 11953940565911115702276) (lf 9076734915458884042774) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 140752589652176) (lf 3424565))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 1130531063107223622) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871749) (lf 9002902928456405270596) (lf 130305886871749) (lf 130305886871749)) (lf 139104396091597)) (node (node (lf 783713206178758790) (lf 1474612) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1499191) (lf 8707610875103090622472) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 1108016358136594520) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 134705544077493)) (node (node (lf 118209782210711) (lf 8265096203806836424750) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 8560117990604973473806) (lf 4362575925) (lf 4362575925)) (lf 1827019) (lf 3482023)) (node (node (lf 855771350710796430) (lf 1130511268139532302) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 118210990497927) (lf 828752497295687716) (lf 118210990497927) (lf 118210990497927)) (lf 7315693637) (lf 3440961))) (node (node (node (lf 1188963496369373188) (lf 98966247473176) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040583343) (lf 129752774836312) (lf 16040583343) (lf 16040583343)) (node (lf 5436399631) (lf 9003056050843736145988) (lf 5436399631) (lf 5436399631)) (lf 1080995317913796782)) (node (node (lf 83418980840614172431630340) (lf 131955086458956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 1153029265873731592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 65426915254295) (lf 135805122822326)) (node (node (lf 48929945346057) (lf 105565330604086) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091061) (lf 1071934784022446094) (lf 16980091061) (lf 16980091061)) (lf 8389369933) (lf 3522835)) (node (node (lf 1297089471254331416) (lf 1130538756467507222) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 48933166964745) (lf 8781713118765142343716) (lf 48933166964745) (lf 48933166964745)) (lf 7449944167) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 1062940781927301158) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 891813887195267128) (lf 128106595131529) (lf 128106595131529)) (lf 7584161893)) (node (node (lf 7453250302387237781643) (lf 98966650126366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717969971) (lf 1108016358472204398) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353741) (lf 9076843028238220197958) (lf 132506252353741) (lf 132506252353741)) (lf 141303419347153)) (node (node (lf 7822230218758660702340) (lf 116558433779736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 140746615881736) (lf 12416639129) (lf 12416639129)) (lf 5973401685) (lf 2056427)) (node (node (lf 101165338640520) (lf 123159530176596) (lf 101165338640520) (lf 101165338640520)) (node (lf 17248559295) (lf 1153012774138593302) (lf 17248559295) (lf 17248559295)) (lf 15101321375) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 1130517868833275972) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 1153049060304551992) (lf 42336231399437) (lf 42336231399437)) (lf 1941613)) (node (node (lf 7527046286980775231620) (lf 138550008840236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 675614716802023432) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 9076861048134287851600) (lf 1744981) (lf 1744981)) (lf 8389566549)) (node (node (lf 100615582834835) (lf 116558836432926) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 8560226075896518934540) (lf 2056381) (lf 2056381)) (lf 761883) (lf 141303419248833)) (node (node (lf 121506572181645) (lf 1130531058946473992) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 1071939182068957206) (lf 117111478853765) (lf 117111478853765)) (lf 1925349) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 15906218149) (lf 1130537660177088582) (lf 15906218149) (lf 15906218149)) (node (lf 114912724033677) (lf 8560226106682844512324) (lf 114912724033677) (lf 114912724033677)) (lf 9298240007368016167116)) (node (node (lf 82814444134824463330082835) (lf 1490998) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 7674674271766769500168) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 9003074085033454960744) (lf 121510330671253) (lf 121510330671253)) (lf 1103514964915290292)) (node (node (lf 7896026205551489900690) (lf 8264961099116549947444) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 882783598196326414) (lf 4094074925) (lf 4094074925)) (lf 2056403) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 1071934784895041550) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 126457260597382) (lf 7674737337554715590692) (lf 126457260597382) (lf 126457260597382)) (lf 6778560549) (lf 3547567))) (node (node (node (lf 1188989885655097348) (lf 116558433779736) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1433773) (lf 138005219033176) (lf 1433773) (lf 1433773)) (node (lf 7449665551) (lf 9076861041537218084932) (lf 7449665551) (lf 7449665551)) (lf 131407344877742)) (node (node (lf 99516339626131) (lf 138552693194836) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 8707754990291166740488) (lf 1515577) (lf 1515577)) (lf 103367511405016791359471638) (lf 7986913337)) (node (node (lf 5972893717) (lf 131953610063926) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 675621313871790100) (lf 1564735) (lf 1564735)) (lf 15101305037) (lf 3490073)) (node (node (lf 29140078338053) (lf 1130511269615927332) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 7674728331454972461094) (lf 44535120437257) (lf 44535120437257)) (lf 7449927719) (lf 3457359)))) (node (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 1130511270958104632) (lf 1368201) (lf 1368201)) (node (lf 8560226109437932765320) (lf 8560226100085774745656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638257865)) (node (node (lf 9887797112474035109892) (lf 116558836432926) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 140754334679156) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430988) (lf 1153051260267364422) (lf 131956429430988) (lf 131956429430988)) (lf 17248952553)) (node (node (lf 17044108140563) (lf 6641602571436743295004) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526425) (lf 8781713103371979554824) (lf 12953526425) (lf 12953526425)) (lf 5973401625) (lf 14020088513050675216444)) (node (node (lf 253979) (lf 138553498501216) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 1153022669743390742) (lf 1613893) (lf 1613893)) (lf 12986944728738600517712) (lf 3440941))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 1130531062973005892) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 9076897063737167347768) (lf 59928551661581) (lf 59928551661581)) (lf 68727060930605)) (node (node (lf 9961448981879698046982) (lf 138550143057966) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702859460757) (lf 7305649318299359805448) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 1071984262045827160) (lf 64327403610181) (lf 64327403610181)) (lf 68727329169461)) (node (node (lf 118208171548823) (lf 100067101294636) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466539) (lf 9076861010750892507148) (lf 1466539) (lf 1466539)) (lf 1007699) (lf 1157563658807279808)) (node (node (lf 990895282651873420) (lf 1130538755527983112) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954875284611965060) (lf 9076843001849941131286) (lf 954875284611965060) (lf 954875284611965060)) (lf 1990891) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 138002668650576) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1153035866970128452) (lf 130305886822541) (lf 130305886822541)) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 7305793433487435923464) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 1153056760107286632) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7986896951)) (node (node (lf 1253401) (lf 7822320306140008218676) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 891790797451083790) (lf 8389107757) (lf 8389107757)) (lf 9224371956932425629850) (lf 3326217)) (node (node (lf 4362330137) (lf 1130531059751780372) (lf 4362330137) (lf 4362330137)) (node (lf 44535120453701) (lf 8560226089090658467876) (lf 44535120453701) (lf 44535120453701)) (lf 15638241445) (lf 3293509))) (node (node (node (lf 110511187370117) (lf 1245208) (lf 110511187370117) (lf 110511187370117)) (node (lf 1974447) (lf 1130534363923857512) (lf 1974447) (lf 1974447)) (node (lf 1712209) (lf 8560226107782356140102) (lf 1712209) (lf 1712209)) (lf 1657386792662171728)) (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558553) (lf 936823495189987336) (lf 35737953558553) (lf 35737953558553)) (lf 135804116164759) (lf 7852597337)) (node (node (lf 5972893705) (lf 116561118134336) (lf 5972893705) (lf 5972893705)) (node (lf 4228309039) (lf 9002839851673342902292) (lf 4228309039) (lf 4228309039)) (lf 16980353237) (lf 3359007)) (node (node (lf 1315106070263537668) (lf 1130517866685792292) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57730333810761) (lf 9076689888258703278118) (lf 57730333810761) (lf 57730333810761)) (lf 16040927463) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 1130538757407031332) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 8707908129171172032550) (lf 128106595147973) (lf 128106595147973)) (lf 16040911047)) (node (node (lf 80396297311661228071944203) (lf 112160655638556) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1974465) (lf 1130534364192292972) (lf 1974465) (lf 1974465)) (node (lf 7583965257) (lf 1062958370959065158) (lf 7583965257) (lf 7583965257)) (lf 132507192074449)) (node (node (lf 99516339626117) (lf 2064508) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543129) (lf 9076734907762302648328) (lf 4362543129) (lf 4362543129)) (lf 999917328870719638) (lf 1693418338862694456)) (node (node (lf 101715094462613) (lf 131954818023496) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 1098959680724205588) (lf 12953575583) (lf 12953575583)) (lf 6510338135) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 1908901) (lf 1062950677531951160) (lf 1908901) (lf 1908901)) (node (lf 630859) (lf 1062950674377670712) (lf 630859) (lf 630859)) (lf 7449976939)) (node (node (lf 95118293049477) (lf 98967589650476) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 8781289765007005958152) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 1098992666073038928) (lf 14430150867) (lf 14430150867)) (lf 16443662547)) (node (node (lf 30238650327059) (lf 138548935098396) (lf 30238650327059) (lf 30238650327059)) (node (lf 516139) (lf 7674584201973245181964) (lf 516139) (lf 516139)) (lf 5973385241) (lf 139104664527037)) (node (node (lf 1269899) (lf 882790748243132424) (lf 1269899) (lf 1269899)) (node (lf 11953868503918762827780) (lf 1153030366324899862) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 140752589668572) (lf 3408175))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 33538124849165) (lf 1130538759554515012) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 8560181070686570725444) (lf 114912724082885) (lf 114912724082885)) (lf 139104127639757)) (node (node (lf 95667109314694) (lf 123157382692916) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 7305658325498614562824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 1099008059235991640) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664461525)) (node (node (lf 118208171532435) (lf 8265006131814288850990) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 7674584203072756809742) (lf 2056347) (lf 2056347)) (lf 2056413) (lf 3219847)) (node (node (lf 34636696838159) (lf 1130531059214909452) (lf 34636696838159) (lf 34636696838159)) (node (lf 5839069255) (lf 1153056754604359702) (lf 5839069255) (lf 5839069255)) (lf 7047258181) (lf 3350935))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 127553751547992) (lf 11745452175) (lf 11745452175)) (node (lf 8707854107422429315212) (lf 1107993268392230980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449960495)) (node (node (lf 46731190542357) (lf 1638472) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 8781532959386884407304) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 1153056760375722092) (lf 48934106587207) (lf 48934106587207)) (lf 135805928259766)) (node (node (lf 3825410071) (lf 9298167918430513791028) (lf 3825410071) (lf 3825410071)) (node (lf 16980123837) (lf 9002947934765865107470) (lf 16980123837) (lf 16980123837)) (lf 6241820749) (lf 3211535)) (node (node (lf 6510092317) (lf 1130531059885998102) (lf 6510092317) (lf 6510092317)) (node (lf 57729796874311) (lf 1153035864822644772) (lf 57729796874311) (lf 57729796874311)) (lf 16443547813) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 1130512369261789222) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595147913) (lf 882806687940509752) (lf 128106595147913) (lf 128106595147913)) (lf 15503777959)) (node (node (lf 11476787339) (lf 138548935098396) (lf 11476787339) (lf 11476787339)) (node (lf 3557187603) (lf 1108015258960576620) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192781) (lf 140750776631366) (lf 62128917192781) (lf 62128917192781)) (lf 16175194321)) (node (node (lf 6641530511650192507012) (lf 7379508360984463310872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 1071931485487562760) (lf 101717107974297) (lf 101717107974297)) (lf 9076798001593970114710) (lf 1007723)) (node (node (lf 84122707067016) (lf 138552156323916) (lf 84122707067016) (lf 84122707067016)) (node (lf 864796144030826654) (lf 7674584207470803320854) (lf 864796144030826654) (lf 864796144030826654)) (lf 6376054815) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 1908873) (lf 1130538758749208632) (lf 1908873) (lf 1908873)) (node (lf 128656552321162) (lf 8707908139066776682552) (lf 128656552321162) (lf 128656552321162)) (lf 15906726059)) (node (node (lf 918820095354028164) (lf 116559775957036) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 8707529810309797806088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 9003056057440805912656) (lf 14430134419) (lf 14430134419)) (lf 16309182643)) (node (node (lf 84023517546404981246148614) (lf 8855256897381701435422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 891789697939456012) (lf 1548467) (lf 1548467)) (lf 778333) (lf 141304224686305)) (node (node (lf 6241361933) (lf 85221278679048) (lf 6241361933) (lf 6241361933)) (node (lf 117111747322053) (lf 1153035863883120662) (lf 117111747322053) (lf 117111747322053)) (lf 843877) (lf 3522869))) (node (node (node (lf 4764917767) (lf 3506553) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 1062958374113345606) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 9076689904751377694788) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091565)) (node (node (lf 1204243) (lf 112162400469046) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 9076545756577952743432) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470319301) (lf 1108019656671527000) (lf 134704470319301) (lf 134704470319301)) (lf 1135041812513980628)) (node (node (lf 118209782145159) (lf 117659421818926) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 9076626824669780443150) (lf 4362575917) (lf 4362575917)) (lf 2056415) (lf 3514795)) (node (node (lf 999886538786652302) (lf 137998239465486) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 127008023044231) (lf 7305793448880598712356) (lf 127008023044231) (lf 127008023044231)) (lf 7315693605) (lf 3473729))) (node (node (node (lf 1188989884648439812) (lf 100065759117336) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16040452239) (lf 138004547862616) (lf 16040452239) (lf 16040452239)) (node (lf 7449747471) (lf 9076843027138708570180) (lf 7449747471) (lf 7449747471)) (lf 1080995317913796782)) (node (node (lf 86321931657363) (lf 138552156323916) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 7674737322161552801800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 65426780905495) (lf 1112522164304265398)) (node (node (lf 48932092846103) (lf 7896107283534492270646) (lf 48932092846103) (lf 48932092846103)) (node (lf 12684992669) (lf 1107963581578280974) (lf 12684992669) (lf 12684992669)) (lf 6241755165) (lf 3195157)) (node (node (lf 1297089473536049176) (lf 140754333909014) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 57729259986953) (lf 9076861023945032040484) (lf 57729259986953) (lf 57729259986953)) (lf 7047274567) (lf 3490125)))) (node (node (node (node (lf 80273610948740) (lf 3539291) (lf 80273610948740) (lf 80273610948740)) (node (lf 1035927981531652230) (lf 1130537658029604902) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035209) (lf 8560181064089500958776) (lf 128107132035209) (lf 128107132035209)) (lf 7584161865)) (node (node (lf 1155085) (lf 100066161770526) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 1130538762373087342) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 1153049061244076102) (lf 132506252353737) (lf 132506252353737)) (lf 17248952557)) (node (node (lf 7822230220957683957892) (lf 117657945423896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 8707908112678497615880) (lf 12953526453) (lf 12953526453)) (lf 6510288983) (lf 2072701)) (node (node (lf 101165338624136) (lf 138552693194836) (lf 101165338624136) (lf 101165338624136)) (node (lf 17248559293) (lf 828744800714293270) (lf 17248559293) (lf 17248559293)) (lf 14967038111) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3359083) (lf 11074117765) (lf 11074117765)) (node (lf 7181033515) (lf 107762542116932) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 8781713129760258621496) (lf 59928820162629) (lf 59928820162629)) (lf 62129722712141)) (node (node (lf 918828892453707908) (lf 1409068) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103916265447573) (lf 8707538817509052563464) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 1153051260938453072) (lf 48933972369477) (lf 48933972369477)) (lf 8389566517)) (node (node (lf 118207768879251) (lf 123155906297886) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 1153035863212032012) (lf 1564851) (lf 1564851)) (lf 778323) (lf 141304157569248)) (node (node (lf 846763051944411276) (lf 1062934733338279944) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377247941) (lf 1107967979624792086) (lf 125908377247941) (lf 125908377247941)) (lf 1990885) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 1130538759688732742) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323533) (lf 8707800059272789360708) (lf 130306155323533) (lf 130306155323533)) (lf 9298240007368016167084)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 828737104132898824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 9076861061328427384936) (lf 134704470204565) (lf 134704470204565)) (lf 1135041811574325428)) (node (node (lf 7896026202252887867526) (lf 7822284277342989189172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 8560172033800502018062) (lf 4094074909) (lf 4094074909)) (lf 1728667) (lf 3227913)) (node (node (lf 2080612377) (lf 140747018821646) (lf 2080612377) (lf 2080612377)) (node (lf 1035945575462789254) (lf 891802892078989348) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906709733) (lf 3178821))) (node (node (node (lf 10268778631) (lf 117657945423896) (lf 10268778631) (lf 10268778631)) (node (lf 12953444525) (lf 17181925464) (lf 12953444525) (lf 12953444525)) (node (lf 12322920488879407054918) (lf 1153051260133146692) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1974385)) (node (node (lf 117108525670547) (lf 1736788) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558581) (lf 9002902895471056437256) (lf 35737953558581) (lf 35737953558581)) (lf 103367511432038939215052822) (lf 7986815065)) (node (node (lf 31337759285257) (lf 138550679928886) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 7674584206371291693076) (lf 4362592311) (lf 4362592311)) (lf 16980386013) (lf 3522841)) (node (node (lf 55528894341157) (lf 891802896575283236) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 882796792335859750) (lf 57730333745221) (lf 57730333745221)) (lf 7986798663) (lf 3490127)))) (node (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 1908903) (lf 1130512370469748792) (lf 1908903) (lf 1908903)) (node (lf 1044945627757707400) (lf 8707800052675719594040) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175145189)) (node (node (lf 9887797121270128132100) (lf 123155906297886) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 140754334695542) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430984) (lf 1153056757825585222) (lf 131956429430984) (lf 131956429430984)) (lf 16175145169)) (node (node (lf 30238247673875) (lf 100066027552796) (lf 30238247673875) (lf 30238247673875)) (node (lf 864792845495992472) (lf 9003074032256896827400) (lf 864792845495992472) (lf 864792845495992472)) (lf 53332287332425) (lf 14020088513050138345532)) (node (node (lf 221195) (lf 138554572243056) (lf 221195) (lf 221195)) (node (lf 46734412161093) (lf 1153029266813255702) (lf 46734412161093) (lf 46734412161093)) (lf 141302345490641) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 1062957274601717828) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 1153055657374416952) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129722466349)) (node (node (lf 96217938911371) (lf 1425454) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 7674584199774221926408) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 1099005860212703320) (lf 48933972254741) (lf 48933972254741)) (lf 112434676543674628493180980)) (node (node (lf 100615582834823) (lf 105564659515436) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466523) (lf 9076870017950147264524) (lf 1466523) (lf 1466523)) (lf 104576584825608356753915930) (lf 141303352131776)) (node (node (lf 8117414155484147122316) (lf 140754333794312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878649892996) (lf 1153049058022850582) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 133056612319460) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 1044949473161969744) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 1044942872669519940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007367613317292)) (node (node (lf 14161207443) (lf 1572928) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 7674728314962298044424) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 9003083094431732973676) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7986667575)) (node (node (lf 1677910037) (lf 8265042163909842763828) (lf 1677910037) (lf 1677910037)) (node (lf 8389107741) (lf 8560181040999756775438) (lf 8389107741) (lf 8389107741)) (lf 6510321749) (lf 3391755)) (node (node (lf 6509813785) (lf 1062934734143586324) (lf 6509813785) (lf 6509813785)) (node (lf 48933166964805) (lf 8707800041680603316260) (lf 48933166964805) (lf 48933166964805)) (lf 16443613413) (lf 3342661))) (node (node (node (lf 13490004101) (lf 86871887822876) (lf 13490004101) (lf 13490004101)) (node (lf 16174817455) (lf 1130537662458789992) (lf 16174817455) (lf 16174817455)) (node (lf 5436448841) (lf 8707800060372300988486) (lf 5436448841) (lf 5436448841)) (lf 1657386792662138960)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543159) (lf 8560226073697495678984) (lf 4362543159) (lf 4362543159)) (lf 135804653068487) (lf 7852597305)) (node (node (lf 5973155865) (lf 123158187999296) (lf 5973155865) (lf 5973155865)) (node (lf 4228309023) (lf 891794095985967124) (lf 4228309023) (lf 4228309023)) (lf 14832803997) (lf 3408159)) (node (node (lf 12148121765) (lf 137999715860516) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 936839987864404006) (lf 48933703852041) (lf 48933703852041)) (lf 16577798375) (lf 3539285))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3490135) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324087980348203014) (lf 140754334023716) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 110514274869385) (lf 9076861025044543668262) (lf 110514274869385) (lf 110514274869385)) (lf 16040911015)) (node (node (lf 9597722763) (lf 116558702215196) (lf 9597722763) (lf 9597722763)) (node (lf 131954281660588) (lf 1099008061853302892) (lf 131954281660588) (lf 131954281660588)) (node (lf 7584096337) (lf 1071965570348023878) (lf 7584096337) (lf 7584096337)) (lf 16175194345)) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511056563710617616408) (lf 1153035862943596552) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 1108007568553951382) (lf 1693418338057388088)) (node (node (lf 101715094462601) (lf 9298113888429124780108) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 1107966880113164308) (lf 12819292335) (lf 12819292335)) (lf 794719) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 1130533261190987832) (lf 12416491657) (lf 12416491657)) (node (lf 7181279307) (lf 1071957873766629432) (lf 7181279307) (lf 7181279307)) (lf 109412288176133265261412394)) (node (node (lf 112710479093893) (lf 105564659515436) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 5534689829625983565832) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 1107999865461997648) (lf 16309199059) (lf 16309199059)) (lf 16443662515)) (node (node (lf 47830836371463) (lf 8264925058224903012382) (lf 47830836371463) (lf 47830836371463)) (node (lf 417835) (lf 828739303156154380) (lf 417835) (lf 417835)) (lf 6510288969) (lf 9445872513900345000124)) (node (node (lf 1286173) (lf 1130511267736879112) (lf 1286173) (lf 1286173)) (node (lf 11953940561512800755716) (lf 936831191771381782) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1153045214564942032) (lf 3506479))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 140754334285892) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 8707755023276515573828) (lf 130306155323595) (lf 130306155323595)) (lf 139104127639725)) (node (node (lf 95668115988618) (lf 131953475846196) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857884217955877012) (lf 7674593206973476683784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 1108015258624950360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461493)) (node (node (lf 100615985488007) (lf 109962840309806) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 7674674275065304383502) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1810587) (lf 3293443)) (node (node (lf 52228882882575) (lf 1062934733606715404) (lf 52228882882575) (lf 52228882882575)) (node (lf 12027736550504451858438) (lf 7674593222366639472676) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7047258149) (lf 3375425))) (node (node (node (lf 40133852209159) (lf 86871619387416) (lf 40133852209159) (lf 40133852209159)) (node (lf 11745419407) (lf 127551604064344) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898083468) (lf 140750642413636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449927727)) (node (node (lf 46732801155093) (lf 116561923440716) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 9002893888271801679880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 1153056760912593012) (lf 65426915254343) (lf 65426915254343)) (lf 135805928128694)) (node (node (lf 5972893719) (lf 138550545711156) (lf 5972893719) (lf 5972893719)) (node (lf 12685058221) (lf 1044913185855569934) (lf 12685058221) (lf 12685058221)) (lf 8389369941) (lf 3244303)) (node (node (lf 6510092313) (lf 1062934734277804054) (lf 6510092313) (lf 6510092313)) (node (lf 44535120453641) (lf 1044925280483475492) (lf 44535120453641) (lf 44535120453641)) (lf 15369543845) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 137999850078246) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035269) (lf 8560172056890246201400) (lf 128107132035269) (lf 128107132035269)) (lf 9076870068535266164902)) (node (node (lf 13624270987) (lf 1277980) (lf 13624270987) (lf 13624270987)) (node (lf 7717953587) (lf 1130538762238869612) (lf 7717953587) (lf 7717953587)) (node (lf 123709085556937) (lf 8707908146763358076998) (lf 123709085556937) (lf 123709085556937)) (lf 141303419347177)) (node (node (lf 7822122132367603810436) (lf 8855337958876459368472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526455) (lf 1098953083654438920) (lf 12953526455) (lf 12953526455)) (lf 53332287348821) (lf 2072827)) (node (node (lf 101165338640532) (lf 117661971955796) (lf 101165338640532) (lf 101165338640532)) (node (lf 1581121) (lf 1153011674626949142) (lf 1581121) (lf 1581121)) (lf 778271) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 15637880969) (lf 140754334187576) (lf 15637880969) (lf 15637880969)) (node (lf 1679437) (lf 9003056044246666379320) (lf 1679437) (lf 1679437)) (lf 15772246187)) (node (node (lf 918828891447050372) (lf 123156845821996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 6124994647185017716744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 9076843033735778336848) (lf 16309182611) (lf 16309182611)) (lf 2007157)) (node (node (lf 84023517546408279848181766) (lf 9297978755151535980574) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548459) (lf 9076689873965052117004) (lf 1548459) (lf 1548459)) (lf 761939) (lf 141304224686273)) (node (node (lf 85837127663780156267462668) (lf 137997836812296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 1044917583902081046) (lf 112713432342661) (lf 112713432342661)) (lf 1594336947366314084) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 95119232770189) (lf 1130533262130511942) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 1153030369411907652) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590605)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 7231952413996934955016) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 140753863868504) (lf 117112149942421) (lf 117112149942421)) (lf 1135041812513980596)) (node (node (lf 6715326495144419672198) (lf 138550143057966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575901) (lf 7305793436785970806798) (lf 4362575901) (lf 4362575901)) (lf 1826971) (lf 3547567)) (node (node (lf 999903581552459926) (lf 1130531059349127182) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126458200129735) (lf 7674728330355460833316) (lf 126458200129735) (lf 126458200129735)) (lf 7852564549) (lf 3506497))) (node (node (node (lf 9740205143286557491204) (lf 105563317338136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384938639) (lf 138004682096728) (lf 131403384938639) (lf 131403384938639)) (node (lf 5033746447) (lf 1153049061109858372) (lf 5033746447) (lf 5033746447)) (lf 131957436268718)) (node (node (lf 99516071190675) (lf 1671244) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 891787498916200456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 103366625961301253300994070) (lf 7986913385)) (node (node (lf 1677893641) (lf 116560447045686) (lf 1677893641) (lf 1677893641)) (node (lf 16980091053) (lf 9076842997451894620174) (lf 16980091053) (lf 16980091053)) (lf 8389369885) (lf 3162391)) (node (node (lf 1297089473536032792) (lf 1130494776941264932) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 48933703852101) (lf 828753596807315494) (lf 48933703852101) (lf 48933703852101)) (lf 7047274535) (lf 3539277)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 1368229) (lf 1130538757541249062) (lf 1368229) (lf 1368229)) (node (lf 1044949476249747652) (lf 1153030368606601272) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13282160193960349040712)) (node (node (lf 42334217674763) (lf 105563719991326) (lf 42334217674763) (lf 42334217674763)) (node (lf 12148170899) (lf 140754334629998) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 8781713137456840015942) (lf 123159329734856) (lf 123159329734856)) (lf 16175177937)) (node (node (lf 7822230220957885309060) (lf 131951596797976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288703129) (lf 9076842994153359736840) (lf 106115288703129) (lf 106115288703129)) (lf 53332287348761) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (node (lf 17248559289) (lf 8781478923887937257494) (lf 17248559289) (lf 17248559289)) (lf 1843297) (lf 3375405))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 138001863344196) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 9003074058645175894072) (lf 44535388872717) (lf 44535388872717)) (lf 68726792478765)) (node (node (lf 1171471) (lf 98967723868206) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 8781325793804024987656) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 9076897076931306881104) (lf 46734814781461) (lf 46734814781461)) (lf 7852564533)) (node (node (lf 87421443301511) (lf 138549069316126) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 1062926485121859596) (lf 1564843) (lf 1564843)) (lf 778315) (lf 141304157569216)) (node (node (lf 990878240020267148) (lf 1130533257969762312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 140747555405846) (lf 117111747289221) (lf 117111747289221)) (lf 1925351) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 15906218125) (lf 140754334302278) (lf 15906218125) (lf 15906218125)) (node (lf 130306960629957) (lf 8781587035567761784900) (lf 130306960629957) (lf 130306960629957)) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 8707691939896383438856) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653364932) (lf 9076897090125446414440) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023543)) (node (node (lf 7896026205551489900678) (lf 8265006135112823734324) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107765) (lf 8781532962685419290638) (lf 8389107765) (lf 8389107765)) (lf 2056395) (lf 3260681)) (node (node (lf 4362330141) (lf 1130504671472320532) (lf 4362330141) (lf 4362330141)) (node (lf 126458200121478) (lf 9076689887159191650340) (lf 126458200121478) (lf 126458200121478)) (lf 16443580645) (lf 3195205))) (node (node (node (lf 110511187370119) (lf 131951596797976) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174669997) (lf 1062977065811017832) (lf 16174669997) (lf 16174669997)) (node (lf 12322848423588385046542) (lf 1153056757691367492) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 62129856946281)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813337) (lf 9076689871766028861448) (lf 31339772813337) (lf 31339772813337)) (lf 135804116164807) (lf 7986815033)) (node (node (lf 48929945329673) (lf 112163071557696) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 828743701202665492) (lf 4362592303) (lf 4362592303)) (lf 15101304989) (lf 3490077)) (node (node (lf 1315079681447600132) (lf 1130512369127571492) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 48933166948361) (lf 891803991590617126) (lf 48933166948361) (lf 48933166948361)) (lf 7986798631) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 1130517868027969592) (lf 15637880999) (lf 15637880999)) (node (lf 1044949476249747592) (lf 9002947957855609290808) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15638241481)) (node (node (lf 95118293049483) (lf 131951999451166) (lf 95118293049483) (lf 95118293049483)) (node (lf 1089971177462849682) (lf 9076428662987640897544) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5839167571) (lf 1044949469739286608) (lf 5839167571) (lf 5839167571)) (lf 17248952529)) (node (node (lf 30238650343447) (lf 7822338307344378200092) (lf 30238650343447) (lf 30238650343447)) (node (lf 499763) (lf 9076861008551869251592) (lf 499763) (lf 499763)) (lf 6510288981) (lf 114852565098911132447113276)) (node (node (lf 1286299) (lf 129752774959212) (lf 1286299) (lf 1286299)) (node (lf 55531042054213) (lf 7674737329858134196246) (lf 55531042054213) (lf 55531042054213)) (lf 141302345474257) (lf 3506477))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438154) (lf 1130533261996294212) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827885064449117683724) (lf 1153056756886061112) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 68726792233005)) (node (node (lf 96217938911367) (lf 100067638165556) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 738665111585325064) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995510293) (lf 1108013059601662040) (lf 51132995510293) (lf 51132995510293)) (lf 139104664576213)) (node (node (lf 118207768879239) (lf 8265060173910305767468) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 9076897039547911536652) (lf 2056371) (lf 2056371)) (lf 1827037) (lf 3162371)) (node (node (lf 1302559) (lf 1130504670935449612) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404100) (lf 9076861016248450646038) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1876069) (lf 3440955))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 34637770711055) (lf 1130531063778312272) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 1062957271447437380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 112163608428616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 882780299661443080) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 9076870070726705397868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 135805995245751)) (node (node (lf 13745439023113) (lf 112162266251316) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 936826793724870670) (lf 12953559221) (lf 12953559221)) (lf 6510321741) (lf 3195149)) (node (node (lf 6510092319) (lf 1130494776001740822) (lf 6510092319) (lf 6510092319)) (node (lf 57729259987013) (lf 8781587017975575740452) (lf 57729259987013) (lf 57729259987013)) (lf 15906676933) (lf 3162439))) (node (node (node (lf 13490135177) (lf 98966515908636) (lf 13490135177) (lf 13490135177)) (node (lf 1581229) (lf 1130538761970434152) (lf 1581229) (lf 1581229)) (node (lf 6510223437) (lf 9002947965552190685254) (lf 6510223437) (lf 6510223437)) (lf 1657386792527921232)) (node (node (lf 99516071190661) (lf 1835104) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655833) (lf 8707800026287440527368) (lf 3825655833) (lf 3825655833)) (lf 122609976533143) (lf 7852466233)) (node (node (lf 48932092846089) (lf 131954281152576) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228243487) (lf 936830092259754004) (lf 4228243487) (lf 4228243487)) (lf 16980353229) (lf 3490079)) (node (node (lf 12148056197) (lf 1130531060825522212) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 1044926379995103270) (lf 57729796874249) (lf 57729796874249)) (lf 15638257863) (lf 3359063))))) (node (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (node (lf 1324114368627269638) (lf 1130504672680280102) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128107132035271) (lf 7305793459875714990136) (lf 128107132035271) (lf 128107132035271)) (lf 16577781959)) (node (node (lf 11476770955) (lf 123155772080156) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1108015258624950299) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1098987168514900038) (lf 53331750395977) (lf 53331750395977)) (lf 141303419363537)) (node (node (lf 117110136348821) (lf 6715326495137909162008) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 1044909887320686600) (lf 106115288719541) (lf 106115288719541)) (lf 1108003719927611542) (lf 1693417238545760312)) (node (node (lf 101715094446217) (lf 8855446073854818779212) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292319) (lf 8707908119275567382548) (lf 12819292319) (lf 12819292319)) (lf 6510338079) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 1515657) (lf 1130534360702631992) (lf 1515657) (lf 1515657)) (node (lf 15772262603) (lf 1098979471933505592) (lf 15772262603) (lf 15772262603)) (lf 16040960235)) (node (node (lf 112711552966797) (lf 109962706092076) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 6789068426640514777096) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 140751447720016) (lf 14295916691) (lf 14295916691)) (lf 16577880275)) (node (node (lf 47832447049751) (lf 95668115193886) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 7674728317161321299980) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6510288921) (lf 9445872513899808129212)) (node (node (lf 1946329101) (lf 1130512367248523272) (lf 1946329101) (lf 1946329101)) (node (lf 11953940565910847266820) (lf 8560226081394077073430) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 140752589668560) (lf 3391797))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 138001997561926) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724082829) (lf 8781541999571487998020) (lf 114912724082829) (lf 114912724082829)) (lf 132507057823949)) (node (node (lf 95668115988614) (lf 138550545711156) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424645268) (lf 747672310840082440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 140753326932056) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664330421)) (node (node (lf 118208171532423) (lf 8265060175009817395246) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 828740402667782158) (lf 1548349) (lf 1548349)) (lf 1827027) (lf 3449251)) (node (node (lf 86441664369572064459407374) (lf 1130504671069667342) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 127008023060679) (lf 7674674287159932289060) (lf 127008023060679) (lf 127008023060679)) (lf 7852630117) (lf 3408193))) (node (node (node (lf 40133852209157) (lf 95667712540696) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040452263) (lf 138004279394392) (lf 16040452263) (lf 16040452263)) (node (lf 7449747527) (lf 8707908145663846449220) (lf 7449747527) (lf 7449747527)) (lf 131957436268774)) (node (node (lf 46732801187861) (lf 123158993305676) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 9076680864566774104072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 48934106488855) (lf 1112522164304265398)) (node (node (lf 31337759301641) (lf 8265006136212335362102) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 1062927584633487374) (lf 12685058205) (lf 12685058205)) (lf 6241820701) (lf 3424531)) (node (node (lf 1297071879068287000) (lf 1107967979960582166) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 57730333745223) (lf 1107975676206186532) (lf 57730333745223) (lf 57730333745223)) (lf 1892455) (lf 3440973)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 1130531060959739942) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 7674737348549831868472) (lf 114912455598217) (lf 114912455598217)) (lf 1908841)) (node (node (lf 13624500363) (lf 95668115193886) (lf 13624500363) (lf 13624500363)) (node (lf 3691405331) (lf 140754334613612) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579145) (lf 8781695123058330501190) (lf 132505178579145) (lf 132505178579145)) (lf 16175177961)) (node (node (lf 7822230220957885309074) (lf 112160387203096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719513) (lf 1107960283043397640) (lf 106115288719513) (lf 106115288719513)) (lf 48934106603593) (lf 2056435)) (node (node (lf 828746454143238280) (lf 9298167936022699835476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047702584) (lf 7305658333195195957270) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15101321431) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279761125512) (lf 1130512371275055172) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928551710789) (lf 9076843020541638803512) (lf 59928551710789) (lf 59928551710789)) (lf 9224444023324234301610)) (node (node (lf 918828892453707914) (lf 131952938975276) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973740181) (lf 7305586267904576503816) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771796639890) (lf 1153049061915164752) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7852679221)) (node (node (lf 87421443301523) (lf 100066161770526) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 936825694213242892) (lf 1548443) (lf 1548443)) (lf 761931) (lf 141304224555201)) (node (node (lf 103914386137229) (lf 1044920334828765192) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377215173) (lf 1062931982679998486) (lf 125908377215173) (lf 125908377215173)) (lf 1892581) (lf 3408183))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 1130534361642156102) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323589) (lf 936856480538820676) (lf 130306155323589) (lf 130306155323589)) (lf 139104127590573)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508519) (lf 7305739390291907379208) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 140753998102616) (lf 134705007206597) (lf 134705007206597)) (lf 1135041812513849524)) (node (node (lf 7895918115861830975622) (lf 7896026217641687826484) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389140541) (lf 7674728318260832927758) (lf 8389140541) (lf 8389140541)) (lf 1728715) (lf 3178761)) (node (node (lf 999903581552459918) (lf 1062934733740933134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117661167575174) (lf 882795692824231972) (lf 117661167575174) (lf 117661167575174)) (lf 7852564517) (lf 3522881))) (node (node (node (lf 1188989885655097350) (lf 112160387203096) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8781505959233624260750) (lf 138005084799064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6375923727) (lf 9003074065242245660740) (lf 6375923727) (lf 6375923727)) (lf 131957436235950)) (node (node (lf 117108257235091) (lf 123159530176596) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 8560181037701221892104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 103367511432038939215151126) (lf 7986913369)) (node (node (lf 3825410069) (lf 123157516910646) (lf 3825410069) (lf 3825410069)) (node (lf 16980091037) (lf 9076861011850404134926) (lf 16980091037) (lf 16980091037)) (lf 15101305045) (lf 3277079)) (node (node (lf 1351717) (lf 1130504672546062372) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 7305793449980110340134) (lf 57729796874309) (lf 57729796874309)) (lf 7449927751) (lf 3359055)))) (node (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 1515687) (lf 140754334040102) (lf 1515687) (lf 1515687)) (node (lf 936859236700815496) (lf 936849883469054008) (lf 936859236700815496) (lf 936859236700815496)) (lf 132506789404873)) (node (node (lf 42334217805837) (lf 112160789856286) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 1130538762775740532) (lf 16308936883) (lf 16308936883)) (node (lf 131955422757064) (lf 9076861042636729712710) (lf 131955422757064) (lf 131955422757064)) (lf 141303419314385)) (node (node (lf 1237015) (lf 86871887822876) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 1153049057083326472) (lf 12416622745) (lf 12416622745)) (lf 5973401673) (lf 14020088513050675347516)) (node (node (lf 237595) (lf 9298240000213807661152) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 9076626829067826954262) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 6510288977) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 1044942876092203076) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 9076861034940148318264) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930637)) (node (node (lf 3154370575) (lf 123156980039726) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025301) (lf 1153003977105915912) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076869) (lf 1062977062656868440) (lf 51133264076869) (lf 51133264076869)) (lf 7852433461)) (node (node (lf 100615985504407) (lf 98967589650476) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056383) (lf 1107962482066653196) (lf 2056383) (lf 2056383)) (lf 680011) (lf 141304157438144)) (node (node (lf 990895282651873428) (lf 1130537656016338952) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276964864197) (lf 8707908120375079010326) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1990887) (lf 3277113))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 114359611883600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 9002947964452679057476) (lf 121509793800333) (lf 121509793800333)) (lf 9298240007368015970476)) (node (node (lf 14161191059) (lf 131954281152576) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 8781478916191355863048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990909030104334484) (lf 1153055660595642472) (lf 990909030104334484) (lf 990909030104334484)) (lf 7986896983)) (node (node (lf 7896026205551422750854) (lf 9298023803242437673012) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 7674737325460087685134) (lf 4094009373) (lf 4094009373)) (lf 1663131) (lf 3293449)) (node (node (lf 6509813789) (lf 137998642118676) (lf 6509813789) (lf 6509813789)) (node (lf 1646665) (lf 936838888352776228) (lf 1646665) (lf 1646665)) (lf 15638241477) (lf 3260741))) (node (node (node (lf 10268778629) (lf 138548666662936) (lf 10268778629) (lf 10268778629)) (node (lf 1581231) (lf 1130533264412213352) (lf 1581231) (lf 1581231)) (node (lf 12322920488879407054862) (lf 936857580050448454) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 62129856913489)) (node (node (lf 86321931657349) (lf 1753174) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655861) (lf 1153030365385375752) (lf 3825655861) (lf 3825655861)) (lf 118211661586583) (lf 7986683961)) (node (node (lf 3825410057) (lf 9298113881832055013440) (lf 3825410057) (lf 3825410057)) (node (lf 4362592287) (lf 8707691946493453205524) (lf 4362592287) (lf 4362592287)) (lf 14832804045) (lf 3522845)) (node (node (lf 1315106069726666756) (lf 936838892849070116) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57729259970569) (lf 8560181054193896308774) (lf 57729259970569) (lf 57729259970569)) (lf 6912794663) (lf 3424597)))) (node (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 1515685) (lf 138001058037816) (lf 1515685) (lf 1515685)) (node (lf 1044949476249731208) (lf 9076734934150581715000) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16175145161)) (node (node (lf 112710479093899) (lf 138549069316126) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 639585919782993928) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 1062963868517204048) (lf 7718215763) (lf 7718215763)) (lf 1990771)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (node (lf 499739) (lf 9076870015751124008968) (lf 499739) (lf 499739)) (lf 53332287332377) (lf 141304224719085)) (node (node (lf 1302683) (lf 1130494775062216712) (lf 1302683) (lf 1302683)) (node (lf 46734143692805) (lf 891795195497594902) (lf 46734143692805) (lf 46734143692805)) (lf 1153045214564942032) (lf 3522861))) (node (node (node (lf 1006706695) (lf 3178869) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 1130534361507938372) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 7674737355146901635140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 110016382146554406048989228)) (node (node (lf 783713206178758790) (lf 105565196386356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 9076536749378697986056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 140753058463832) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576181)) (node (node (lf 118209782161559) (lf 8855446056262632734764) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400987) (lf 9002677718788222386190) (lf 1400987) (lf 1400987)) (lf 1810643) (lf 3187075)) (node (node (lf 2080563215) (lf 85221547114508) (lf 2080563215) (lf 2080563215)) (node (lf 1026937276964839556) (lf 1153051257046138902) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7315726437) (lf 3506491))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 1062963871671484496) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 1071964470836396100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856929839)) (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 8560172030501967134728) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653250196) (lf 9076897092324469669996) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 135805189939383)) (node (node (lf 48929945346069) (lf 8265096207105371308084) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 8560226076996030562318) (lf 12953559213) (lf 12953559213)) (lf 8389402717) (lf 3244301)) (node (node (lf 4362313753) (lf 1130504671606538262) (lf 4362313753) (lf 4362313753)) (node (lf 40136939708425) (lf 9002947946860493013028) (lf 40136939708425) (lf 40136939708425)) (lf 15906676901) (lf 3211591))) (node (node (node (lf 900803497552822404) (lf 105563585773596) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1974445) (lf 140754334580840) (lf 1974445) (lf 1974445)) (node (lf 7583965261) (lf 9076734941847163109446) (lf 7583965261) (lf 7583965261)) (lf 132507192107217)) (node (node (lf 117108257235077) (lf 138554572243056) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543157) (lf 8781587002582412951560) (lf 4362543157) (lf 4362543157)) (lf 135804116066455) (lf 7047159865)) (node (node (lf 84628054252196339615170568) (lf 138551351017536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953575607) (lf 1044916484390453268) (lf 12953575607) (lf 12953575607)) (lf 14832738461) (lf 3244321)) (node (node (lf 15369412773) (lf 1062939682415673380) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745161) (lf 1062940778773020710) (lf 57730333745161) (lf 57730333745161)) (lf 15638257831) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p22876 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c3c88bdd1c26188c34f85ac9c2b01140be86f70dfa01bc5f18be117be1d643ab85fb0d421f0c40a87e30f22384c5e28e1505c62e2c27383c50bde2f74340820d018d38563738d2109c22f742f783c49c2717dc10483c5059213843734da19716139c0b48da10789383e2fb87510eb21d5c42887c3102a20943f18791078a081c27082591c1d38465e88bd7008a2f842f987dd109e1d3c1294e0f8dce16e434f866b0b5a188c5ee45f38be613941e24e0d89c21b92702c5ed02d201b43ac87570f86205441887910c2a19cc33a8e0517b9382e3fe87de9c1320543c84e078a92116a702c2091bea081c1648be104b2380e3008d211c0316e433446718bee0fa45a1817900de1d643ab87c3102a1f8c3c883c5040e11c4272825917ba2f8430086eb0b7219c2129c17900dd06be12981af1b9d37fe2dc86ca9bfb173425c83a68a130a7c36845078a0e151c2844d5180c235426fdc4a30a0937e625d83a69bef0104095800300d937d61688dea9be71bfc37c8bc7056e2f7a6f8c01b002e2c8a6f7c5f309d60f12176c8150ead0bae175833305d91e3636582970d9d1d9605c878d10861d926f6c2071b2a01b26f5c5ed009208226f4c78f1bcf20dc3b742c780b60f42161c2c706560b0a6f2c56f1bc7163c2d04de18272164c2824ddf81f615ec26c4ddd891a1b4a0aac40d0bae18820a8c155001e0542684c0d302151b4e2b785a08d9f1b4c2d986ce8cb7004404f8d088caf196c2d886569bb7216c3cdc83d0f3525de35986b712ed376639a85a69baf217c689879f8fa21e7a6eac23104c1374e2f282009ba313342ac4dcf810a02a26e6c6a10d99372e3508dc98bc21b320e7c32f065216440e74dc78ae61cd26e2c5e5040203c40838013013e0efa6e1c38505c9053e069814e9b831f0c4184dbd9b7a32ac64e86fd183136fe00f824503ed36f66de8ca30df6305a6dec6ff0df230726ddc0d3022136e604280c29b6f02140564db58e1a1cda374c6a10da11b9637285b70dd136c60798db09b67182410945a98ade15c41df45a78b5214f42d347c1864e1f443e047b190921ec2256c5b3095a0efc2bd80f309b136c62bd8ce89b5f17946b180f3077d36b637186e105c6140a6d5c2db0a0506e60ce81b89b5316442d04da7810a02aa6d2c1a3033a02aa060c0850181368e11b80129b4336340374ccb859e082261ccc390df61be46144c3998721bfc6654d9f8c06199a6cec04d0789210641b88409b370a4c1a24d998de21bbc6104d9784123656336874e9b27364c46386b11181364e35986b711e1364603587838f06363e42887509b1b1f74427874e9b1721643fbc8490fed33be3848cee9b1316ec38786a70ab1361e1ba838e908f216438187478e8e211a6c2c55f0e29360e42787dc8e2f1c2438b4d8180a201fa6bfc86503aa21b238ac7090e2935f638483550e2d1a8e38786a29af7170c1f783a48d471a8c2ac4d79854a171401181f89aef034c0864d75839a0e2406340b38846157421d40af815e00240594cff870e33fa6b9c577075611726b8c6c30d7a16ea220c3590c7a1c6a0e6c19f039910f621e852f08811c9e2be8726822b1c3439287270d42176c2dd410f821e002c08a474380720ee23a0c0050e861d026b7c089088e02b26b6c05f09fe35026b5c5d7076d35a62e281f69acf1a7424d44cf8d16031a265c4cb099e15626b2c29b068932b62fe83d296db0a4c1734b6b96d6305c60c86f3183d2dae5b58c9d0dee32b25b5c6ff0dea32925a5c23f05092d260698152968f2d1c5b68b6b0dfe2d2a5a3cb4916ca1bd45a34b498dee1bcc5a447b7906e1eda6b1c03b0025358625185589abf177422a83be9abb113c34a84969ab7179401d83ba8fb320543ec4d5990a21e0a6abc6a10dcd35562038d538bfa0f42048c1a30121354630583d09a9f03640a64d4d891a16823bac5750ee9352e1b581b69a93041407980129a8f03bc07f80129a8b16e436641b78af606da6a1c57709ad350630383d49a7f182c1ea4d37833a34da3afc8430ebd34d60ce8d348fdf21843f74835908620d23d5c6a10d951d363a687aa9a7b1c3439347fd90a21f523f8c8610ff91d263a487f08f2f215c3cb4d3b90aa2062402c821100934e640288210f6534b60ce8d2c9a6f15fc69ac361037134ce3ec88150f0d029e2bf80a69a6304e40c84d2d8b0234b2697c19f03460302696c36f037134ae35983550e3134a62fd86209a4f16bc3714d258b6e16e43334d238b5e16c4333474b8e962172690c6010dc520ee3a4883a9a230d5c6884d1f814a06e268ec4290ab1340e3848d029a370dcc6834d199a1a0e3a68bc7c70f4f215c3d34d158a2212742624d138c720922688c56d0c721c6a687c70905fe1acc1c787171a1b21543e34d0b86ce03e46744d09837206d41b381109a0f0a241694d0586220642681c56d0e313406080819299ff067c09b81cc99fb17543104cfb8bc20ef2337c7810cdb213c3c440c78cda16d433740c5818a00340634823891a238a3e7c74d0f9d1cfe39f88230b5933e6188807319ef04ec0c847a190c21e8267ac0d3002533ce0cf81ce99e3128c26c4cef8cf21c6c41c885590ae21523bcc8610ef11df6410877c99db0cac1734ceb86460922053c19d014e1dd61b581b88e971d2c3ba41b7833a03ec0db4ce9833a06da673c07d0325) (ReplayFast.packedGroup 6 0x1f0c3c94003978e089c00147dd8c021b823eac2c91c191dae04680c28cb70094416882b10a2213c3ea87dd074a0e9c1e284bd096a1624211853b100213ba285c54f0a1503a62bf865a80072aec00180e907fe2f5a3abc8190ce3215c3fa40e9957619c45e280430ce22f144868bc70eae2f5c55d84e100061bcc37c8be117be2f8c27f86a1171603a45b98df31b822f342e1801d1c0a2f6c2ed871f0d9919c610b8bc681d305a435080030032385433880cd0ea21d6416488510f8634843ea876b10622f742f48b43179a03a45ed85bf0cea1852074c5e11c461c7c2588dcb053e03a25a1c5c31bf124365e3875709c22f5c55d800317a217ac02283c50fbe1f74428884f0faa1d3c37c8bdf1c2a2dcc00186f317c237045e685c3003a01b429183a68eaf2f1c5eb8abb0006183c37986f917c22f7c5f186a11c5e2f142f680431c622e2c16d8d571a42181c5ee8bd1083a11c45a1805716922dcc0ba8e150eb21d5c3e1881510621e4410386610c2a16fc2e18bdb179a1a4c38f890d062e372a718c0030de62f8437c8bdf1c5e2f1402181691c6238540368b73003a37045e64e31800638bc5e285ed0eb21d5c3e188150fc61e446f582c91aae181c7088bd09c5f182416c8d56978f2f1c5eb4e2b81b612ba714c2651b7138860308d3e81af035c2ac4e1f9c021b826e8c4d11ba1387612f82069c3717b41594db380ba0b8c6d94e198bb6388a5e3cbc7000519c60208e150ce204aa70ac01902ea01b2708c4e707892f1e37f8bc6901b14ec400c80110922032704c0890ab137c602d83d49b831a84313c5e10c4d2f663148558906f05b403647b98eb2370430a415f9b1e01b2095c0cd02be04aa129c4fb04a51e261eb83d0800737c4001476f80be13fc1e9421d8aee1362001c7b917b217f410e83d700061db602a83d080072aec001821d17b2175c5e683f517ad000e5e38abb0f72382402f8b8b02ce1db45e282cd00862f642fe821d07ae18843428bdd0be208243c4878f109e20dc3a7876f079a1384095800300d138263dc821d07ae354c5ec4761909e1d826f8c22917b137be00880c88f732f4410e8bd917ae0fa41158aba8edb086c5ec469f90c21ee419346718ede20dc3aa421d97b20874338822900be01540308abb007a2f145e38b8b02ce0b3434f85f117ba1a141708bcd003a01b43ab88150f2238845f142e18bfa0b82338cbd9043a08a41158bc717a200f455d8bd702fa086c5e2876d1716015c5e885f717ae2aec01e806f0eb21d5c3e188150fc61e441e2875b09c20b24338476d89ce17dc3b68b23859a1d6a4fcc02b00fd087610e8abb04562f624fbc6a10dc5137e2fe840b07a1136e26d853f09bd17ce02685f28edb112c1e247238af606d2373c84f0ed918fe2d582b3859a0822131c26306890abe15982af068917ce2f9844b0dd118ae311863e8b93033409545c784b2030a22bc2d11bde1d6c225ce090fc10e8e22b844b0ab10b862eb8e3284a713d42ac421d97b2087412942dd827e064210ec5ab1c2a2f5c16e8be1043a2f140218df10eae20543c88209059e38a210ec2dd17c22f5c10e86f7178d0b762d58e1517ae0b745e280431be21d443ab8851102a1f543c88209059208a470e8bc709fe1a7c5c542dd9c3e171c5eb817d00de2c8c3a888510faa16f42e38e150bfa27e44fb862108062f3400e85cd17be1a842dd862b07461b8c16e82e106890e8e2de87230d9a1b2c1b284b10cae10b41d145c797b617245e685c70bfa38622e3cbd10b8e17ec70845c7808a2f6c2e38bdf17ae384c3ac87c30fc617cc5f086a10dcd384e0bc806e8dcf16ac3ac87570f8620543f18791078a384c27084e70dce2f12412c851104a16b2313c4d3056e1b42058c0110161094e5ec82531c56189c7144ccb80861ba62fa8cca8c4f2f5c37486f717c101c6313865480df01bc00080708dd32f5c2fe8e31178a010c6f8875110a21f547178bc70dd2386a719c4030c4138c670f8bd702fa38c4000804100e22e2c3a884ff05c621443ea8e1c9c632f5c6f8875110a21f54717c5fd0ba61bf45f18bdf0d1a388c31084b108062f34716c01d074d2d260c18b489c572f6470acbd11c2a38a61148bc69c2b38545eb4e259bfe1942711c6a10e3e1b2a591c68d17c51b9e37382e31715094e5ec8bdb04a62f5c10d8bc50086388c5e38df10ea221443ea8e251aa6100c5e6801d074e0e946fe84bb0dd212c421c8bdf16e62f8459182b705a200c45c581831b7537c62fe89f913ee01bc035816902ea005400e8df117162dcc5e684030bae0ef41dd83d3094613442258e2789fa1562712c0430ea21d5c42888150faa1e4410485f517c2354c2018bcd0dd300741d38dfd09761ba45ef82b716e5388e5eb804302fa01bc3a888510faa1d5c40a879100861bdc5f18be11c420b241668e1d09fe2e2a710c209040a17c412c8bdd0d02031a70fc21d178d38762fe83d30dce100c3508bcd1c2e2f7a70dcbcd1c33100c1e84d8f9b1e1f5270bc01d1bf91ba600e83a71bfa12c45ef85d50dd1383e2fa82d10411094e1298bd89b431a84370475b8bee0822041c75b0105365e70683c48d3f059c1668d9700dd094e5e88bdb17ae38545e38253043a2f12129cbd717a201142fb8e111b4238545e3804505b6094c2fd85f70ea21d643ab8e0f10a21f0c40a8685104a)) (q (ReplayFast.packedGroup 6 0x50c69f41af8b8e325c2e081af16dd098e02d80c307aa096430587e2835f00cc02d8085002603545468a890182030c1c481af04c5170671a8b1d007e0004035824d9c6a2c7401f8e6319a633743a7866d042a301412f8e108003171c64b8e35163a0074638801b17d6179432d8cb10002398c6698cdd08d62dbc042805b01860964126882b0cda3844742424d9c6a2c7400c8b89003a31c400d8beb0b8e325c2f2865b196233742358b6f010a016c6b180d5018603041c48e6319a619dc00a85e9151a2a2430a85c119be134c15d86cf04020db412683448cb7100473d45c79c6a2c740228cdd1cc6334c2f48a871516171c00a8035006600c46388beb1712170c4148615105a20bc25d82ed0cb620de0ae806c905338d458e804510520bb441b48299cc6334c67186730b861e443c38e4d1ad230dc11f8395050a085c12c87e39c2230122e3ccdd0b8e11c45b745c799ba398c66985e91c6a2c740428e8319621f8c2e3801b003a00645f58c71171211446d38829198a015c6f98bbc8b8f1f8c0428cc51c6a2c740228cdd1cc6334c2f481791be601b45de874f00ae030c2e38e8584ca30123f1ce83196238d458e80450fc61d647428e6700d93a167318cd31c6a2c7400d801d00322fac6388b890bca11441df84d31c353a0e2338cdc9d03175c2068e7a9cfb00e45ef4e7b806a2e2a72fce351cbe2c72737c2a71cf5398e66e8e35163a39b47318b39002e08a410d8c37180a17c473783d71cfa2dbc12f82070f220bb4034847102ce325c5de8e7f80be354a73ece35163a39f464b8e591cbe32c273ece35163a0fa46624e6f8436301471a8b1d1cc62ce400b8e6d1cde32c434d8cdd0be238d458e806b0e9e19b41038e758cc2240272cc5fd1cb139be66e821b180a088c5f58e35163a398c59c80171cea39742338e6e9cf7173c0fc4e7982f201b273ac3d71c6a2c747318b39002e39b466e806b0ea21ff473b8e7518e139de2e88b229ceb100c2338c969ce7109c3174e7185260ba2737cc9716de17f41634e6d9c6a2c740218e6b84363012734ce35163a399e0bc8cc49cc708a461b8e6119ba086c60285f11c6a2c74021822317d608a461b8e67040e0acc12c825f177a398c5b74e679c6a2c7400d8e658f220bb40344e6380ae36e2730ce3502ee2c7272fc3fb198939762f8804304be01ac6ca82069cb70fd46624e59880e0b1a72bce35163a05d46624e5588060eea729cdfd1989394671a81611639393e68d8ce29c9b009415281f8856701241594e4b8a7a1412724c5af07a1391e09980dc9c37386c6624e458a8e1682713c4f71c4d390e27383e10789346e2fc8d1a9c831a246714e3f872a338a71ec1f917d538ee6ac81f89c731a7467144df80aa137a718ce3119a538d61158e3519a538de07c83670afe33a271ac2271c6730dc718c6ff1989388e1358db89c3f1bfc61b47f5804e0e9c0fc84b10fe9386e37c8cde9c2317b41034e0d8ea21d3c6ac866d03f207dc103820906a20a8c11883790ece382e3d782d288cb010c70a445f88be150423248518cda171c3ad801110a1171e2fb804d0cda171c103460584da18141094e0589620a7c0874df3809638420b5c4e702d537b614982bc9bd3134c1df4dc18b6a1942439c087047905ae0b588729b7f012470d4daf8ade135a6d6c57108b521461648152804300844284d998b9a0e9a6bdc32905dd355e01785d70775241e0df89069a570d846744d1f8706072268dc6810c41344e2fd8da09a230a6406e4d038afe06d2656ce0b0789117626b854f08b92f8e2a485a097c30eec1dc85e109b12f7e2698cfa97bb01541e74bdb80aa32b25ebc429012127ce4f989f50ab12c8e21a83a4905b21842e18025105a1ff41d348618b86185242bc44b0eb5214621a8d7a909f17741dd48498b2233ca421c57503690f4e30583d2907b18246d64833808637b2418c6011c3d12b600584ac905300ec6d7482786b2344a31fc0490c7d115e026845690430134591481f8dda3662220c709088102ce23e80b2902b15fc68f471d8e121c720d6c1970359204e1798d1a838f06640e348118e123442407c7091a551c6638487188e371c2438d47d187e620c2068c7d101a11ed63e887b48eef1f443bb47738fa21dca3ddc8210f751fe6410881e8fe720843fc47eb90421fca3e1c8210fd51dc641087708eb31f0c3ac4745902a1d123f0c8150fc11fa641e87e88e7b212439e47a990921ea23b4c8570ed11d9e42b87668107215c04147e590ae1f92312c8610c491ef643087bc8f5b21843d6477f90861dfa3aec8510eb9001642780048c4b20cc31245ad905216b2405c8270b5914ee409853a9013203c29d47bd901214ea3ddc8110a751da6405853a864f1ef419347678f760c9a068c76901a11cf63b380d0800b1cf400247458e8a00125e8c5b90ca51c8e0ce8722979b180c1e6475b809a1d6a5e3c5cb1b7d1c9e38687268eeb06743ba40dd834203720d9c19d036506d60ce81b4837706740dd462f8e2218ba392c70d0e49072e0cf81ca83a3067c0e841c9833e0722394c70d0e512f161ad8d028edf181c3b74b8b88a20eea5b9c149041a03125a4c4a30a012d0e09780128f7f14ec19387bf102104ae024812b1bd237aa55dc3f31685243630383d0906300945a148018c060f423dfc8210f7d1fd614f81108f27) (q (ReplayFast.packedGroup 6 0x1dfc3a7866d0ea21ff40aa824d180a00040698cc51bfa337c34184d1105211942e681e9037a338c13486890c7e0b2410486ff0bce334c33485d50d0f16e436845cd82aa06942e681128c7f0004134838a88cb00042ca85971962338c343873a816330dc1938e35163a2dbc01f809b18e2007403587530efe00041c6817708ca0dc41c080b1034a07b466285971962338c34380c68c4f055406983271c6a2c745b7803f013631c400e806b0e9e360c1268c05029a054402f84e1192e17dc1e240b19c6a2c741938b6f007e026c638801d00d61d443fe80b11ca6337a058c38d02aa13440588beb006e178c0f3c27d040102c626883271c6a2c745b7803f013631c400e806b0ea21ff434183a7074a158c0aa882902ee1d4c3bf8d59150e2a2c0fb81f906a20a8405881e703da161c0df8bbd01a6044c662803109662ce421882410f7d02c611f84d11c6a2c7404d8c71003a0c9c5b7803f00d61d443fe8683074a10b40aa88290b9a025c08980b11671134634183271c6a2c745b7803f013631c400e806b0ea23564313815488cb38d458e8c3702ee0e341938b6f007e026c638801d00d61d4c3bf87511ab21ff40aa84d108ca034c2ca81ed034a33146fe8cdf0d0620a42e681130c4f0a7c31345cd9c6a2c7404d8c71003a0c9c5b7803f00d61d443fe83a51ab2055401b803117d62ce404b81f688cb38d458e8c3702ee0e341938b6f007e026c638801d00d61d4c3bf85cd08ca06940f38277016e219a2e6c4d11c6a2c7461b832716de00fc04d8c71003a01ac3a887fd198a1a0c1d3863f0b991a0e04d8c710ba2170c73d8bea8c7f38d458e809b18e200741938b6f007e01ac3a887fd1bfa337c6ac81550a3a0bdc461862783f20aec5f545cd8a3a1444467813f11e9134661b824d180a2dbc5de82eb03920b340df889288cb0c9c71a8b1d16de00fc04d8c71003a01ac3a88d590ffa0554232803717d617441d38e0503f111961938e35163a2dbc01f809b18e2007403587550f6e1d446ac87fd02aa09346028465053e13445de80d31aee1fd42588beb074e0aec2e68cde89a3059c166830488cb0c9c71a8b1d16de00fc04d8c71003a01ac3a7866d0ea21ff40aa824d180a043c68484b1177a18fc1d343279c6a2c7404d8e5b18e1026e04d8cc4851f171400d85ed007e1d443a78d590cda35a40fc8e1104120a241a8825b04ba1a7c3ca82488137026c59c832719a63a046588e5f051d0c9e71a8b1d07fe0a3e1478e351c262c72147c32719a60a3c72b8e1e864f026c59c8b6f0002175c7408cb108d234fc64b428f85da20bc3a7866d02aa09346028e35163a2dbc01f80010bda0ffc708861504b21bfc37c8673064e30da04dc1550072026c669828f17be386a147ccc50136334c1eb86ff051e30da193ccdf0c4e16dc700428f849a301471a8b1d16de00fc04d8cd30bda1f8c3a7866d040e0964176882f0ea2356400b8e6281372dbc2328c97013610342348cb0813705546628e35163a119464b83e9049a30142fb85d716de020400b803901be00fc5438a8b077610b43f187510e9e1d743a0866d1b06026c04c82070eb637cc1e2835704b6097414784e30e7a0c9a232c5d702aa00042fc803908060ef426684650a92354c1e6805f0a0911960aa85d70072100c1de84d11caa00042fc8093151a2a242308dd10d060f342c7849a82ab2e242328c3716de05546588e331c6a2c7400c803f02e601a472087511ab200042fc822317d60a940fc85bd0ba21b9c6384155971238e471a8b1d08ca30dc0b9801916de00fc03481551c622faa73dc22319a538c61118e3082ab1d446ac8e35163a006400082a51af207e466985d10bf205546384e419c820002734c2a503e938ce66984651c65399e1428223047e07dc5f544659c6a2c745c48019049a30145b7803f0452334c2f68cc507fe11943a8874f05da3564336882f1c220964731ce570c2a19cc6718395050a087c11f8d6917d5395e2e28e29843e2faa2e3c5e50b8d34e669c84ee9b4f0f941ef8cb118e21a0c0aa4d3f8806393a66ec78303f11fd62e887f4905b164c67948299c6a2c7400e84b11cb60e9a3dcc6a505391b9e310840308d2325a32dc035077113f627e83d48bd3179401d83be84c717141314267803a01b2126c0011c8200041338129818e0002065c5b90b621b42000ce6319a6032c000824c8197032c71a8b1d105e0bb43dc40019c6a2c7466e80430196000459c8e6319a6196c5f585c5002e17a430a867319c61b9c3a8874f1ab219b46b481f9047e04a23f1c017007e01aa3dcce6700dd1b9e0658e35163a000459c8677802e01aa32dccc51cc6334c37f821f186d171e01d83bc8b83005c2f4867704c71ee403540cb9c6a2c7473180cb19a500067318cd31c6a2c7400080cb87fe3312000ce35163a000401f8b6f0086301401e8e28800339a47318cd301962fac2e2800119ba17a471a8b1d00da1d443a782ed1ab219b44178d6903f2185411f867319c604a4126cc05035f085c719412999ba398c66985e91c22082412c82f7050a0e5461b40cb9c6a2c740d78b8901962dbc01f81291c2a3312094c0cb049a2dba065c1af171200cc00085c7192e398c6698e35163a021402d8013019603040de8e570b8201b43a7866d0dce098c270814302522ef22e0ce35163a01040218bbd180a) (ReplayFast.packedGroup 6 0x30de61b88589a7f03e40d946878bb61a1c32a4cc58e5e34f25e2c84717891e960498d3e8efb1df43d2474b998a1d2c0d64d778ade1b9a192c43f0a6a1662155c325055534fe06f81b299eb156c28e859899c7178c2ef872899bf14742624cd384620922662c63d0ad21c72658c36f1a7931be2b484408f530dbc0db43238d6e0d2c63787c7071e0c8c1908249055a1ea43cc4c6f8f2e1e9c6374c97884610fa638c49d0a2213ba637c249064a0ab261bc7f7098930161088dc290cf0db44334beb83f60af25efc5dd07792f6e68c87188ff70ab43d387c7071d1d363a687fa977b083c1724b8f8c6e0e3c686871a971315d43ba8ce900620274075801295770d5455d48678ae6219a5b9c5e107752dbe2ba8ce8967334644044b1d894e0372561c7cf1099219e39588668b1b163405b81c695770ab43d488590e312abe18c807303212ab6696858104aa34f2546c4a30a052a2e35b8702950f108c23b490797c6118247ac5b30595224e24b85a690cf192c69e482990ba1fe42cc48098aca203a400c59119fd1fd630383cc8d471a8c36847a390aa203a3cac5650d621c623c4c6b117891dfe0838ce88ebb15d4695475582420b4a39ec2890d3d1b9e2c785a28d0715bc2d1466b8c0e1db231fc7c310b9189e42c87470e0d17365b281bf1759142626c84d5081700e442742cb8b72194215ac5751a690a862ba81b8849b017c1e741eb86fe0c3c1cb404b83d60934026804b155909360f58ac300922aba0f5c041008601145c741b180860fa42fb806d1b1a0f120a7c181029d04b62058bda825317542eb8c6e813700c4089819d03621562000c001013604b409481eb192e09342fb8e6a849b09345de826d8002026c09481eb192e04b410d82290b9a301461b874f0cda2082126c63f0a1209b4000809b025207ac64b82b5025a02d432e8a871516015c2e687510e9e356433681f703f20d4410d82291c46301461b8b390eb6081c1508241059609322e6c62704da04b411485cd186d18fe7208129000204b42fc85bd0c41189e000809b025207ac64b812d0bf238d46d38b1c8a132fac0008129025a176472744d180ae33d2094ccc507ae0ad409484d104db04b471a8b1d0036088c5f54129825a14242018c970e9e19b409482b50136000412c826d180a18162fb8206825304b430f81288a1304b430f861d07ae00042fc809b1c6a2c74638801d04d608a41118c3717d6174433585b90b9a1d443fe8d59074e39bc0fc84b10a12337a2e6c2b51c6a2c74730806c856b39b4096424381aa0a72096ccd3198a387c0968e28835f015c6f78156825b334c04d80b50002197471a8b1d150e2a2c00d812d192e01141f581af00b23014134824300d909a62e2801b0ea21d3c6ac866d1ad207e4708835104620ad2121c09b00ae39445de41af9c6a2c74669812d192e0fac2f58045013609a459c81af180a090c3c087870cda360c176875b078a01bc2708159024221445de42698136388c000412d8136000402d812d04d1134671a8e79163904b600086030136016c3c48e35163a006c096878705da01bc7308c37042e301425bc04300d504b6000809b0c06016c3c48e35163a090c6028217186e04b43aa8cc508cb05f4037412d842e30dc04d800100b61814164826b0c060f542708e35163a2dcc0628de7177a06f402081670259090e6698e35163a006c6b48241048617140fc8001013602d432e8a871516010c15a83278f220bb403542b58bda010c708820905120de412642699c462ce2126c7670f4609820f6c5f70036010c03587510e9e1ff46ac866d1b060e941d381f703f21d6c10383c50846127425b835105120de411885890f7d07ae02d880082bf00740be815f1bf907a600c8e151b1e2aea0aac4bf1b3102c63a48808813702c47148e35163a026c638801d064e2dbc01f806b0ea21ff4058815503da331434183a5074e060c5de81bf02b235641268c05150e2a2c0fb81eb0ea61dfc147851d012e07a20f6c0b1064e38d458e8b6f007e026c638801d00d61d3c336824d180a07b410482c904d2334c2e182b51c7e0c6a15ac0b1064e38d458e8b6f007e026c638801d00d61d446ac8155053e0ad471e4269845202c20f6c0b1049a30142f681eb8452334a058c3271c6a2c745b7803f013631c400e806b0e9e19b43a88d59049a301400080b103d60b2410482050b5617b423241eb83d609a40f6862719e6189c0aa80d3064e38d458e8b6f007e026c638801d00d61d3c336824d180a00042c9815300be325c2fb8469040e32c412c84ce83db09a461b8159198a18fc1938e35163a2dbc01f809b18e2007403587530efe1d443fe8dfd19be1a0c1d3815501a620a426885cd0a3a0bec0f6463f864e38d458e8b6f007e026c638801d00d61d446628683016230dc3a7866d1ab209346028001040a1bfc232c25919a61a1473342699c6a064461b824d180a2ef41668e35163a059c0f58b6f0392241a0f5cc371c6a2c741268c0504d205dc31f81eb177a0b3443541eb84d238d458e8c3702ee18fc313886b037a02c41938b6f007e026c638801d00d61d4c3bf8cc508ca0bec0f5463f9c6a2c741938b6f007e026c638801d00d61d3c336824d180a00041648385041217b46698685018d09a671a819102b202c461b83271c6a2c745b7803f013631c400e806b0ea6)))) (q (q (ReplayFast.packedGroup 6 0x279402e8a110eb60b2410f819302a1026600f89ff0076008452f800514d2103453a81a1033a1be454284d31d09007e0108a5f000a103c4d98017003e276c01c802114be001420789b3002e103453a8a6901321be45424099803e276c0108a5f000a103453a8a69034206742698113056e01ee37f8a22803f008452f8005081e26cc2068a750b8a100452580450bd629a41eb899d032a38543a786f90dfe1bcc6c18a8514462a247438df309c238347178a10800b02644718005139e016c027807a800b238c04c800513ca014402f807a800b02fc51d8099000e008452f8005003e26cc00d801713fe27142f28b8a803f026402a8a4b000a045c05f8a3b0042297c2a6855301922714039801f13fe08945118a690a0605aa002c265142202fc51d8099007a008452f899d032a0cbc0ce8545033e03244e28081037e21ec0d481a70356276c73e8729113e09b403989b304d21d443a78741000a033c12e825b0f82217c38d426d833e21940b28a6884d3026401e826900d109ae06489c484cb238c04c806100a601ee525807b136502fe47180bf13660fd453440bf8132015452583db14d1026605f8a75013228ec47183f314d102660d081a30132004a131cd2f139d026613189c5034606846b189ff003e00bc01c89b313b609942168d2f139e020401f816d034e01a404c875f0ea5099601789b3067e098c19781a30342358c12b89c5017e29d40ce888107fe29a2131c0bf14ea008452f80c91476191c01489b3040b0fdc47141238cde07da064c03508a2369205fc02114be08ac4d98d551496238c03dc3e914d1008605f89cf004211a45254021819200844e2803500f60154323407b804227140648035017e273c03d89ff133a06544d9801b007e09941318a11040a01ac72e828f1502048c53a426982d229a2132ca4b017e11a44e742638342068c03080128253100c68d40c988f215142ab845b147602fc4e7807b13fe00844e280c91b4a08fc01489b307e200fc2e880271b2207da05fc0bf033e04a410bc26b018904a65258467150102fe01089c508f203240d1819f00b609c405f40c98aae06742a281a3015e02a401a845a80f700844e28033033a068c12780a8804301ec4e7821700420324508402182520084066c22314e9008606689b3002e010c03587510ffa04a403d89cf08f2155c2a2809308c206840d1860f004228ec6b18d5b00b61072094c0cd1366005c03d899d032a27fc0948a7507fa17141318a1100861704134806a84c701ec4e780c984ca0322094c129035f086c508412993fe04a451d81af042f0334102c205136506be06689b30086005c03d89cf00d61d3c3368d8311c6067c2018a4b14d217dc3ad8e43078a081c16489e509c209640d74129819a26cc00b83f11cee1f6c10d8759096e2842066c07b1d2a273a03dc1a1034603344d9846b08d22a04525860300aa0f4403d8012819b033401f81291502085410d89ff1d2229d2094c2171446033400b81a1033a04a410a821b0fc627fc53a87510b8a1ff46ac81f91cee39bc6bc829f14762a144ed803909a6044a10bc217019b11ac54081290fc63654066412987ca0ff41f88a4b14ea28ec091c68505c10336040803f142211ac540812313ca005c3f187510e9e1ff46ac800508d2292c1318deb14ea1d04066822913b6288c094822313fd04a623c85570a8a024c2308e771cde28ec09480391ca9098e12c801705920b341688a2304da08a453a821f13fe098c3398e028247284400b803f040a1f8c3a8874f0ffa11a452585ab0cda082416481228b5716ac2f685f514ea2a243b78403164628ea102c3fb14d1048e01f8479034215342a2819f08d2292c02f8157029a13fc00086e91446168418c8e82800b1d8433682050172048c002426387fa17b41314e8d8b7e1852064c1a3033e01640644e83833a067c7468e829d2b013c6974e938ada0d6c38d4e9187fa17142e04e8f8f361f2a746ce8d10f607744434e8d83c6075444d4e83833e067474147d58cda360c3ad87d507893a2e0b484e703613a0e33f88d491bb1774017840f1d05229e0d081a3005e004a440c8dd1102025c4534e8982e60a944854d459a8a194a719c0371c653a1e02283c49d0b0aec08942d985b21b8a741c44f07751e0e022817d00d9191e0d081a3002517263c1806882bb01040ae85c88c83190432385ba9cf717742ed84d49cdb1ec43e44e6b8af602340428559066206e2733cd2d006238020a3c143028e004a719c2bb1c651b162ae8c968d7f1afc36285ba9cc70e1c2c98149039939862db85af0da1397e20f84170bfa0f5272dc387026e072272bc5930272072a401c4750e92200a729c59302720732728c09f0025393e1c38145039139062f08e7d077a02940dd467f90fe075c44a40718cfe01c271fc3f107de2c5a62ccc5915d20ff46364e3d841e0baa71cc36f0e4932c62c08cb09c031604700478d8f1a0af2191c2ff064538d61a58cd29c67178c1004e058b023812391c0fb0e4534fe1b38d3e8883157441484409c6308341754e298de6308a711c0fb09ad387e09e819095170bfc5454e1b8aea342a702c0f91c030dbc6744dfd86de34b422987269bdf1cd42d14cc58ae633126d3c4ab01b936661b1872f03d534f61b18d3c9b1f0d7418a83969b1b08c431d80970491098611880b704c1) (q (ReplayFast.packedGroup 6 0x3625dec009177915162a2855881b30364706c6a90539380e18c8396930f380407589871cb526262bf80f71311071609881c49bf30d3c17988091a1b34346c34d898b2637ea4afc6b112bd1c5e31c8716855b0d2415649978c720aaa4c4c0a50369261e733875e9283181c6c447618a921d823b3c23106a21d9a38bc6b30e2d1c761aa871c927f0dfc18683968eb31d644c489410c76265a3acc93f0c6e1d6249fc987127d37ce1b68344931f15dc231898f08c137ae36d85110e053646008800f0185263e1d5849a85eb0bd416949678d6e263a352c6a50d991aae35584ab053925564b38d9112a9259e17f82f712cd37a614d82e69ba7394c3724dc58022002c0554dc385320ba2419c5ed04111ad631886788d5f0fa42fb88328b5b1abc35a85ac9b6f039c35b82ac9b4b17f42dd4a8b8a222a2a6c8c2fb12a12c8e1c38b2285471a8473086e2848f0a8c12341c5853207126bfc4a7094a0a726a2c5db1a8935f62d786cc9ac704bc14e4d618baa1b326abc04f01852a061b48a81072d35560ab818a821b001c0864d2f801a001c0564d1986d21b1c2bc872882130ed40848d42930f18f44c34d0f8a5a13ba66fc23b013e2f5a662c3ab1a8532b62ed8652909b1ed44264c39809e03022efc5df0ca5309e2518577075613520a2c5b50ca505060a28141002518163878604980b15dc6b04bbd800e030a540ca8104c51d563508d270d9507f636d875482070d9c08181fc8ea70b541b3819d0afe38dc13580e90ea6112a5c5c2bd0bc60b024dfc387137d2e261ac8794968715f4324872883a3164c0e84b238b2605240e84aad8c0e1b8a544c6db093a144409384ee950b15442a184d695030adc7004a7582763012534c383072d297e2a4809d0121292e14982e49477073402b8cf294470d9408180a3036528466dc81c893ff17ec37149e5809e36e24edc4af0ab1273e37d867a938b01440a949c185021cca4dfc145177926ce1a78718933b04e40c6493d82020b0a494c30b00590926318824883fb07f415e47278c921c9a440c53f0a0521a609e83c90a0d205629f854f08c5200e09a8b428fc704bc58e47db8946377a3afc0bd0ebd07be0f782bc8fa736cc11747d19a7e1f0667980850b811efe36582c081e303c408180128f0715dc29d477f86ea0ddc4924761885217023afc0bb00251d6631c893c8ea703c4009423d884e10a411e470b806a107a342cce90d0a06e2362c37706e624a2342c031015918960dc8ce9006236da302c297068917060e68cf30b57015c0614557806a0efa2a9c01102a5153633781f88a8b1a9c2dd453b8756116a27ec08b047913b61d584da83d315ec0f444b7894a1352259c79b1c690b561b382d488ab03e41b381ba88970d9c674419587ba0652068c5f701a111262f68e8c88630674735440387d21e0a1e9c55b19bd03a600480e8874f00e46e241c38bc2070a094c5d702510e962518e22865f11f4362432786da2ab2011c0231cd1066e38586248107066c0414321809a18120aac3f51c2d0096012815485af180c27e414f80a2053a16ac57b0efd0ac61c1884885570d3c687428f9a3235f2136cc390dda1bd43798c2684d7067440a426986c206da06ac2b101a905362f0814c84cb0d8c66242638b0238e212ec4111aad018603083d2807700ec6e9425b8706394a120c2ab048d08962c885a283db06e473380ac83d333a40dc80851a9107161068dc283870edc2bf8e4083830dac5c441af938226fc2ac41ab869e1e520d4c44908aa15620cac01d0b8617ac0ca806d0ea21d3c3fe8d83074e144474341958bd600742e185230a3232b41d3417585ae0c8416a416b8b12127440184ec81ab03543dc414d807237a2072c05101a606040a940d19be6112c15940cf8bb63892066c29f0d9d032600383d0817f009c2e881f6813317447264095812a21a4071887c812b039c072886280f70c9c708405d872a1cd2016c13f0319008634785d30ca9007e6bf8862800b00140108a5f00ba26cc2048a4b082629d42f58a6907ae06840cf801f0fa6360c6f986f313ca2a2437f805114460b6c0c2814c803f00140108a5f00ba26cc2098a7514d2007c51d802d13fe174401383d7034206741d38df90962276c015810d030e01ea02eca69000a018c02e801f0836292c51d802d13fe17441eb899d032a07b40d7405d803e28ec01689ff004e00141eb8a6900ba39e402e809913b600b44ff802114be00142038a7514d2007c51d85d1004e0f5c4ce83430aae06840ca819d0a9a154c0cf87510ffa35641d383a503f235a4258856309660a7c1a881130136001c4e282410862025c04a8741051634bc4e7887b017e03440e0853a817f070c0e287be8133008452f8005080e29d4534801f14760f5c0f4805d807a00fc131402d803e28ec00283d70042297c02e802d006e26cc4ed80991496101c5348a7502ea1f443ed875900dd026602e8005005a0f0400f822308350176066805d136629a4112807a80bb007c51d85c3000a0f5c0d0819d0346007402e8a4b002629a401e805f03d227944ed816900da1d443fe83a71c2e12c47428a8480bb007c031860f000a0f0420d401f8042297c135802114be001420789b314d202644ed8175003e27fc0d181a11ac6005c2008a4b008a103453a85eb07ae067c036874f0cda360c7438df309c2) (ReplayFast.packedGroup 6 0xffc52341fb9d6a19cc30681fb149a19d452786011d7507ee75a85e50e2215541a1854b0a86250430186f5152619d4000419584422684503819514323ad40fd8a1b0bfa180c5108a2708ae3ad42fe8a2103fe20bc1768a1f07fe384a0ffceb50bfa28842df825083f707ec1118a2083f7065450c8eb50bce08844d08a070086012c1f581fb03fe2874128882b105e19b4176820708d209644e380571b7219dc4de4251889228943068693145907fe1f587110e1a07fc2248a2504a21a542ef41ff87d6010c415882f0cda360c1768207078a096427084cf144e11c44e3885102b201ba0fdc6730c1a289433a8a270c023ae4515419583f6286c1118a21044226840ca8a1e83f71c4438781fb144217646d241fb940e012c11089a103f628ac2fa83f703fe180c513826710c2115e33986750c1a2892133c043105e0bb41338179143d07fe388870f0b7607fc37541fb8e1e13fc30386e08097088419b833d05ca088c02589a1140e28844ef80430bda115c515883703f628644ea882f05da099c0b48a1e93ab1c3c43086730c1a34844ee8a2483f708844d0822314421c3c3868a13145227540fd896294271be450f49d58a96150c3888555068617944a08a1b1c66275400c8e8b143d20de1fb83eb1432286c3038eb488af088402589a1140e010c4ef8223144237d43c882ed08ae16fc3768a291c66275400c88368dd71c3c38686ed12c628a222bc2230096288411089a104fe094451284570b7f0ffc50f44578b7e281c4ef8df50cda20ac36a85ed08ae185437589dd8cea289a025c04b13ba284a50ac69d0e69284e11189e98dee299a4eec6f500951836388870d0c191bae3888d9e8c1b09442ef404b84460cf419b82e504421c3c025860d155a26e2306c7110aaa0d0c2a585430c1a283c4ee8a150082059c30389411d6a178c5048a1304ce283452987508c1b18343038a7d13d236fc0b3879105da01bc1ff8a7084cf0fdc133460d80861c443878eb50b76178c3068a970dd61c3c2a585510dc61412306c60d13c628e453d8167003a01b43a88a6714a71ff40aa460d8c1a290e51c83f514cd18361ff83f71469012e111833d066e0b94110860d1d6a3b2c0254a2f87d60fdc517404b80961c3c52186e31371290e6cb8a4314a5365e38786e313d1290e1668167148620846df8a4894871c3c3c787911bce0bb46fb806d09c200743758a4294a71c3c75e460d8442012c111833d066e0b942f3860d141e267c4ee8a0b142a0fac529874f1b06365a529c16707d601ba306c221044618343008a7d137227a452983eb1b7e059c3c882ed00dd1836111833d066e0b94306854b0aa23b22766ca6707d626b222bca0713be286c22b8a2a9d9729644d68a4707be28d252cca59134a0fa45174a5987b60fd44d349ff8e1e27fa518ca31146a0fbc52c4ec98a061b92763ca1f07ce286a54bc6fb152d3b16420878e94630fcc1fc8a309d8706e4443c67f113623540ea88869d8328b437a8a9a9d633acc7588a1e9d7f3afc1ee83e714693afe52383f3145d3af63718a149d771bd45294db58b4236d275cc6f50de6287a75bc5af0dc13ad6388870f0bca16ea759c6ff0de628aa758c6f514e13abe5248a3907be26c238cc3630e313ab62f086509d573aac47f863d11d13aae31d863911d53aa61b081b29d4f16441c181cc8cdf19bc4104d9d809e01fa699c5f71b3917be2f7873e99e30a9c62b4bd98b1e2a324d9c57709a90436007810c8753009c7378d3307511c961ae80ad072d0a3e1a48639051d1c6639787248ca315bc67844c19cf619443888bd8885f211c4d9431f8a3a1ac42b48709093a160c67a8817103219c442a84c10e321c5418f842f0f793a962b0888c9d470d8c39687269d430bcc1c7484b900a212a74fc5fd079939ce3218e728d8719343618728986f202435c8c369513162c5444e238af6388a0cac0450329100e00d840281d3067407441c786f6071a0e2c311038929a61b08a688fc703bc3f14e9d8ade089216bc05f05ad3a6e00d800290a3015c428424186a2090274ccadd07de2c1a74bc2bf1cfa0af274ac3590e3138e60768e389d23021c1a24e8d87160d12743c00d000e02a22abc60b0b75116622c85569cd739a456e8e6b160d0da61b48728815b0ccc19482be8023004400580ac9d0b16043944e8381160d1273ccdcf08c139de1fb8c4e81e303c46744e699cd2316c1ef8c809cd70f745764e6987d60fdc6204e39895638e272ec55d0ab6239272acd5b076e1d0c2f082c29bff1604696808503d919662ed8dff0cb139362ea85d9057d391e2eb83bc8fe71fcc3e6491d8ac215742ad891c9c8722844edc1db10f12636289851d13190a5e14a833d052e276a22dc57f08b5390626b84d90d920eea673c3170202339a71cc2951c8d38be2af855d11d5389663b8c9d07d62be270bc14d057d2e2e2ee83b68aaf17742ab478d86ca1e32162c33306520b1246cc8d30d6223624c2c1810399016602b8059149519fe33f81e303ba21ea436c5b70b5e1b2a432c55f0aba156c4c247bf8f7e076c0f288948f7f21940ee886c85830b043508b8b0f7d385629387048aa700342a94967801e001c08941c78b16049c0e342118276084417549638bc61b324afc95f12ce258a4afc6b312bd0e962bd83a49c2315ec0dc42df814603dc0d940d985be))) (q (ReplayFast.packedGroup 6 0xafc53d82a711850ace52e83ed14cd06c600a89fd14420cc419e869d05c606c453c845705d20afc15e8e7d0302086451c89e3141e174401385f10a9a0aca22bc1b114f2015400a89fd14421c442a583370e1a0cf415382a514f6276473e8181147208644f181cd05ca283c16685f105661e2c6ac80bf047e32b453b8bc713860bbc0df80c113990bbe495863912590ba653383310a861544177818113b233a41748a3909ae12ec4b042ef94420cdc19e89e304320b9450782cd11790b8e524801513fa28841988543067a154453382e303020af44ec8ce9054a0ba451c84d707b612ec4ac42e993b200544fe8341066200bc46e826714ee11444e18257034e091448c42e394ce292400a89fd14420cc42a58337067a15444f18503031a238c27383db043228e41728a0f1cfa0b3415f8a7b054e253a02ec01900ba00641ca845685b70e5442842678a8615445f040cd83f212c4066424f8bfa1a0433482770e69087e4a58661132905a610f8944825b17ec3704019803229fc11482e2803329cc3a7812d14aa29cc1f382e3049e285c00c85af02d21b9416482db0bc6099a0b4c12d14aa0ba454a8a7307ce005450285eb05c61384699822702d2006c4dd42e9825a2954539870f0a9615441748a17107a1d3c53942e98e9e0f9c3004169802a2814388870d0fbe1f846ac882f1ad2171411f86730cea194c547412d94e605a454d854b066e0cf42a882e9148a177c4f5850509d2018450b82ef05a225ac1f983f514fe04b44dd45df82d22a6c3798e7f14fd0ba60b482e90bfa177a3a7c6f31535177e2ef8a9a85d305a454d82e90bbf1bcc53f42e98e221c3c2eb85ba82d3238c0b48a7f14e6181c48687110e1e01542dd89bb0bae0fd452241698c0e05a43b689ba82d31dbc4f582e314e60054502801b008205a41ff806d0e9e19b4127806b142e0b2441942e385c628b417489ff15361bdc53942e385c60ba62ef8a7285c728bc1718a5501e228b400a8a05145226ec00d85d50bae2a645228e6f0f0e1f640aa8a7285c728bc171821b14fd0b8e1e08a2f0e1e152c19b833d0aa20b8c41e82e885c728bc1718ec0945f0b245168015140a28a44dd8337067a285c17382e50ede29543ad879105da100c5394a29945a08ac5144a2b805601440c0807e945329fc37f8a728c03180400c474b8946135221bc35b012e1d2a21ac435086e2cbc2198b28886f10dc21c8c4e886b327c59a843518b9289e07c8bea8fcf1fdc3f34a1386fe284a512c30716d92876293859894270c1c7384a078abe27a640785131051277e0c2850693bb335c67286f319991bd637a89dd19b21bc461849dd8dda1bec61e46f59876339437a8cd693ab38fc62c4207840e3aba3d1c5990f4620624e3c649196126f618383968e4f098c349872889371a6c24d45678ace192e35b8d1483db16041b78cb10e4e192c0f649b988fe325a4d3c72d0c9634f20ddc36f037526961a78bda933f0d5459c498385260c1c1bf82e492c711f4220494190321662430c58f0a01215e2c78502905b0e0c41648518e1a1cd241bc5910aea168a415c3891ca51f5629e8ce88e3717c415947199cd20fa41ff83f518851c2e1ed83e715bd1bae1f98aee86cb0a4c1b28bea8d170e240e6461580521c2a2e2c5c50c2919de1ac86390abe1c6a333c8011ba518362ed871f1b99182626b8b7309b1180e30186090c1a0fe45d081bf16b518365cf81bf16b118261f083e30b99180e30181bf16be2d741f38b568c072e9c5ce83e7174917d62b987188bc7139c4f545df945a1bfc53f4557832a155a2e1c6fb04a229ba2dfc54b0aa214044cf89b9134e26b416784e512d5155e53d8a210dfa299a269c40517b9119637b8a7c88af152c2a18db4874f17e42fd8a9314da1bdc513405d8e1a1a7402e42d98bf60062128c6f90dfe28a2127c70f0c120b6210fc661130508564d88a4907d23b32103ca2f134e0f744d241fb87f20f8452441b18e22180c3458666832b09445098a2881e31c443878556802b085410f801480d71c3c556402587ba0092025c5c307ee38b200ac22303f6065402587110e1e005403585bb0bc629ec07884ff0dc103c63788a7c80d7088c0fd80151d6a283c1108a491d5e115c00cc70f0dc21b8c27082c904cd005610381fb0446283c02181950096179c2d784570c0e18045248a79002a1b9416482090f220bb400c89c3002e292403583e914cd006653c8a490066093c100801908e2273200cc24f00660cc42a18057010a03c46e7401589c2299c0be81b108e2005400e80170032273451c89c313b2015c12783a71b9d115e0fd8223032a11264f48a7c84cf215c699420783f6088411189b083ff1c443878da483f707ec0ca870f0e1a1bfc37d8a6f0bc61b2c4b182bb150907ee0ca81fb03fe081c128c6ff0df629ba103c20709a60942103c2070dfe2832103c20707d6011475a85e70dfe1bd44eb8a71003201b43ea874e84a31794387870d0d95081e0be817313ad07fe0ca82210dfe26b20fdc5e50442065438885550686152c2a181fb134e250437a89b883f707ec0ff8a4d0c1a1a4c52a41ff83f606542f287110aaa0d0c2a58543128207fc30686931d8107fe37a800083f706540fd854b0bca150c38885550686250437a8eb314e107ee0ca81fb141607fc41782ed148e0ffc23241ff8892) (q (ReplayFast.packedGroup 6 0x23766f18dc70b4d22f63978573044922d62498de28c83027c05280550025185e2b88d4c8a7718dc74944c98b262a32263c4c70a5a1322253c2930612040c4df801288bb0eac2bb80fb1c4614ec22e84a7094a190404f80790c2e107a458c6430b7522be2b98728910f16440a081cc90eb0d2c1c7485186de37fa423c0130216044404e8e1090670dac0dc40498092383a29dc53b0a9e3312417c4930b4d1e8e2af85250b0a12043d144dd8a8e13723f0c5751bc50b0e056898505851f6634c868f19611f5631c84850abe33ba3c3cc5913aa32bc1fb8b048eb7157c41488088e9f163c6f1869d0b451d2e2b7874a8e4f15d42c8872704491d2e2c88e9d0e4f1a742d0471785fe2692388c3890bd515f62be87288e17017c1ea47038faa0732067c71f019d173e2dc86548807173c00d8403054e3372361c007079d1abe2af86b3108e203a354c3010d66189c300468186de3a1233ac30f0dc9002e005800702a514ee2bb853a886f15ac21b456781ce159a339c3e90e1519a61bf8a248ca715bc3a5444d8afa1b0a0d7c44d035d0a5e19d82968c030d4438b41fd85fa07f22f9c4a709ad17ae3868df28bc7122c67a42ad85e60a2415645df86de160439345c9830a1412217c5650d62144421745c58a321b6c38141bb8b0206ea29dc48f0a75170e2e1817102f205ec55345c38b862b4c0b78aa88b8705dc0b68b7482b7170c0ad816102da2dc20adc5c31552056c55845c382e205e40b28aa48b7f05dc0b08b928b2f15c4483454d891a169a17ac28905e914de23f8a8689a3120424288e0897712ec61186ef186912ee37886f7198512c675588a9115e18dc4584469890a21d2233c70b15b1115e00680070155112609382f70db60dec68343a7887614dc26142ef87122122174c38905650b8e4048d3b19e90b662ea87aa859b0d842ba82a1059a33a20f4ccf3147607a2166cea7049e0ac2159c591109213440e641238036010c091820884cf17ec35485ba807f00fc0bb806880f301e403a8012849f021401884d0842b33cc19481b8840f15cc2c8836f19d20a847338849039a021426841ff80b60f3a0fdc03f002e01a20dfc58f169106c601a8459077e178439441af8c520224215417d87a216d4215409981322da42348c848133119c2358b5880bb159461b4041805e0ee200cc0190082017404c80bf8e1e152c2a8883d1d6102666a880198082183c02e8015045e006402e8041017e238c141827f04f21a7434983310a960cdc2a18a31005e16840be8cf3110e06e46748e7d013201fc0db80eb1ca21d0a0bec5430a9616840178331066e013c0be8a2b039a36e4761417d8aaa0cc42a18ce91cf2099a04cc055013103c6335850280d7152c2a8806b1d9102fe020805d002a0cc42a1870d067a154407880bf14560af4758815f8d9e372c26b40bf82be1c442aa854b066e150c386833d0aa20b940be8a1f141a27841668dbf0f1635646bc89d71cfa28d405f823f195a29ac5e381af039a238c1778ebf037e015406089ca82fb0cf400a870f06621c3437f817d057a372400a833d06620af42a1870d0aa2135c367417d9cfa28640b4c3f311c5057e00a89ef0dfe27ea078c05d032a010204cc5c31d8d0106020822b0082006402e8099135a268434c80150e1e0cc419b870d067a086c07889b71ac233f415e85fb0bfa39f41738a590b7d03c64d686fd13410266020805d0436005404c89fb02d203c40af8a0082d300541fa83e913e227d40b3c5d703fd057e00a89ed008627bc2aa854b0a8615440af89f10bae07fc4f985f305b2280a04cc09911c503c602080190d3201743868cfd0e6a0e9c13b81688133010402e821b002a1c3c198870d067a026476580f11cfa0af46b040f1803603c450f8a6f148e39bc02281770b9103c600d83e914a2286c5058e6f02fa010c2e440998082006402e821b0d32005438883310e1a0cf42fe8cfd057e1cd4170824f04ee0264163816707ea290451f8a0901e227220b3ca6f141a29b44e580f1854e097c45a40cd82fa1aba04cca1f14320fd44d04041802a017404c822f11c626c40668215148603c451089e302ce010400a89fd0036178453d80d18b9239ba066ca21019a1dbc22440cd802a27f44d8801b14421c345248045042a03440ac806d0ea21ff46ac8e6f14f606c451c85d1019a38b20d8c0150e1e0cc4386833d1cfa178415e86cc81a308544d880d1002a27f45108331067a06c473e82bf14f60a9c485817d14cd06c600a89fd14420cc419e82bd1d122762068c20711c5026602e81b101a2086400a89fd1442283c6c0800b005600bc4ec8a3901321e043368d8303f6271422484e10ede292453383db1a6507ee5078337067a0b24173875b0ede2922068c01513fa01745108331066e0cf44f180d1053e0afc15e8e7d147208642e8802705ca283c02481f90f0219b4374882114fa01ac52440d193c606c400a89fd00ba28840fd82a7054a29ec4ec8e7d005628e410c8a0f00fe01545248a6707b603420fdc1b100ba08644f18a21066e0cf41728a0f059a058c48441b1803201740d88a5d002a27f451083310a960cdc2a1833d0566060415e89d914ce1684152859712b607ec3b78a7d0432283c17382cf12a10ace2a588e3003201740d88a5d002a27f451083310a860cf41598a3914ce16840c685971cfa) (ReplayFast.packedGroup 6 0x9ec29b47498cc21f52245c627101d0c9631d848b064a1e74669453791da22ec51485371c86164c0f489a101662892192c55d0ff21f0c192453794b228a443c81e103b6245c41680b51242161433085370e92207423e85850aba287252cc283145129560f0888c94a707a4512c3c51206258c45945258a4a166239ec2310e7921962c989a103d22192505c90318de22ca316c62d085525ae4468097116518b63168344924f0e1450548e1862e289222ec13308b9101620288e08b8b0bf42e248a986ea0ddc4934239816622a211bc237047210aa13ac34b1b0d06ee17d834f12d506ae0d58d3b04e9051e0a381ca8067080401b80330375294645d80b71141293e2fe8500949b09b465d4a498d6223ca4dec37f1379291e01783be948b10c43104a439a8e064a520c53d1c0d28fe2d98d26946b128c51c8a3500fd28ee11b8090947300bc01584d6946b014402a8a8c9463354433582ea82bf057c26c491f8ac2156c48f46ab8a0e12a46904505868a1aac7068504945f064c0a6841a945b39fc2804a238b5e3702355c5510d560d121f9c3ff07e62b6a507c51d12f11b262fd89f68bc71b242f149e18946140402f8dfa938317f428348c5890a231248cc1390b2624646f04711846a1c42427c02f109d23061a7834d1115149e01780390315028629380a10025025604a888510e203844604977890a11f447449578b5e0efa322c64501961a024a9c08d085523d64bb89570d62254a3f7c7ef0749211e29f8e4a9067236c48181ab11e51fbe5b987da8fbf147447947a58b5e17ec1df841a8a4f149c009475f8abe156c47846638d62131224fc09d093d178e1d989b28a4f368c5eb449f8146051a1e9c13d07a50f1628e8527122106be09e850300aa062a0a1c593071233cc0e681430ebd02ce0d781d701662232127c51d078902ce0598273049d06be0d788a087a704cc00943c58916157435886371b0a216442d885d0fee1fa43fc85990a6a14cc21f87a507a502ce0d780b31c850b8e43781db112d02ce12789e1078a22ec127826911e6093c4f082e31c0203ac696809d002600f404980df134e06bc4508587014e09a472e84e111da232424f86b7103219c41e985390165127e47685e312010b8e127826911e606bc4508587014e0b8c23bc47d11d90b8e48182e3119111d609980eb03190f1607c83151c7234fc1d0c09d002604f40398188855f004c03c8e1e84eb161423e8cf48167161c0cc80b708fa108c67a881710321fbc3de87e508ee11d424f80b30cca198c1d0839b104a1f7c1e2424f835e236c0d9c1dd114106be0cf85931cc6283c1b580a7035e0e2411a8cf3039a02ec12781470146288c0d98833006e150c12b834504ea23d412141af941e06bc2c989a1070607340a1882d04b6165442382af1381211e1c18a3b06d6030c3e08009108e3aa2157c593070607340a18a3b033e288c6d187c11a6a3aa42a182ae9383270453441af835e28a646d8a2783ca21e250fc28905e62aea351c05b002506be5078595042a029c72e8e5306e20ccc731859304fe234446d873b143e0c5c46481af0c9f1c5c48141af833e16046968cb104c606bc32786a2943f287c512c36b144d287e19386cf1b2630ec17d82f7117d286e3358dfa941f283c50cc8db142f078c4464a0f84b62836446829b83c221e2096c29b0259173e06a82430d0216cc2e74111801e001c08841ed8e5607b2505c20d062237a2504cdfd0b4d281624683ab082d280e29086b70e0d202e1c48206848f1e5c1a483750462091c3b341f383e207cc40546a78d4e38aa500c6610a6d27fe1c4823506d60b7c38187e70ebe200c52f8cf28e0704bc075870293fb16cc5e849fb8ae2166c246894493eb0ca43e049f385f6361a4f8c7e70a8e03ac68842df86d60b7a4f7cddb104d27b60528d3690171d1440549e38afe34dc4c48d2b013e03ac40187e693c303dc0518ea893b31c3c6b242e98aea0ba2443c36b110d275e309870493ab103426a42f586f20bd24e6c75f19bd1f561ac87d4939734dc1358db1013e05043f347898a461ac431387888e2f1acc38b49c985fe267a4e2c38905de0734097875e910f15d41508ce900620e1c44380851091093e700824f1a59269e2c089a6938738040758d2d1cce1f9c04f8802875b0eb472f49bf8bc20eda130c66106fa09824cac3830b26265441649bb9a2e0ab24dbc4510985070e1b789bb038626dc0dd445d827a1172247c07508bb34b4052c09f014a004a218c5d50ba61a0210ac1b70652394a079c0f31c010416247845c81e7164c25180f3020a0854218814700260f2426442158b26128c2bd819d039633cc10a8147066e38224ddc0391cfa2f7c34049b788b21a024d0c593105a0e0c6968e01132b093c0e649858b02128c363810709b1258e2c2896292d734346374961890a16624adc7e512811f9e1c4875f039107a61b0838303d1130e1b78581036206ec01c814d077e177434040e58282039221dc43b0fce130a4acc57109221682095c2d1025525462b9872f0b45253e2c78dfa9297351c00983b509ad251600c8558925b0f341e785af000e0eea495c3bb0ca52466281890d8c0e0b1a174c36b0eea027467480a305d124262b9890892170ee41db80071c91242639585a2920f16c421548e1805e015403f447388fe11ca361c6c30771))))) (q (q (q (ReplayFast.packedGroup 6 0x6e42ad80e70b06143423e84770b32206442a88330a1a156c2c184770b3220643388e0101be192a124c8bb1bf223420dcc1b904920bce12d88da849306e4073857f11ee16144c6849d0cbe016412489030eae236a124c65f00b2380406f855b11b63a8c32589010ce212144a041b981ce15fc2ad82f31ca620ac731832900b233a40dc80df0126092448188d10d72287a124c8b31176092446842f381ce156c47b82f300b2126406f8e0111760dd4327449989320dd445d4499837a228c2ad82ff0c961fcc1c742f381ce263447b898913860bcc23e8903093223423abcd2b01be017232fc9e311b50bce67f813713e10ab63ab864a849308c41a482f30ef609d415687c70d5a1e5c124868089df1adc277447d837a2322220c3111c61039e47980e7123a06f44468a190e32197c50c825b11ee01643af858308fa11023afc1ef1195197e72d830f026e197a38cc27714311abe28984988883143422045678db6246a073c91f111a078c073856711a6096c28988f68acf143447b825b1431039e4798567111a06f43578a1904b623dc24e88c901ce017448146af9d4628622b3c8f3111a28641be825b11ee160c2cc88190ce209dc2b380588cbf2ef46c88113031913be17b8dea89330bdc35744418b32219440c43678a1a1d6a0f7c28905ee197a0dec1ef14520d9c14f81bd04f201621b3c1ef0b2a1cec1b38e051c6e195c4bb8499096232ca1b3ca1903df0a7c0de827700b106f6450867706ce07bc16a81bd09de07744bf893b12ea283c4b141ef86ce19dc0de8e4304ee22ec71b831506ba075c0f788ec86cf276c702867682070d9c18b8103002a37b2081c31706ce0a4c0e2844114ea040c00946eb80fa064201ac03516e5142e1498a7501da11060d1844088b7116c520850a894f02ec05e84a68ce718dc4dc44679cd6119c38c86730dd51d4e1f28c808cff2e942758c768cf31d941054109894604221bec48512010d661ae89bc83df0df40cc888d116603e469f82310126240c505870906b218f40f7467783ae2232305c51d11e114964ed80591141092e11889ef0ced07be429885b0d3e1e6c14381ef049513be3df8e370cfd129e076819288d30c2c09f86df05d6182c283405980b222ea1e2c5b71af9016602c88c8822336ec0888a108537037c6a14189977a3672072c0e50147279468f405980b2028c2ca829b11b60e0c1ae825b062a363c47b828304fa1ccc48088b30a26160c2b084850cc2166440b8819103a1fc43cb867110760d5c33d867911da184c318857d11c63464356807d11e6345424e80df0312045c09b84ef06271b6c468429b91b622341c18d0b0a7a1f4202cc29b0146129c46d838300b2241416a89a10b0234ac54083c51222244c06f872d0b0a11a4063855b093a33d448a8661103220741898671107630944e784c480b3236c253888d05c63a8c16a89a1078a1d4c47b80c700b21b9446889010cc21b6c66444a791b6149443c41e1894e078202cc383060e0164727452585c61494053888c8a4b0b8c1ae8525094e2232292c2e311ee1454292888d0afe34ac06f88b312061d7c47983590cc6362c3ca452585aa2232253c57f1a5626540dc444b8b0a1204292442f84fa22ca0d5c2fb03550796330899a8147028c45d41ab8db610ba051c8c90146289c7028a1681d30b8c43c40a386ea285c1b380e9035638dc0db80a31c5e0bc448181bb949226920d5c44b03ca0b540538871035621ba074c0e91c6e342c29e8cff0376240a074c3750896157c0f282d510e21ac40d589a510de0bec3a980e910d6003c253444b83ca21da0ddc8b311a206ec47640a381f234fc22580a3013a14f440181cb1aae06223b3c28906f21d9c705458d86fa1632224c449109a37aa4a5c5771295294e0988dc292430fcc4904a25865635ea06ec32b01b9287656a816d16ed0fce50e83f30f8528761f683f907f62b7a4ebcafb1c4a0f9c57549219d322be2487c039077523ae4af8c3a8217001c0854237846e156219cc33506720c44172480d893a2034544483f83220adc0c5473f8e7e20fc35d4299853203bc58e41478b26051a474cec50d751d363a6817702c62ad23a6cad702c22e521abc3571b19197e2b3874d0cbd239628b89d688bf117c23083b50852004a416c34b105900ce1b7858119c600ca45fc9191cad1dee3d387c704e9197e1a98db6838f1dec0e3463385fe21d2212c2ff1b0d03b607680fd00250c8e31d83228467160468587a919621a1c131419b884a197c31982330335220e2c789508b4b15cc39785a48cc7127433144b38c7a31bc259885a90cb19c42b3463f8c7e1c52416ccd31d1e09d2414c56f09b1204e196823b0d091f0e6288c9d07ea2bea233ce6b0e32119a3cece6d10251abe36d86ae85c70b8c47642f985f205d217ac12105e914de1838dec8a3f0c0445f444184761f0a171c1e511b60a0c480827d116618ec4bb81e914aa23dc2c185150aba166440c87e50882240c4168d2c8473048436d84ee823f048408f892e83d314dc48781e503c214dc4ba41e18a6e243c3ce853703c20b8c11c88e90b26268443281e911d625dc47286770b0a147c41441e18a6e078444145378a6e21e2451c34b0692228a29bce430a6e050c2c980b314aa399c5298a28922f1264659482d81260cba3eac20d045d1f0e1c28d9a8f3b) (q (ReplayFast.packedGroup 6 0xd44189832f06020a2417a88f301ce35242968531007a08e40dc87ff100e1fc43d387730f6a2114154817f02ea0a7470a81f100f50bd640b87ad05ea0ab613b88ba83d3380406f84e104d238144c688f3055a23220a0c1411206223446d872d06de3a8c0f580e8828305040edc88d11b623dc0f081e911420ce44ed41419206223446d837d028223240de8e0504e6083a0a0c5131c02037c7338d2d06de240415688f30f5236c443c81d703b6027c05288a10282393c02783531176031c330830d0e990d4e1b089ca83c3096c0f04111870615fc1b08d371a5609ac088434f8b060d9a19cc0a7010d0cbe36d8c71109613ba0f4c1e90166021a192c0b711710bde36d896883930f3c126805b03910bce09c818a85c70d3c5c740bb8176252a169c30b0a1508e628c8238853715dc22f42678aca198a0d6c3490359040e07c810283c30d840f0424f8692109211dc19f0e21083e14f852483af056417141378c0e1e9209ac4ed198a12943664087826e075c09a808704d2223203cc07919ee004a093c4bb0001021e45988f3026a0a0c1078087037a049c2ca851d0d721b3c11d4087837a021c2c3820f171221743fc88c519e9083e09381bd0d9e083c09a860b1b26093c13383610afe262469b8ce9013e03ac00983d3155d093e0de81271b2623fc30588c70d9e04d4107824f04cf195c2588cc2849f23dc1b0857f19d2037c24282ac8497066445d829b11a108ee3998ccc810f021c09a820f04760d8444e824f112e34dc13b80930496223a11dc127010e227a107c127037a021c169855b05e60cbc404885d0a3a1fe40734127826a0a0c48081bd026a08ec1a980871142232401982f70a3a34b470080eb063201f41a880931cce22ec19288ed013e029415788f7024e23441bf820f027608bc175833905ca10c413388311ce50bde13b8134855b156c2c182ac8477238c28e8087037a08ec1b1837905ed0dee3a38a0286f3161c24084c485ef156c4638d931d2a21743fc844a847704d41a98087037a0a0c45088c909a214742c38e0101be156c2cc8819103619c43a3864b11ee240435b8e0101be34b4049823b0c26280c38082f105ee1b544768e0101d634b4052845d1c7a23421b1c8910f46227a1a9c0870cee2282197c89f03ae222a179c89d03ae2222169c89103ae21f214dc37b0e790a6635b82f70891092609f8d0484771574243839b0a3608ec40c85990a6a14cc21d423b8fca19c41d34201937606b20e8cceb0c6506b61b98ea083430c443ea4135826a236a09bc087114104d604381b2824f066409381b8820b04c414c40bb834602ea073c58512c1035e08981a101ad037609b8d62817715dc2ac84291295028e25185930272140c6fd8607033e1c3460284271ae2309c4d9891903520744194857c810f039c04388f704b6085450c4087810e028c073872301261ea445988ed1416240c42d863d0fd20cba043c0e701461ea404380dd020a01642c1890311c6157c24089e8814702ec05184768177028c04380e7111a158450c80af0b0606f446480bd13d2240c2bc872d16661a5469e40a39d4a039c04381bd14323a8c2bb85831192240c4f486af08f2234409b8cff061e151c2a4848111c635cc0c880bb0145021e09a808701ce1ea425882690b2a1ce432b8977122d04d60438ea512ee160c4768901116602f4211863b0a26256c21f40bd92d623b205dc191147208ea043c0e7010e09a406e8284810f16540438cff0a92396c44685610b06039c1be89010a26166440e883b01762ef445d8dcf0cc21ad44c74087810e234205dc13719fe396c14c8547017a02ec4a54087826a15840cb82c901ce15dc0de8a1907060b4c1d588c906a61c643b0837905e6021c1008d4508c6024c3e081ad0a8e0a6a043c7e307061d842bb819f0e1a0d8c70183450e3e118c74387c1010e09221bcc38301ce0eac2bb84d50a8e073408b88bb037222ca179cd7f01aa350a169c5610b061344289859910361d1c480847d11c60a7617b86db11c908063bb885f116624044088902826b04d410086af124508060de887c826b0b24073819f037a1654386820114320e0c1b187190ec2380c38f898f1d0e284409781350f723a444014135870600242e0812f026a09262a3894a84031c3427082c90dca039c2bb819f037a1c641008a1907060d8c68f82d3039a1ca46c885470c8613f41a2829d0b6e37c426a83ab089e134410ecba9194a139c63f42018e321c3416484e10dca15dc0cf8a1907060d8c22687290492080440182d3043a151c6bf8e8319e508762bb821d0302060c26a83ab089e13441268b03194a000c65a8c1f080631fa169c2c90acd09262bb800901fe0ed426e85c084771f9c077818c83730de4144858305ee144c36d876705a614e469c40e781ce23ca06ec98901ba04bc4e6880281bb0e243f381cd01d61c0c2a380dc81cf092417982490372039c47b85830a1a08ec02c849908ee13163ad89028933039c0dc824911ee380406f823b00b214341bac5830ab611dc156c2ad0b310cbe19788ec8477127428685830ab606f423b8599103219c411d83750eb609dc4bf4375837a24dc4ae896312c908ee1c4819f0e1a38042c0898706de037c34284c504761ab41a282630d021a4c2e742498372039c1ba88f71cae20ac731885100b209244814375871a) (ReplayFast.packedGroup 6 0x196a09bc92107e604dc3e183f118b504de1fe8e76825b00f436788ea816300f405888c3115a226c47c88fb06ee1acc14741259cc21b44350876d0a0d040e49083f318420fdc60540e7807a260205bc03d11860bfc46a405384fa014a03dc03d118622dc46a88fb119e37e44774075807a230c05b88fa80b3168c45a873480a702cc2ba801111ee1d3c05980530aea004447b858f1bdd014e00888f7016607041b5857505be029c0db87751bc6163c43381b10c8a1c34006801111ee067424b842b10d20f2403a8137083610c42a240118022014c02c827b0702363c7028e1b0e6501660088e1b01ce01ec029810300b1039e702801080bb14440738b888023004446440338b222712008c125002209e40294011816601743898735106e050401980110db624bc4b88377025a265c4b68d4b1271050601982f7002302cc27080330dca017438987350aea1acc67286cf01f6352c3918e9d1bb2168c66785470a2e135c4718451081e00446978d5480bb236c01980b31206014c40587a9028224bc02e893082831ea4468829911e504b61bb89c880bb13bc56181ac8067017402980b3025a00cc38986cf0e6a0bfc35983111875017602980b3025a00cc38986cf0e6a23d4029897d0aea0504389893b12f218e402e8ce101be195c0e28311108633a4052832b14e905061b58ce901be01744bc412d8aea1ea407d87350b46151c26b8ddf0bc2372c49386cc806704b40598801028224d40198d2c825b04b469687350d9e264c35b8511199904b60ba81a5016604b40198992825b05d40d2837705fe0d2435b8511071e1f243a38a8b0e0e1b54307812d0e6a1b3c18886f4834b014c1c280b30aea06741b5823519d2037c47986b7034a0a1c2f583450e6a1b3c54c41a586ee0bfc1a486b70ff505d60ba87a912fd05d60a0897f1a5a04b605980338066014c27081c5062205d4052807314ea084409681a082eb014c10681c51c020dbc3868385100215d4270819d0c4a204c34284c3046609bc4ec80890fba12bc2ac844105ae166c0a78d23082e346c0d0414184e2014a09dc03d1265049613b805282231e740d640538166386c02988c881d31444073cd8b04cd039601e88d511ce12cc456407b807a23ea02cc2d5007a2354477803d0356233a029c0e500b2014c03d80b3100203a406f80fb01cd039602980b300f60394074c5750b22210c4fa8ce881cf0d54359820112d902de40488ee8107029c142406d87ae01b203dc8bb00a602cc2c8807b1212240a03dc0590166039c481405980a602cc16688da80a7228445d808300b201ec45480b71a9603a40628723012603ec17f86b303320d543898709053e1c5c155838f116629442b486310f8a1f1c12388ed04962cfc24889591482372c02940e98556240431c88b2816f0bfc4cf88f2810700f444d803d00b201ec3bf80e903320d5438488b70d660bfc05b8d4b0e4622b4049823104ea1c5c15587c50f8e14bc31a87790f421a7c3cb87a7010616346ea828d05160904092866503e503a601e877f139223ba03dc8db050601ea029c723036e03ec08280a50276062c0298a2481cb037c02e407b917601ec02c80e50eba037c134805d11e5039603d805906aa235c07288d31a961c8c45280930462375c30040e58aca235c2ba880f00ba216c06f879b108633a4049836b114a08c4413407b807a0164384807b1286249413481990b16252424e88090aca017442987bd01be34ac2bf8423128d01ee03d805880bb1274288805c80f700f41aa871311aa09a4477849d1012144442d805d0f36037c7548d2b012615fc13e875919a622b202cc8bb120602cc074805901ca1cac43387a91a5a3804658809301be18c447688b311e638d42b1807a81d3240c45d80590166039e48087a911e6380407580df05fe093c35b85110f8e1f2433887470c96131c38385630732183c30988ed1046238c247841e81cb1cac4e3408784863a3202cc08701ca240c69b857f1a5603ac05280590e5e282202cc03d04d2264402c813b155d03964bf803d010e0dbc4bd82a1014e027c0f68284810f00f42c480c511b60d8413480e5010e266449a898b1326294439881990846158c24e89d303d61da40e38972810f09a40628589126a25344c5899b13262944063819903ca021a072c29f050609a4059872f04ca17d41938686816700f447e40b1807a25ea043c49d0ac6108c50089d1016101ee3cc87f70c95016601e896f053224ca01ec03d144e016450b803c80b3016401e808703ba27fc450405981ca01ec02c803d010e02cc47b81e3111a352c05388f308ee0d3a072c07b00b200f404380b311ee078c481888d1c02352c05380df0fbe0dd4479407b836600f601e81a5141a021c13e803d034a286201ec0e7141a00f413b88da807b236c01e80e71c8621e40eb8d37013e15fc695820f0222352403d83830ec20d8413581e101ca03a40a084790902238c3c183ab0d1e10620a0c8db007a039c72181e111ee1614503805881d321e40eb80a7117622cc3a4890081cf223407388db010e0a0404380a712ed039e04380a711da021c6a588f3007a021c059831f11ed01ee02d805f1a3d00f601e8903111a236c4d38ea3010e03a201ec1db0b0605044688903111a236c4808d2d1c020df406f81e910f2075c28a8121014e027c0de88b31192))) (q (ReplayFast.packedGroup 6 0xc9e28788e2864b0fac471432387d2238a18fc3e711c50c261f288e285ef0f8c47142f587c2238a178c3df11c50b7e1ee88e285af0f6c47142cd87b2238a157c3ff11c50aae1fe88e284eb0fe447141998b1606620c1c18304e905d61a0817481d718c40754135862e04d2108c45504210aa62b48672814b15e4052424b871a00820ebc5790495011e02381d6854713e4353401586620052058c5d701610a761208368833306644064299800e0eb214acbdd1d3e04da085c5d7121d003e007810a851f0c9444f428d87da238a145c77d0b190a266fd84a314590a1e25189e11bf604cc05d4281910a0754469427b911a075446d418383062eb42758cbc834f069c4314275974232042748c9084cb0994480426f8c5a1562136c41b036212340a6426b8b52378a134c3030a3d099e44a81d310fd099633088ba84c71b9402d41658326170c43c415b8316056a0b0c16102f2059455a416197620584585424f8c26238a125c6bd096d04de09b841f11c5091e24488e2848315cc05942398786238a11bc31311ed06c620e81b111c508d623388e284670e6c471423189e614cc2784215811a1a8a108cd350041083e29488e28293052459184c9121a3622106c72f1bfa1692100c9dd04021bb437c8cce840333643778cbe82b7056c43c41f38a92168a0f8c5c71d2d07b62c4823883d307640ef887a838b071444641e587763ab41dc41e386ba14da0dcc731105d06de0478344836712c409341b1836206dc0d981b915d9043e341810e83c316cc75b41dd878a36820edc23f017907460e8892a83af17c470e41d18ca600e432841c79656320c21c8c40838b077c46d41c38d9e043c04a8d9316f1070632688b0837b0c241b241b9836e0f8c58341b7836206cc1fc83e115dd06ce1fe83fb0ea506c64eb8e2507fe0fa463c41ad835a05ec0b18bb0835b30940b28b94834b14fc722418389ca139c5dc4175867e08da0b7cbdf077233ec2be41458a822f8a09dc8471bc504d601982ef00ee129a096c4090ed904960a68192822b2fcc62f825f16a1040e5858ac704be2a7a07dc5a71b8e168207cc5af028903ae25880e784ca02ca00ac33d002a0af2072c2cd0165032e3138714816f28740bb816f155502c6208802f0779029608086c709b101ee46d807583b2228202cc5751a160082029c58f0c2d00f60298011062e238407c88f7052a34fc16f83a0806b0d2c2b5847f012e18ec211843f0fda1f3c3cf81d08043004447b8021007a00d42c785750b46256439a403d8042004447b85750e9e008402c801111ee15d401e4059806a008400888f70b1e15d402c405b80ea01ea01ace01006a34b4075805b013f01cc052407b949a09b461686f719a901d6356881f04da32f437e8c2e80b7004447b80210b1e242401a857500fa00f624b8de2806b004447b819d0042163c2ba870d1bc6014c6968e671ade156425480931c02037c48487a906de00d421886d1115e114c01e4035804234b42ba836f00a6004447b8de3006a22bc229858f1212380404980df0f5200f201ac6ad1c0200d402980df0622236c45188d10402232201ec8db116623b448088c9064623ca01ac0210aea004447b858f1bc624240c881b108ba125a010c05b0456016c00888f7004201ec01a803d0c1e238c46180b700ea23bc1bd885880f7004447b805b00f604e4114819080f7008402d80530c3e02dc058402180b61ea4010807b04c639843ec8a4480f7016c03d86810d1a1cea03dc05b00421ea473086991489008670080eb0f52016c0298d2d06de160400888f700f6098c6588e610196045443480a5004101ee02d86990e75016e00888f700b6039c072809f030a061c03d857b0fb6128c0db8723074a28e419585e11b960eec6d386410a0d027e072801111ee01ec01ac0fb0fb61c8c1d280351312062c681809f07a50396073805b00a6004447b807b01f6085439183a5075e04d404982f1016209e401e88fb01ca22da03dc05b002223dc07381031cc620ac03d410385e20c4401e88c311aa23ec47786c5133d039e00888f702060494073857b01f6128c3918a390fde11d40c6813d0149039e01e80e700b61b3c4af812d19ae1bfc666412580fa040e01e80e700b6004447b8191032604fc07d89550259039e39b805b80a6004447b858106de380469687a9035a016c0c1818701ce098c73080cb034a04ea073c73b1c02016c0c387a9035a070c073869d026d016e0d687a91c02004447b805b04c632c42ed81030302049209dc03d0f52070c1198dfd02e9016e3d481ad0386380407580531a5a0dbc00888f70276398c72b81390e7621443248b43014a0a8c02d869d08b504ee6968e671c0203ac08180730026022402980a510a21cec0c087a9035a1604386801111ee04ec0d985df1cc21db20d9c5070546177a09dc01111ee067409d825304320baa09dc69d01ce180c09d4103807a1ea40d681c3002223dc0c8813f08ba25544718495020506b66968e0101d61ea4029836f0b02004447b81ad04c632c473080cb08b2045443480a5046606cc0c38695083d06b600888f71c0203ac3d48d2d0e7606cc0c381ad07920294261869d083d06ce00888f700fa06c66968e671c0203ac15780890f521604386819d0322389c0d6c41d136e106a0d2c115138e141c69783d082eb1e1c46f414188a2) (q (ReplayFast.packedGroup 6 0xae440a802902260c4401642dd81660704395858f0ae6168424b8019020a128c67c80ba857302cc00c813f053b20fc15c8928838302cc6bb81c106160f8c36741c185ba04fc1bd410d821a1b9c09f830b146204346f185070dba11a420f849703820f9439a41c183820a72169c23318c10ae609f858f061628c4281854f0a0e04341bd846905723864169874f0616031c10c8a4b13060cd439a862f0d7d107e086874e86e3240447683578a76216c3cd827d11660d5c156430186021092125ce1b04950d566268c8b02d2324c225822d007e305469486f706a906ee1c689030166163c02c888d0ada107c450819f1ca604e4400882b1cae0cdc1b888d11b222ef410a82fb0375107e1c680b300b207560ea888c87c715cc373412d9bca163c09f830f17b237ec0c8860702590a9e02882a6860f1cbc02c429381d6195c00041e385260c1c1ae8e1703c50f76515823486b309f4023c6570962011a137c06107c506660db826e820f02cc15a80930eba041c47688f30ac60664398872f1202240c15486370d6218fa0ccc0b31c3621e4476875d020e23cc2b1842301ca22842ba835911a2047437388f702a21b9411b89e703310ece0ec88da87531ac444f439d888600e46e88e46872f01dc01942a78ade01fc51a800a81a300fc3104047808e0f741d9831f1889011e62e8cb705be320a01fc21b0c36348c2ec841f01a2000c11485d70baa18742d785bd07521db41638e7f072e00fc153839d008e2d145b0871b16810e76562835317f5011e0238aff06a63282153cbf118aa011c5a7403f8f1635640fc839d0f1635640fc879105da00fc5688353182d00fe1538b01007e2d8a1d4c41f0bae1874115843e873b33c460440d18456086c11485d90bae174c2ea861b0c3a126c0688e591d3e39fc3298191073a0ea42df8878873b06441d48a9f158e0e7458643a9841e0d0443840d18c3608a430e849b092e10b42ec85d70ba617542de80d108a6116422485bd07520e7454f43a98752115222ccac707522b02229c2290c3a17642eb85d30baa114a068c0d1008a010c5fa83a917dd03462248459089a05dc068845b979e0bc45e9445987520c8c0bc8c071796034600d80d088a715c40428449085a16f4229845915b9114e22483a908b6114c226445b97ea0bc456343a986a60ea422444598b5e0b1c21685bd0752115637e8acc87530b5c25c8ab907522b3a229cabd15da009c73787810cda20841908ab104b216aa1cec5bd15ba2af45848027073a348c585444988921102046caa316d20d4c5aa4085811a0214231444d95a6302c1788c108897112c19183531899112e57b82d715d111262248ae505ae2bca224c32306a63122220cc61190e0bc4586443f887e313c56d8323187d10fe21f835305e231da21fcaeb05ae2be221dc2530fe910c62ce8944884b083c359848a883f186c480861d069110764878dd1083316bc0a5800d07a110467148c2a82c7295c1558a6281d3058c07442e196163284155833f061232e462f82e11909100e584830919050ffe6608c3317d22c6464a840319b50ff662f8c4706462b8a1fdc71f0a110fe66ca81fa87ef0fdc1fc831f064a2c221fccaf1055e320a1fbcb13196e0c8c64643f587e62c24570816916250fce1f98c5d055e319a1f9c20506a632da0dbc1b70ab10fc61f88af116120b5c57043f187e231741918c4487e30d4c1788c8287df0cfc1988c5c87db05943a1813687670f74633439780063a6c0138ada84cf1a640d841e986d21dbc02d414b8b620ecc215410d87c20de443c810d1cc607a2086c0b30ae20de443c856f07c2398c133837f06ba0c1c72a810d02960fb41cb859d07d204da1f6c9f907d708840f143e9860e0d741498e4d050634a4160c21b0cd10436183835d06f202cc2b783e104820a4c50986df058204344fc83590b3a1cc409b8e4d0c410de6059813f06160de40c843e7846631921f2c30b130608640c843e393061dbc33443df8a7a14fc1ef43e18aea02ca1efcdab0a010f760b482d719190f6e24980b2843b087433f84e909ca2e721eccb1702d22ba21ebc3d707b22d7c17a8b5a87b309d418f8b5687af2d745ac82f716c90f0e1e18b5116b20b7c5b243c387862d340b48b5a87870b5c18f8b52876b2c9c5988169165d0eb651f805a874f21b402d43a5802223da104c08904110e861d0831f05ae31aa1d0ccbd05be318a10ac56f09462a3410a8558873f0b5c5734209888e10aa026c5f7009a172c5e386230f0219b42f786d904110e762f880470c461e2c3c985ad1c75030604280c10286030a1cdc58f18090a2e2d7876c84c3001c1de40e985160982071c0e301d108f611e887308c10e162ba80110dce23da074c0e90f290d7e1af81ea8703093c480437d908e1b9a1bdc6e706f314fc423866b10ad0dde2c785a70b46102444042e38ad20b8a140c28111310dd61ba81d511b10dd614086b111150da61b4837518ae0b5c651437585ea0b346304369990e31241468c7c86cf15bc304436598d20a3465d40f18b1e0694078813a86c70cbc1b041f38a8207ca1b0c23919110d5664d8ccf05ae31d2037c3d700dd019e03388e286a70fd44714351873e238a1a7c39d11c50d2624188e2868b11ec47143418a42238a19fc3f111c50ce61f788e280cb0194471433187f6238a197c51711c5) (ReplayFast.packedGroup 6 0xed21d4cc1902d2305a1bac2d718f10da61b3831f02d230fa1b2c44905a603ea1a4c43311d90b4e34c814a859718e4147426b8bae09aa161c349120109ce16d81a31a39095622480d102c6293a108c5db0f5507a625184d0805b00b41b28275067231820c3c0d102c62702086c1c10296090416d81e9021a1a3451180d10752052c0e0824105b6043427d845d03d213bc3468a2301a2033c32b844904aa061c13980fa830f105c0c88d6d1a620f240e082db048211740a280c5147603b447689011b2611fc65a8ca30dee3072086c1c108ba07a4277814b098604dc0c38181027638640868211044200aa086c1a5089207a40c085030276181c0e082db04820a0c0868a3f05961b8a108c1c105b6090422e84c311da0a041ba821109da0b4a108c1c105b623b46de847f120204b609688a0805706040c384490056050c0e582c31b22044a0f4c2110bb607a424a84f103820b6c120845d06d21e3432c436984421252128c27b1141084624a84f1031a070416d845d042209040a584fb09e6105412841e9892a070416d814b048213ec0f4425184a20d9c37e836889f71a34511807d01a107a60e0824108ba1b3c24a84f1031a0b6c10881e9082a13ce27f805a83d309043678d9303d113c60e082db08ba0844224814b0482069426185c9062e01f411683190c1a22fc6c984ed005a318419c8cba892b064c0a5869302960e5424a43a98382117403e84ef075204da277c0391abd0ea6346831909290dd61ba83a9050113b61a0828089bb1124265425189ba13b417a825089db302416b8c0e89d733ec02d43a78c0e0e9a273ccb718ce0a3465444e58eda19ac1d344dd9822305c1668c0a86cf0d9c6278c4105ee316a1b3c36718ee0b7c64e4367859a0ce4640418b89b2128c0c083668167062c059412d825a02ca125c24b01650c1e18380b2886310c40594397872e02ca153c2a701650e161c280b289b32f6405944d790ae02ca1b3c367016513466d780b287370e6c0594215842a02ca264c8870165083610680b284db09b4059405380a602ca263cdad0165131641480b283e707cc05941e583ca02ca261c7e1016507460e880b2821f043c05944bb917a02ca09dc13b016512e644180b284d709ac05941a5834a02ca0a2c145016512de34180b281f703ec05944b38dce02ca09ac135016512ae41780b2806700cc059405980b202ca174c2e90165129e40580b2894b27ec059449d92b202ca24dc909016512664a880b2892b23740594493915e02ca248c94f0165123e30b80b2891b1d2c059448b8e4e02ca244c74f0165089611280b2837f06fc0594207840e02ca159c2b30165121e2a680b285df0bbc0594485906e02ca241c6530165120633380b288fb1d74059447b9d4e02ca158c2b1016511de74e80b288d3386c05944679b3202ca150c2a101650ad615a80b288cb21240594463912602ca230cdd90165117e40080b288bb379405944599bba02ca22ac5a90165073e0e780b288a736a4059444b8da602ca224c58f016510962b780b2883f1cac059441b8b2202ca207c7310165102639780b287cb124405943e3891a02ca1efc5a301650d0e2d080b2867b167c05943378b3a02ca172c59b01650b6e2b880b284a30a34603419590c202ca0b8c5af077905b60b8816d161102fe059854b068615542a885430b4610c41ed89fb0e1a02fc13e82770cae031c13284b1150502fe059870d0a96150c2d183430aaa154421883db0e690056059870d0a96150c2d183430aaa154421883db0e6a27ec16d801500c60e545178556802b02cc16d870d0a96150c2d183430aaa154421883db0e6a27ec1ca8251081e02fc53380bf14421c3c2a583370e1a0cf42a886fd0dee29ec53e883d002902fe19b870d067a065475880bf002b0f7c172813f030200540ee43df8e1a1d5451f8a8502023732128ca2f135a09444d842db8166152c1a185550aa2150c2d1843107b6102416d81911ada3ac4533846514410f666b089d4852708dc14943a396de02ca04fc09f11d908d620d823486fb1dd4059437b940a02ca1bbc6f70001092609c8a8c848f09dc06242118bba291a0dcc24f1901062e2558856825b06e41ed87e104f50436086812d004204fc375412d861e1cd2086c0b3004204fc1bb8248813f091c480402d9956315c0b48ca2805308cc4764021831600846b3812c8043062c00c812d005204fc2c7859d04920c44518802d151a215c015810d0a9e12ac06b802104220a0c04f849686f31a7424b418b83160cd66bb80b2831704fc19a80b3070a1b9c1be818b03220f7c1bc86df12ce0f4219ac13f06170dec05942eb98c2321c16f8cba85bb0abc1a98c6c85730f64588412d825a052e2d380b2825b04fc096814b03220f7c0e0cde3016506a619882f5051a2b620a5c13f01e303c4059412d827e04b41888a30825b04fc6a8812d06220baa096c019027e1b7c27d84f507a2003400381c1026e04b40c5814b03520e8c14ec5970165052e3a183bb029637420e0c69902c700fc694412d825a058c52d82af1351058e1988275135d04b60b189aa805302cc0148d99025a0a72014c0b30b1e0704014829d142a1b4a14ec0b3003204fc14e86ce805302cc02c858f038204fc2b9872b0e3e1c842d0849705ba09240b782b9005239843b6885682df00bc0b740298956)))) (q (q (ReplayFast.packedGroup 6 0x112422582d3005503c61a288ec817711242128a3481630a341b3408d887e06a421f80f115ba0b34576406988ba24b414a404d890a0e1c1038734803f01ec00f40279c8e02c401c819280470e941284017800601640018251002e106c67f822b045234c411b40038046006c2fc8229045609f413b8191000604e425c80f907e2031448088b304ca18e4147808c800709dc13e822b0046005c00d85f90006240411b88b308be119c06280f9011a0b2c1f8400384ee08ac1148023002e006c2db821f065e1134378844100062c442048d611a0221b2011c5fb003617e4114822b04ee064c01c8e47037e23dc0118265065e0b82011c5fb0072391c0df84cd0b5e243c11480170bfe110c0118391094a0cec1738236804708dc49f837f19d9005e00b804d0bf6008c115839f15e9008e00b85fb004e008c00b822b1d0217ec54e85ff159617e458f8069089e000421680bb04462afa05dc5cb178e09143c087850cda20d419086610c5501a612e8043821602ea00bc04d004617fc2fd835306462fe462580431d022cb41118bd5002e018c0bc80690ea235645e38001089e102c05d404d8bf601341118be6809b17ec1158b0f0bf232242ff8c0100460bc46318e81166e006c0268496817708a40b2404d999232242278001178e1e043368e750641008e2fd8023009a3224184822b161d013601185fb05ea0cc4013c22b15e9008e2fd8ca518fe0c8c1158b0280371a6434d814a800708a40268223045603442fe85ff02c6000c0138c8905e2318c73e8e81170a2cdc0b98ccf066e06d40c981a6800703c473e801b0612000c5fd8e9b194a2df41528ccb059e05cc3c5878f194e35643db8023060a08fc05d871f01f1006e6448bd317ea2dec00d8043199605cc73240f1887e0c2419f8c40804f08a4026822301a217f40138d5d01e2116a013c229009a088c11580d10bfa17fc2fc8163004e39f4114822b02c9009e2f383f1004e0bc40228bf3179e0ff4374801b0b96188c09140278bce31046428bd317ea009c2e886231996048e3c58d59104a07e436b829f11ee06fc73040f181a217f42ff85e70baa3574078835518822fd438f85d1059e03e411f812281e3006c2db82f1008a31945f986e90e3e1e2c36680f91ab20a7c11f81f4809b088c11580d10bfa17fc2fc816315a611345f68bc9182230a46128309182e3a04592804d1aba308a05dcc9f182e172c17f81f8816700541e0844905b6123c01584a3147213640df801902dd028652880c5168d00ae11580150782050c015825b0142091c1e140a18056096c13b8a50810b021461082d7181902161e082df075100ae11580590286008400a83c1005619740428281120213b41278a6114ca316c050818116fe12d425e821705860f041e1846d08de1da441c867a81431aac26b4085889204e46ba402b8286089c00a83c10892016403b802b072e240427680bb049e32e416d83df014206340c583d30e6a1c7c04284710785028600a83c1028601640158397050213b4480824f18b60d3c1a88227184201dc0c080b3175a044c14f822104322f945fe866f03f100ae0398077028600541e080590266060407880b3092e00ac06280a0826701cc03b8143044e01644ce818d018a04cc05d80a181420a120c5c281120213b412782eb16fe12fc62d416f88920f4c27c8272828700bc1de8cfb0162008400a83c1147e277c02d4015889201dc039807d00420054453816f093a050c0a2831901620ef467d83ac82df005403e807707760ee4145818a8287050c0398015114e01f403b814501620ef42d780590eda240427681b8828b117419a84a3092e110c2524143802a01f4224825b0272394c45f830b0652128c0b78041093a1cd2061c5650e2902a61b48c12802b08ac054807d0892089c00a82fb0692030a077cbfd1972097c5b240c385f601f40398227089201641da818101860b6c24e83df0cd61db402d886d1cc21c7c07680851cae2404276824f0b9a2282061c22706e902ee140890111da13b4127823318b5005611580a900fa01dc00a818b008e051409c83790615011e03e844909320a0c1ac4015815208ac0238015043201f40398449093a00ac05d814504ee0ab426780c507860e045fb825f191d02ee22484a309a203bc05d402b88920b6c1ef8221044e01cc03b899d0286092409c8e570056141c0618e190109011e113807d00e60f8401e8059070a11d44f683070912011a1dac07d00ee11240c683d309ee0dd400c827286eb112417d807d092e126c27243498932139219cc8ed050213b41f342fb80fa112425184d10302286a0a2c22b00fa112402c814505023104640824f046623b424e8900828b0164276402980520a02054c2fb00fa02a41da8364815301f40a2810d098e02a418c8283013e302462786ff18a102a603e81a5117e051408684c708ba130c03b84ed189e027c476843504fe02a217dc07d028a0434263833905f608ac1a484e685f7043422e82fb06e90ed60d2828304a90dd60a284c711d90ce603e8145021a131c22e833905f623b21b4cc0702d23042152c00316fa0a9460b40a9815202bc04484c6851b0a3413a8368851b0dd417a828d18850dd61ba8c508753302c18f8c0685f701f421680410042130c11988cd044e08ac1d483b504fa0bec46943b5910a10b405788ab012e) (q (ReplayFast.packedGroup 6 0x84246804080430e840c58c4b02d2324200dc0050036117c14186e5013e008200dc00707ca08d46ad801b0042001447b831303420c44050402182e604ca00dc005000e08d41f28d5b03c21b9448781a106221f4c0c74007800e046c002814b0036099c47b8311030a08b437280728037001474f8bdd000a052c00d813701ce01a4361400785060084015800500c20f3c1e68e9f17ba093400385af04fe08bc0c783bd020200ea015c00511ee00ac04f836280e7060c10e82f704ea01ae04f8c888057008416981b1005e01cc015800503c20ef4372810500360a6c349814a8057008416981b1005e0eec2f080f11b7900860028295016208ac046401b800a0084035801b0162046422988f71872052c197823918ee1a24015406b80420b4c0d8402b865e0262010c005074a09fc74383ce800b112424e827f005603d403589bf1ad600841db8a3f0402107c0208b8b000a23b4459863d120501ae19a869d08b900ae040802b01ea01ac34e80f880d700ac34e80f500560f940358385061604e4141833881031a6c015c06b01ea0204015808d1aa639fc2618449034a06bc0c8831712cd00ae07a808109be00aa040c137021602c2035c4250946135407a8021089201ac364828880d703d42248081093601aa040c1e907ba1362035c1e90202109425184d5078a03d401084490eda0f440408137001a04f44f083e500d637344838252823b06c420b803904d5042e1e0801481eb014c1ed845d00fa042c09d812d08be03d451f81370a4e0efa085c3db098604e4084c28304a103d61ed828306c9039e349829c819f0a0c04f814b019e06c409b83a501ce107c18b827f0d9e364c45981db1679039e36184570c2a255c1ea40cf826e049402d40c98812052a05bc0b711d902e626183a4816f11fc480401f847205aa009c1cb039a0e245de400f826e0f8c040823503d2004c24184a3084a1124067842708521114223801f001e0f2c6b882b5026e0f9439a8334803f07a424182351aa20f446a48607078a12440738d09006e007c0a4831b045d004e24186c10946109407a81010bc6042422483e307ca28d412a82350026033c040c081016e298c1a98a36816f0abc1028a32810326bc4d581691345004e21384290b760f2c0094067884a03d42f940658a2223c41b8888480930a0c04f4043911a074c45040058086001402483090646327a024c0430092001463d83310805010e024800515e22bf417a8402800b01241fb8049000a0fc2013c69707ca0202002c0430092009c002806705ca00640328229016e21e2040c69b08c5010e021804907ca005e00b80d080cf32641918cc6804f009c024822907ed009e56a806710f201241f883f70102110c4da8af1000a009c1cd823911ed0206085816480cf05ec5844065873a042a024c04907320fd42fe80650d320342032c14b0bfa1a6c0684049819201940408067023a04a46a88c0305b6001465b83311952110c05c80010092093447b84e9176d012600284e10892156427b8bb705a201243c78de702ba1bbc5c38e7d19a104a608e80c900ca02040028e9f1aa6001c723839b0886117208ec06518ce17f4064811d0256019a064c0650102019c00280c918ce04a4095c3ef18a504a624b869718e50326496844902e20794004800707a205f42d783b709960742040ca7702ce28f2033c06515c22c4c2eb85fd00ce03241dd406785b617f42eb89b5000a3a7c6a982c70892001c55083bd0736110c57e833d025211ac58c4065800a019457089b5161209d457e8067163639f4555814105b6110c05c8d5100022b2404084e10892156427b812b156505062f089bf07760024003892d02fa137205cc2db088610ea040c8f7049a13a455940678df22c22032c1a7055e050403280670556327c040844914d6001405c816d02e310743a140b9855e0aac64f83e5070102060308bff0bda093449681ff179a2ebc2288b6719822cd412f8081017105b60b68b8082830aac1578c9f028201845ff824d0fea24b40ff8baf000211445b3804907f22cd20a0c2af0556327c53580050892050421284a30ab2110c20c83bb0012001c0be4141921635445ff8141166a11242708a6b000a0b6c221855904a613dc0008baf05a201243c787911bce0bb40ae81fb17022d9c01c8171058d06a61e783cd0b5e09820d3c60f07e5062e1d08c8882e705cc57a831f162905ce19182af192104761f280d08237103c0a54119884a0b6c32d40b98172046408d867881731d143a087910ec6082c08e80b88287128c12a41238bfa034207cc2b905ba32fc1028c64819f10c41ef409f874a08dc22f825080ef0164128402d80ee00b420784091446034404f818b0eda04da04fc02d081e102451180d1024501561278cb8805b01dc349809f005a174c69480d1092e17f451181a5011a090412a845311ee0874128814f1c0100b63498173019e050c07c809f00ee062c09b80550cd600b20c5c693092d05ce0a18693092e01a20a1c693024701dc24b80b081f31a4c03b84970162043414a4077909e03e403b8395092e048a099cb0f197a0c946444123909e01dc5c5842508c206941fd40778d221a3403b40f98816213c0b240a9865e32f2042c085015101fe0ef888c80ef06c409b8069171500b603f802d00ee21e41078ca50dda3272015c0b1011a) (ReplayFast.packedGroup 6 0x2404115807d055a0864127832f01dd006e12780a8802f0c6400b8003003606441268235032600e40108e7d04ee08bc6d9805a804317942e3802103cd006e00183a5002e006c0d8823507c600bc1ca839305ca0cdc5178193032200e4069803702260ebc0f38017003608d401783950326000c1d2819101a600e40d883e307260b9419b8a2f006e044c2668391081202fc002826300f2068c6e881990982022404780d9024e095c0754037800600842f483bf057e078c2d8829712a610ac158800d02ad00be00b801b03620f8c11a802f00420c546c785e9145e02b2017c017000600bc22f84bb08ee1b3c3728200805f07cc00b801b03620f8c11a8003074a00bc187835f03d6064c0c880af065a00e40988079048e0242017c0030dca005c00d81b107c60c64517805a80370c6400d80031c42005c0c9819101a6017c6b683d5005e055c25d8477074d00be1bf82e7065607aa00dc0031c420e9400b839503260644069805f1ada006c16d83e308a604dc14c8157075619a4089401b80060e540c8805f07aa16d42db8d6d0326034c1c983910812388400b801b026e02fc1728337005e055c0cf82b112a6156425780211a8e090c741402f802e19a41e2805a803700141ca8191016e35b400b840116d5005e001801b061e0e940c9837f006e00f45298467000a0b0400b803f04fa086c17386a5005e195c0758126805f0f8c1bd82990225006e01b8003074a005c00d83e306f6121c14c839503260644069811304ee00ba00dc03700060e9401e8005007e09f413b801a802f001400b401b815e08dc476801b116603ac0a5800100e2099459d8097111900f60238467061e000c01e800502c60f8c13b827d0446195c68984cf09620102023c0030dc900f62fd8003000a052c06481630dca07846d086e10cea105c1bf85b9032633e413e803913fa191c22a8393044609dc4ec8831047a03ac02040378bfa000c18c870b0321000e0028037007a09540c380d109ee000a01ec037097200f4212802108ba128c203840d07b206543508482807b0c640028053097200f413e8656807b09f401b803f000a014c03e8191097200f415184a90d9606ca01ec4b9006e00f4203819505b21864002807d032204fc02986e31a4a12c41118277008309941ff403d800a014c03e8193016e064425c810d023a13fc13e84b118360ddc64f4037806e12e401e801507821124212802109462d2426c818102bd00f601b8015078200140598047000a02cc03e8040806f0c6402484490326064409e803700420d74076803d05b6014c13984b309ee014411a833303e100f601e8005006e0084033819304da08d42f480ad00a21c9201ec005006e008403383c7032213fc09f813d0326016c15d8072806f00dc0c8819301a6012425c84490d9e019415a80b9007a03dc6b7809b0546016a032c6cf01a6044c01c84f3046900de0328191027a064c0698049089227b4029803701fe01a201bc113007200dc11a8d51045d01ce13b8213045d019e24b83ec80a3064c0c8813d01da03f41ae813f0092019c028805302de13aa033c1a3089208d409b84f709fe0cdc02d80d5036d01960c8813f0326014411a84ff00b6035427b813d0092112421283351486068c0328391066901460c8813f0326053401c805b09f201442128101066a03641c8819107a6068c024844900cb0e4c0db4051807228fc1df40498a8602fc0e0402f800a0994063835d004211a447b802f033e106c22f84bb08f60ac41c1812f0b82022c24082370c0a332454984af04e60192017c8f714a2001413280c5018e2da4010851111e50086673808100ce00640178021020201cc18b818d00a2229c02482e50886132c110893c80930204039802f000a02cc5ee8049084a11842298277018a29441eb4081804200bc68c80a5089e0692039c10103260c5403380050e6901a60b7828680cf0c5c21284b311ee01240028d0117ba019a024c31704563402010c0490456040421284d10a8e0f7c26d86c7000a008439a4067870208e41978c80804301240808317031a014403381e917ba23dc01083eb02ad008622f838309020c4c010404f8e6a0f7a024c101062e064a017c005092e00142128463005a34640808461034a0c5472084d1005e340201dc1df10f100ae02780c0804f2e5c0bd8bb28037102420782928013125c003c3db07ca006c003802b004e1a7420d806307be03e4212841b1ab60ee44df874300120b1413c85c0804f0f6c013402b8036106c24d802b000a21e4003869d07be043c21286cf012a364c0bc8b828057122c00d40078036122c1ed800505061a740158227044209e40c4800507b6006c20d887909360f7c0e58465039e10945158333057a001a015c3db000a21e4107869d1621006e002887911420a0c1d9400f89460954007400784d2070a002c01b000e12ac002845f0dca0f6c20d844b093a01f434c80ce805306ac479401b800a0e940844007800e1a6c0148005000e006c3fa83e5125a2f74141809f065e32f46318205161d00a600288f68037001447b801b0056001400383a507ca0a0c04f88ed065e008411c8c810dca31041888029010a1bec64582eb083e1a440ee81c7020206f4057401b800e0f94002801b005e0eec2f081e1065e0804207809f06c100ae22f80050dca012400d800707ca))) (q (ReplayFast.packedGroup 6 0x2443c83030a321b6c0908111003a003c00c87b30f621eb440287c9108a0e3c2e28013068e1ab4008801b11e5006600283731202006400e800f0db6002c00488790242044428c830311da07f417c831d0522080c4f987c50f92066c3a385c50e0a184439f4011800a0dcc480800b001221e4181838d11da1ebc3d887e50f9221d4459801113710076002800b001221e4181890105c623b200cc0050016002443c81210db60dcc181890111da04441718005001e002443c81210db614641b98303120200641c787c50f921eb43f8874703fa0be411885c50e0a0a44190861111d1006600b800f001221e436d851906e60c0c1c6831d068e0d2c0fe88b30f5e1ecc3d687e5100a1dc442285c50e0a004435688f3089611e400c801b8c62124c46082d5118d006600289010c22048428c86db0462002c476843d00321f5c42086bb094207b200cc04b004a05fa007c009001d004e2958d0e8023024c1be81c48013006c22f88d1000a006c1c680090e261cd40dd8477005223da004c017000a0e3400d80fb00b2002c481801111ee004c0044011800a006c008834d08be240400588ed09c20c4c372801f117627cc3e680c704ca00642c48a910039007e481801b003e04d4464401f800a005c1c6801b01f6002c00480330d1600444768901053e07bc01a88f311660ec411d81d701b9006e1c6807680230e3402c888c801f008401388790a46003c45982e90992004411b86e50033001413280c719910046002836b054202741d1803105d2127c0a38265018e00ac0b0400f804e240c002800b11da240431d8879060634b42538093105a22ea005c02f0032003c008800b065e083c47b80a310f1002e002802f0032003c0088901001621e422f80a3046e1b9447b801b0472048c644400b800a0564017800f033e004401e8017005e003c47b800b03fe09340e5400b800a00bc11c800b060624041278c110452320200cc017000a002c1c682db009d0046002800b071a0b6c00780110e6a0892008c00f11e6004400c88790016007c253807e803f0014005838d03be020c4464019800a0b6c480882b08a604e413280c707c6061c1a08054801f002c1c688a104a2002c125800e8023002c00c88f711420e340ec827b002221e200cc02f00320014063826511ee23cc45d83270472321474f806103fe2f740d48038803300bc1c481c9006e001400b88f704720b0c479832700160e3400c819f05b61a2c1778117016a077c00f887908421564151806a806f005c002800b071a0b6c1ef888d094e1cd2017c017091d003e0ec88788017002c00788da802b0014127820f04aa3082007c005002e000c16d890110f2005473188a107be003c13e82ad01d222ca00ac017002a008e24c8902802b23dc0018879002a23cc011888d08fa029c06f805d1165005600280171202000c43c88f70a3211641278015111a15b418088c904de0fa40174015802e00144808459049e029c16a88b30d522322005c8db0006234443c82fd002a0ac423d84bb0706039402b8903111a00dc47b82370016154c0a9851900462f1415980db11e61ab42624037802a12ec481847b033e000c43c88d105fa014c01f804111e5005600b800310f2234417e8015001e014c19a88f30082240c1068042801f0014001887900a6083c480824f0812240c02088f3017600dc0078a6302890106002800310f2083c480824f0d6215943c480cb111a18e405388b2807f005c00282a7028a003a01ec1450176003a00ac237002900763f5801c803f0c9c00f4037800a050a011c35b01c5001e2128e7a800b005c1418007000a21e446d834307c201fa00bc023002e106c021803f0046005c28c802308fa00fc01e80370082112400b841b061a09dc13281ad184a053c0bb8b0a8083008c13b80c6807f112447b403d8046112420d8313002900de1418022803b065c2b58423003a138c3dd4023883611240118037076621e201bc41b1141009e03f887880271124386819f027220ac72b80370026364410a4015802a005c08f88f6802b000c0a886e5002a005c1ca8026807303bc08a8205020500de22482410e1a04e403e8d3105e6395c009868b062e035c4b3876a803b108c2394017800621e200ac0391756001c00b83e3002a2eec00e81231745007601c8bab002e0f8c00e8ab706462ed200ec01504562eea00acbb500722eac00b83e302d20c7c1578b9b17462adc26980150809005e00e8ab7176a005c5dd86ff044e2e6200ec06302b6005c5dd80391756018c01b8235176a053437c8bc0802f00e45d58007002e2adc01c8bab000e125c5da817910f2000c01c8bab081a2e6c00e8407174601145da8007043608a4111806d17222e645c68751019a17446ac8259169607da01cc479029500de55b803d156e0f8c2008039176a2e6c5e1803f048210940ad8179006e2c844768439177e01bc3a887fd02aa08445e0403f896600e45e18607176a1be46d08bc0806f00c40a58ab7006e00f61578bb4806f27ac1f18039176a2f0c37c8bc1006e21e41c286ff08ae02ac6e28b991a82022415b8449066a13d404d4037806e2ed201cc40717761bcc5da403782f22ada017c2391901008603a8878802f104c24b40038006005c01082370dca23dc0028901045601f400d402184ee001422f80c7018a000c00b88f7000a) (q (ReplayFast.packedGroup 4 0x2446486b30e3a216c3f48003111a0ad404989b88007000400384091206002446486b3001623b4001887901c210dc2174009800a240400080070812240c00588ed020e0d5c4464007802e00040118005001623b44808637000e23cc35880c310b61fa400082a901260ad413e80bc800f005c25b400191b60014000800910f20e34003888d009a01ea003c00900750006468800910f2004447b8013002a003c2518001000e03cc03f4007800a2404127820f04aa006465f4001871a004447b8015001e0004164800900362614138838b033a0db4251870d0482002c00385b90d7a075c25680170ab205d421581990a0a00346a7401b83aa228200cc00500162404127820f005a095465b40078946261400b8271033a0db43868241001605d40438e008003005c00288b31202002c1b9800910f20c0c43a87cb1076077c1c6801111ee003c25180150e1a090400982c9111a06744c28559063602dc33e860f000218a4003865480030dbc20884930002306c4fb85b5041234b2007c0150e26003a00ac373003a240a007c00f11e5004e002800b11da240431b800f071a004447b82c9001221e418180130636006447981df0946223400a80f300e90066002800b11da240431b89028027001400588ed120218dc007863112063464479401186e6) (ReplayFast.packedGroup 0 0x5001623b400080070812240c2b489010c6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22876 : (runProg 6 (evenMask 217) (s22876,get4 s22876 0) p22876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u39 := (R (R (R (R (R Z4882 u8 8) u63 63) u72 72) u103 103) u127 127)
  have good : Claims4 f s22876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z934 u81 81),Z6392,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1845,(R Z7616 u108 108),Z1845,Z1845⟩,(R u113 Z2612 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4758 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1242 88),Z6674,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u39 Z2035 39),(R Z7776 u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2871⟩,⟨⟨Z501,(R (R (R (R Z4900 u8 8) u63 63) u72 72) u127 127),Z501,Z501⟩,⟨(R u60 Z1429 60),Z6860,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R Z2236 u108 108),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z593,(R (R Z5782 u63 63) u127 127),Z593,Z593⟩,⟨(R u93 Z1581 93),(R Z7273 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u109 Z2365 109),Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z6512,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1871,(R Z7712 u108 108),Z1871,Z1871⟩,(R Z2675 u124 124)⟩,⟨⟨Z283,(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127),Z283,Z283⟩,⟨Z1309,Z6743,Z1309,Z1309⟩,⟨(R u45 Z2095 45),(R Z7799 u108 108),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z522,(R (R Z5189 u63 63) u127 127),Z522,Z522⟩,⟨(R u29 Z1473 29),(R Z6931 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u60 Z2256 60),Z3197⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5988,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1729,Z7364,Z1729,Z1729⟩,(R (R Z2483 u80 80) u108 108),Z3536⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3847,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1101,Z6560,Z1101,Z1101⟩,⟨Z1950,(R Z7734 u108 108),Z1950,Z1950⟩,Z2763⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4831 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1356,Z6808,Z1356,Z1356⟩,⟨Z2157,(R Z7823 u108 108),Z2157,Z2157⟩,Z2982⟩,⟨⟨Z550,Z5501,Z550,Z550⟩,⟨(R u93 Z1497 93),Z7060,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2315 109),Z3319⟩,⟨⟨(R u16 Z733 16),(R Z6076 u108 108),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1765,(R Z7396 u64 64),Z1765,Z1765⟩,(R u49 Z2524 49),Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1172 u24 24),(R Z6629 u108 108),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1974,(R Z7751 u108 108),Z1974,Z1974⟩,(R u39 Z2797 39)⟩,⟨⟨Z471,(R (R Z4864 u8 8) u72 72),Z471,Z471⟩,⟨Z1404,Z6843,Z1404,Z1404⟩,⟨Z2189,(R Z7847 u64 64),Z2189,Z2189⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u16 Z570 16),(R (R Z5637 u63 63) u127 127),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1529 93),Z7148,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u45 Z2333 45),Z3382⟩,⟨⟨(R u16 Z790 16),(R Z6268 u108 108),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1823,Z7544,Z1823,Z1823⟩,(R u113 Z2556 113),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z6412,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1851,Z7689,Z1851,Z1851⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4764 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),Z6682,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,(R Z7780 u108 108),Z2042,Z2042⟩,(R u88 Z2875 88)⟩,⟨⟨Z505,Z4979,Z505,Z505⟩,⟨(R u84 Z1441 84),(R Z6864 u108 108),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R Z2240 u108 108),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z612 u80 80),Z5809,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),Z7285,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z6524,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u109 Z1906 109),(R Z7716 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z294 u72 72),(R (R Z4804 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1328,(R Z6757 u108 108),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z7803,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z534,Z5253,Z534,Z534⟩,⟨(R u93 Z1484 93),(R Z6994 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u60 Z2262 60),Z3209⟩,⟨⟨(R u16 Z685 16),Z5998,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1737 u33 33),Z7375,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R (R Z2487 u80 80) u108 108),Z3566⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),Z6580,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1956,Z7738,Z1956,Z1956⟩,Z2774⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z4837 u8 8) u63 63) u72 72) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1360,Z6813,Z1360,Z1360⟩,⟨Z2162,(R Z7828 u108 108),Z2162,Z2162⟩,Z2992⟩,⟨⟨Z557,Z5567,Z557,Z557⟩,⟨(R u29 Z1501 29),Z7122,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2319 109),Z3335⟩,⟨⟨(R Z771 u80 80),Z6132,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1800,(R Z7515 u108 108),Z1800,Z1800⟩,(R u49 Z2528 49),Z3616⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4738 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u88 Z1183 88),(R Z6634 u108 108),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u39 Z1984 39),Z7756,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2835 u127 127)⟩,⟨⟨Z483,(R (R Z4872 u8 8) u72 72),Z483,Z483⟩,⟨Z1409,(R Z6847 u64 64),Z1409,Z1409⟩,Z2199,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z574,(R (R Z5662 u63 63) u127 127),Z574,Z574⟩,⟨(R u93 Z1533 93),(R Z7154 u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u45 Z2337 45),Z3410⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6288,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1827,Z7557,Z1827,Z1827⟩,(R u49 Z2576 49),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z6430,Z979,Z979⟩,⟨Z1860,(R Z7698 u108 108),Z1860,Z1860⟩,(R u60 Z2639 60)⟩,⟨⟨Z244,(R (R Z4771 u8 8) u72 72),Z244,Z244⟩,⟨(R u29 Z1267 29),Z6695,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2070,Z7785,Z2070,Z2070⟩,Z2880⟩,⟨⟨Z509,(R (R Z5041 u63 63) u127 127),Z509,Z509⟩,⟨(R u84 Z1447 84),(R (R Z6868 u64 64) u108 108),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u60 Z2245 60),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5846 u63 63) u127 127),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u88 Z1641 88),(R Z7331 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u109 Z2412 109),Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z6540,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1931,(R Z7722 u64 64),Z1931,Z1931⟩,Z2734⟩,⟨⟨Z298,(R (R Z4811 u8 8) u72 72),Z298,Z298⟩,⟨Z1343,(R Z6772 u108 108),Z1343,Z1343⟩,⟨Z2136,Z7810,Z2136,Z2136⟩,(R u60 Z2958 60)⟩,⟨⟨Z541,(R (R Z5297 u63 63) u127 127),Z541,Z541⟩,⟨(R u93 Z1488 93),Z7010,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2301 45),Z3310⟩,⟨⟨Z715,Z6008,Z715,Z715⟩,⟨Z1753,(R Z7379 u108 108),Z1753,Z1753⟩,(R u113 Z2507 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1134 88),Z6592,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1963,Z7742,Z1963,Z1963⟩,Z2781⟩,⟨⟨Z429,(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127),Z429,Z429⟩,⟨Z1380,Z6831,Z1380,Z1380⟩,⟨Z2180,Z7834,Z2180,Z2180⟩,(R Z2996 u124 124)⟩,⟨⟨Z561,Z5593,Z561,Z561⟩,⟨(R u29 Z1505 29),(R Z7130 u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2323 109),Z3352⟩,⟨⟨Z776,Z6155,Z776,Z776⟩,⟨(R (R Z1814 u97 97) u103 103),Z7531,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2532 49),Z3620⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4744 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z6648 u108 108),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u39 Z1996 39),Z7761,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z491,(R (R Z4887 u8 8) u72 72),Z491,Z491⟩,⟨Z1413,Z6851,Z1413,Z1413⟩,Z2213,(R u60 Z3056 60)⟩,⟨⟨(R u16 Z578 16),(R (R Z5704 u63 63) u127 127),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1553,(R Z7181 u108 108),Z1553,Z1553⟩,(R u109 Z2357 109),Z3437⟩,⟨⟨Z900,Z6364,Z900,Z900⟩,⟨Z1831,Z7589,Z1831,Z1831⟩,(R u49 Z2588 49),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z6496,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1867,Z7706,Z1867,Z1867⟩,(R u84 Z2664 84)⟩,⟨⟨(R Z269 u8 8),(R (R Z4777 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1292 93),(R Z6708 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7790 u64 64),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u88 Z2884 88)⟩,⟨⟨Z513,Z5089,Z513,Z513⟩,⟨(R u84 Z1456 84),Z6874,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u60 Z2252 60),(R Z3181 u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5868 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,(R Z7352 u64 64),Z1712,Z1712⟩,(R Z2456 u64 64),Z3530⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z6548,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z7730,Z1943,Z1943⟩,Z2749⟩,⟨⟨(R Z321 u8 8),(R (R Z4824 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1352,Z6797,Z1352,Z1352⟩,⟨Z2150,(R Z7819 u108 108),Z2150,Z2150⟩,Z2965⟩,⟨⟨Z545,(R (R Z5453 u63 63) u127 127),Z545,Z545⟩,⟨(R u93 Z1493 93),Z7029,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2307 45),(R Z3314 u127 127)⟩,⟨⟨(R Z721 u80 80),Z6024,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1760 u97 97),Z7386,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2515 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z6604 u108 108),Z1148,Z1148⟩,⟨Z1969,(R Z7747 u64 64),Z1969,Z1969⟩,Z2785⟩,⟨⟨(R u65 Z446 65),(R (R Z4857 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z6839,Z1395,Z1395⟩,⟨(R Z2185 u108 108),(R Z7842 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u60 Z3003 60)⟩,⟨⟨Z565,Z5610,Z565,Z565⟩,⟨(R u29 Z1509 29),(R Z7138 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2328 109),Z3359⟩,⟨⟨(R u16 Z783 16),Z6212,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1819,Z7540,Z1819,Z1819⟩,(R u113 Z2552 113),Z3639⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z4750 u8 8) u63 63) u72 72) u127 127),Z182,Z182⟩,⟨(R u88 (R u84 Z1234 84) 88),Z6660,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2030,Z7770,Z2030,Z2030⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z497,(R (R Z4894 u8 8) u72 72),Z497,Z497⟩,⟨Z1419,(R Z6856 u108 108),Z1419,Z1419⟩,Z2231,(R u60 Z3066 60)⟩,⟨⟨(R u16 Z583 16),(R (R Z5737 u63 63) u127 127),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1564 29),Z7245,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2361 109),Z3460⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6372,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1835,Z7603,Z1835,Z1835⟩,(R u113 Z2602 113),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,Z6396,Z954,Z954⟩,⟨Z1847,Z7618,Z1847,Z1847⟩,(R u113 Z2613 113)⟩,⟨⟨Z218,(R (R Z4759 u8 8) u72 72),Z218,Z218⟩,⟨(R u88 (R u84 Z1245 84) 88),Z6676,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u39 Z2036 39),(R Z7777 u108 108),(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2872⟩,⟨⟨Z502,(R (R (R (R Z4903 u8 8) u63 63) u72 72) u127 127),Z502,Z502⟩,⟨(R u60 Z1432 60),Z6861,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R Z2237 u108 108),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z594,(R (R Z5785 u63 63) u127 127),Z594,Z594⟩,⟨(R u93 Z1582 93),(R Z7275 u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u45 Z2383 45),Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z6514,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7713 u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2682 49)⟩,⟨⟨Z290,(R (R Z4800 u8 8) u72 72),Z290,Z290⟩,⟨Z1315,Z6744,Z1315,Z1315⟩,⟨(R u109 Z2110 109),(R Z7800 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z524,(R (R Z5192 u63 63) u127 127),Z524,Z524⟩,⟨(R u29 Z1474 29),Z6951,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u60 Z2258 60),Z3202⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5990,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1734 u33 33),(R Z7369 u64 64),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R (R Z2484 u80 80) u108 108),Z3538⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1112,Z6564,Z1112,Z1112⟩,⟨Z1951,Z7735,Z1951,Z1951⟩,Z2768⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4833 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,Z6809,Z1357,Z1357⟩,⟨Z2158,(R Z7824 u108 108),Z2158,Z2158⟩,Z2989⟩,⟨⟨Z551,Z5537,Z551,Z551⟩,⟨(R u93 Z1498 93),Z7087,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2316 109),Z3320⟩,⟨⟨Z741,Z6080,Z741,Z741⟩,⟨(R u39 Z1770 39),(R Z7397 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2525 49),Z3613⟩⟩,⟨⟨⟨Z141,(R (R Z4733 u8 8) u72 72),Z141,Z141⟩,⟨(R u88 Z1177 88),(R Z6630 u108 108),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1975,(R Z7752 u108 108),Z1975,Z1975⟩,(R u39 Z2803 39)⟩,⟨⟨Z472,(R (R (R (R Z4867 u8 8) u63 63) u72 72) u127 127),Z472,Z472⟩,⟨Z1406,Z6844,Z1406,Z1406⟩,⟨Z2191,(R Z7848 u64 64),Z2191,Z2191⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u16 Z571 16),Z5645,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1530 93),Z7149,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u45 Z2334 45),Z3384⟩,⟨⟨(R u16 Z793 16),Z6272,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1824,(R Z7545 u64 64),Z1824,Z1824⟩,(R u113 Z2557 113),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z962 u17 17),Z6416,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1854,(R Z7690 u108 108),Z1854,Z1854⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4766 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1260 29),Z6683,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2044,(R (R Z7781 u64 64) u108 108),Z2044,Z2044⟩,(R u88 Z2876 88)⟩,⟨⟨Z506,Z4981,Z506,Z506⟩,⟨Z1442,(R Z6865 u108 108),Z1442,Z1442⟩,Z2241,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5816 u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1604 u127 127),Z7312,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u45 Z2395 45),Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z6528,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7718,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z295 u72 72),(R (R Z4806 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1329,Z6759,Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z7805,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z536,Z5254,Z536,Z536⟩,⟨(R u93 Z1485 93),(R Z7002 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2297 45),Z3304⟩,⟨⟨(R u16 Z686 16),(R Z6002 u108 108),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1749,(R Z7376 u64 64),Z1749,Z1749⟩,(R u49 Z2490 49),Z3570⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3863,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1120,Z6582,Z1120,Z1120⟩,⟨Z1957,Z7739,Z1957,Z1957⟩,Z2775⟩,⟨⟨Z406,(R (R Z4840 u8 8) u72 72),Z406,Z406⟩,⟨Z1365,Z6816,Z1365,Z1365⟩,⟨Z2170,(R Z7830 u108 108),Z2170,Z2170⟩,(R Z2993 u124 124)⟩,⟨⟨Z558,(R (R Z5576 u63 63) u127 127),Z558,Z558⟩,⟨(R u29 Z1502 29),Z7126,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2320 109),Z3337⟩,⟨⟨(R Z772 u80 80),(R Z6144 u108 108),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1811,Z7522,Z1811,Z1811⟩,(R u49 Z2529 49),Z3617⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4739 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u88 Z1184 88),(R Z6636 u108 108),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z1987 39),Z7757,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2836 u103 103)⟩,⟨⟨Z486,(R (R Z4874 u8 8) u72 72),Z486,Z486⟩,⟨Z1410,Z6848,Z1410,Z1410⟩,Z2209,(R Z3051 u127 127)⟩,⟨⟨Z575,Z5666,Z575,Z575⟩,⟨(R u93 Z1534 93),(R Z7156 u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2338 45),Z3413⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z6292 u64 64),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1828,Z7559,Z1828,Z1828⟩,(R u49 Z2578 49),Z3677⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3741,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z988 u81 81),Z6440,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1863,Z7699,Z1863,Z1863⟩,(R u60 Z2645 60)⟩,⟨⟨Z247,(R (R Z4772 u8 8) u72 72),Z247,Z247⟩,⟨(R u93 Z1281 93),Z6696,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,(R Z7786 u64 64),Z2073,Z2073⟩,(R u88 Z2881 88)⟩,⟨⟨Z510,(R (R Z5046 u63 63) u127 127),Z510,Z510⟩,⟨(R u84 Z1450 84),Z6869,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u60 Z2248 60),Z3158⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5852 u63 63) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u88 Z1647 88),(R Z7346 u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u109 Z2421 109),Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),(R Z6542 u108 108),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,Z7723,Z1936,Z1936⟩,Z2737⟩,⟨⟨(R Z299 u72 72),(R (R (R (R Z4812 u8 8) u63 63) u72 72) u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1345,Z6774,Z1345,Z1345⟩,⟨Z2138,(R Z7811 u64 64),Z2138,Z2138⟩,(R u60 Z2959 60)⟩,⟨⟨Z542,(R (R Z5306 u63 63) u127 127),Z542,Z542⟩,⟨(R u93 Z1489 93),(R Z7015 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2302 45),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z718 u80 80),Z6010,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1755,(R Z7381 u108 108),Z1755,Z1755⟩,(R u113 Z2508 113),Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1135 88),Z6596,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1966,Z7743,Z1966,Z1966⟩,Z2782⟩,⟨⟨(R u65 Z434 65),(R (R Z4852 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R Z6832 u108 108),Z1383,Z1383⟩,⟨Z2182,Z7835,Z2182,Z2182⟩,(R Z2998 u124 124)⟩,⟨⟨Z562,Z5601,Z562,Z562⟩,⟨(R u29 Z1506 29),Z7131,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2324 109),Z3353⟩,⟨⟨(R u16 Z778 16),(R Z6167 u64 64),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1815 u97 97),(R Z7532 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2549 113),Z3632⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4745 u8 8) u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 Z1229 88),(R (R Z6652 u64 64) u108 108),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z1998 39),(R Z7762 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2840⟩,⟨⟨Z492,(R (R (R (R Z4888 u8 8) u63 63) u72 72) u127 127),Z492,Z492⟩,⟨Z1414,Z6853,Z1414,Z1414⟩,Z2214,(R u60 Z3060 60)⟩,⟨⟨Z579,(R (R Z5707 u63 63) u127 127),Z579,Z579⟩,⟨(R u29 Z1554 29),Z7207,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2358 109),Z3439⟩,⟨⟨Z901,Z6366,Z901,Z901⟩,⟨Z1832,(R Z7590 u108 108),Z1832,Z1832⟩,(R u49 Z2589 49),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z6500,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1868 u108 108),Z7707,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u84 Z2667 84)⟩,⟨⟨(R Z270 u8 8),(R (R Z4779 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),(R Z6712 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7796 u64 64),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u88 Z2885 88)⟩,⟨⟨Z515,(R (R Z5137 u63 63) u127 127),Z515,Z515⟩,⟨(R Z1462 u124 124),Z6875,(R Z1462 u124 124),(R Z1462 u124 124)⟩,Z2253,(R Z3182 u64 64)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5871 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1723,(R Z7361 u64 64),Z1723,Z1723⟩,Z2469,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),Z6550,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,(R Z7731 u64 64),Z1946,Z1946⟩,Z2750⟩,⟨⟨Z340,(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127),Z340,Z340⟩,⟨Z1353,Z6798,Z1353,Z1353⟩,⟨Z2151,(R Z7820 u108 108),Z2151,Z2151⟩,Z2971⟩,⟨⟨Z546,(R (R Z5463 u63 63) u127 127),Z546,Z546⟩,⟨(R u93 Z1494 93),Z7032,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2312 45),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z722,(R Z6028 u64 64),Z722,Z722⟩,⟨(R Z1761 u97 97),(R Z7387 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,Z6606,Z1160,Z1160⟩,⟨Z1971,(R Z7748 u108 108),Z1971,Z1971⟩,Z2786⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z6840,Z1396,Z1396⟩,⟨(R Z2186 u108 108),Z7843,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u16 Z566 16),Z5612,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1510 29),Z7139,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2330 45),Z3363⟩,⟨⟨(R u16 Z784 16),Z6214,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1820,Z7541,Z1820,Z1820⟩,(R u113 Z2553 113),Z3641⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4751 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1236 88),Z6664,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u39 Z2031 39),Z7771,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z498,(R (R Z4896 u8 8) u72 72),Z498,Z498⟩,⟨(R u60 Z1420 60),Z6857,(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2232,(R u60 Z3067 60)⟩,⟨⟨(R u16 Z584 16),(R (R Z5746 u63 63) u127 127),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1565 29),(R Z7258 u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2362 109),Z3462⟩,⟨⟨(R u84 Z920 84),(R Z6376 u108 108),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1836,(R Z7605 u108 108),Z1836,Z1836⟩,(R u113 Z2603 113),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3722,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z957 u17 17) u20 20),(R Z6400 u64 64),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1848,Z7625,Z1848,Z1848⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4761 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z6678,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u39 Z2038 39),(R Z7778 u108 108),(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R u88 Z2873 88)⟩,⟨⟨Z503,(R (R Z4920 u63 63) u127 127),Z503,Z503⟩,⟨(R Z1434 u20 20),(R Z6862 u64 64),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R Z2238 u108 108),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z599,Z5800,Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z7276 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),Z6516,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u45 Z1879 45),(R Z7714 u108 108),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2705⟩,⟨⟨Z291,(R (R Z4802 u8 8) u72 72),Z291,Z291⟩,⟨Z1321,Z6748,Z1321,Z1321⟩,⟨(R u109 Z2115 109),(R Z7801 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z530,Z5230,Z530,Z530⟩,⟨(R u29 Z1477 29),(R Z6985 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u60 Z2259 60),Z3207⟩,⟨⟨Z671,Z5992,Z671,Z671⟩,⟨(R Z1735 u33 33),(R Z7370 u108 108),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R Z2485 u80 80),Z3542⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R Z6568 u64 64),Z1114,Z1114⟩,⟨Z1953,Z7736,Z1953,Z1953⟩,Z2769⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4834 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1358,Z6810,Z1358,Z1358⟩,⟨Z2159,(R Z7825 u108 108),Z2159,Z2159⟩,Z2990⟩,⟨⟨Z555,(R (R Z5550 u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1499 93),Z7120,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2317 109),Z3325⟩,⟨⟨Z742,Z6082,Z742,Z742⟩,⟨(R Z1789 u33 33),Z7493,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2526 49),Z3614⟩⟩,⟨⟨⟨Z150,(R (R Z4734 u8 8) u72 72),Z150,Z150⟩,⟨(R u88 Z1180 88),(R Z6631 u108 108),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1976,(R (R Z7753 u64 64) u108 108),Z1976,Z1976⟩,(R u39 Z2806 39)⟩,⟨⟨Z475,(R (R Z4869 u8 8) u72 72),Z475,Z475⟩,⟨Z1407,Z6845,Z1407,Z1407⟩,⟨Z2197,(R Z7852 u64 64),Z2197,Z2197⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u16 Z572 16),(R (R Z5652 u63 63) u127 127),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1531 93),(R Z7152 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2335 45),Z3385⟩,⟨⟨(R u16 Z796 16),Z6274,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1825,(R Z7546 u108 108),Z1825,Z1825⟩,(R u113 Z2558 113),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z967 84),(R Z6424 u108 108),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1856,Z7691,Z1856,Z1856⟩,Z2626⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4767 u8 8) u63 63) u72 72) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1261 29),Z6684,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2067,Z7782,Z2067,Z2067⟩,Z2877⟩,⟨⟨Z507,Z5017,Z507,Z507⟩,⟨(R u84 Z1444 84),(R Z6866 u108 108),(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2243,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5842 u63 63) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1606,(R Z7319 u64 64),Z1606,Z1606⟩,(R u45 (R u39 Z2397 39) 45),Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1035 84),(R Z6532 u64 64),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1924,Z7720,Z1924,Z1924⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z296 u72 72),(R (R Z4808 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1330,Z6766,Z1330,Z1330⟩,⟨(R u109 Z2128 109),Z7806,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2946⟩,⟨⟨Z537,Z5256,Z537,Z537⟩,⟨(R u93 Z1486 93),Z7007,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2298 45),Z3305⟩,⟨⟨Z696,(R Z6004 u108 108),Z696,Z696⟩,⟨Z1751,(R Z7377 u108 108),Z1751,Z1751⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1127,Z6584,Z1127,Z1127⟩,⟨Z1960,(R Z7740 u64 64),Z1960,Z1960⟩,Z2777⟩,⟨⟨(R u1 Z408 1),(R (R Z4842 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z6829,Z1368,Z1368⟩,⟨Z2171,(R (R Z7831 u64 64) u108 108),Z2171,Z2171⟩,(R Z2994 u124 124)⟩,⟨⟨Z559,(R (R Z5586 u63 63) u127 127),Z559,Z559⟩,⟨(R u29 Z1503 29),Z7128,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2321 109),Z3339⟩,⟨⟨(R Z773 u80 80),Z6148,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7523,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2530 49),Z3618⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4740 u8 8) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1193,(R Z6640 u108 108),Z1193,Z1193⟩,⟨(R u39 Z1990 39),(R Z7758 u64 64),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z488,(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127),Z488,Z488⟩,⟨Z1411,(R Z6849 u108 108),Z1411,Z1411⟩,Z2211,(R u60 Z3054 60)⟩,⟨⟨(R u16 Z576 16),(R (R Z5692 u63 63) u127 127),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1535 93),Z7161,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u45 Z2339 45),Z3422⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6352,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1829,(R Z7581 u108 108),Z1829,Z1829⟩,(R u49 Z2579 49),Z3679⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u88 (R u84 Z1016 84) 88),Z6444,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R Z1865 u108 108),(R Z7704 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2651 u20 20)⟩,⟨⟨Z257,(R (R Z4773 u8 8) u72 72),Z257,Z257⟩,⟨(R u93 Z1286 93),(R Z6700 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z7787,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u88 Z2882 88)⟩,⟨⟨Z511,(R (R Z5053 u63 63) u127 127),Z511,Z511⟩,⟨Z1451,Z6872,Z1451,Z1451⟩,Z2249,(R Z3179 u64 64)⟩,⟨⟨Z618,(R (R Z5859 u63 63) u127 127),Z618,Z618⟩,⟨(R u88 Z1650 88),Z7349,(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2435,Z3527⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R Z6544 u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z7724,Z1937,Z1937⟩,Z2743⟩,⟨⟨Z300,(R (R Z4813 u8 8) u72 72),Z300,Z300⟩,⟨Z1347,Z6775,Z1347,Z1347⟩,⟨Z2145,Z7815,Z2145,Z2145⟩,(R u60 Z2961 60)⟩,⟨⟨Z543,(R (R Z5312 u63 63) u127 127),Z543,Z543⟩,⟨(R u93 Z1490 93),(R Z7017 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2303 45),(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R Z719 u80 80),Z6012,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1756,(R (R Z7382 u64 64) u108 108),Z1756,Z1756⟩,(R u113 Z2511 113),Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1137 88),(R Z6600 u64 64),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1967,Z7744,Z1967,Z1967⟩,Z2783⟩,⟨⟨(R u65 Z440 65),(R (R Z4854 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z6834,Z1384,Z1384⟩,⟨(R Z2183 u108 108),Z7840,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2999⟩,⟨⟨Z563,Z5603,Z563,Z563⟩,⟨(R u29 Z1507 29),Z7133,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2325 109),Z3355⟩,⟨⟨(R u16 Z780 16),Z6192,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7537,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2550 113),Z3633⟩⟩,⟨⟨⟨Z176,(R (R Z4747 u8 8) u72 72),Z176,Z176⟩,⟨(R u88 Z1231 88),Z6654,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u39 Z1999 39),(R Z7768 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2841⟩,⟨⟨Z495,(R (R Z4889 u8 8) u72 72),Z495,Z495⟩,⟨Z1416,Z6854,Z1416,Z1416⟩,Z2229,(R u60 Z3061 60)⟩,⟨⟨Z580,(R (R Z5724 u63 63) u127 127),Z580,Z580⟩,⟨(R u29 Z1555 29),(R Z7241 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2359 109),Z3456⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6368,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1833,(R Z7598 u108 108),Z1833,Z1833⟩,(R u49 Z2590 49),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),Z6504,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1869 u108 108),Z7709,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u84 Z2670 84)⟩,⟨⟨Z281,(R (R Z4780 u8 8) u72 72),Z281,Z281⟩,⟨(R Z1304 u81 81),Z6729,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2084 45),(R Z7797 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u88 Z2886 88)⟩,⟨⟨Z518,Z5158,Z518,Z518⟩,⟨(R u29 Z1469 29),Z6876,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u60 Z2254 60),Z3183⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5935,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1726,Z7362,Z1726,Z1726⟩,Z2475,Z3533⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R Z1091 u81 81),Z6552,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1947,(R Z7732 u64 64),Z1947,Z1947⟩,Z2754⟩,⟨⟨Z343,(R (R Z4826 u8 8) u72 72),Z343,Z343⟩,⟨Z1354,(R Z6799 u108 108),Z1354,Z1354⟩,⟨Z2154,(R Z7821 u108 108),Z2154,Z2154⟩,Z2978⟩,⟨⟨Z547,Z5476,Z547,Z547⟩,⟨(R u93 Z1495 93),Z7034,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2313 109),Z3317⟩,⟨⟨Z724,Z6060,Z724,Z724⟩,⟨(R Z1762 u97 97),Z7390,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2522,Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1165,Z6608,Z1165,Z1165⟩,⟨Z1972,(R Z7749 u108 108),Z1972,Z1972⟩,Z2787⟩,⟨⟨Z455,(R (R Z4859 u8 8) u72 72),Z455,Z455⟩,⟨Z1401,(R Z6841 u108 108),Z1401,Z1401⟩,⟨Z2187,Z7844,Z2187,Z2187⟩,Z3041⟩,⟨⟨Z567,(R (R Z5624 u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1527 93),(R Z7145 u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u45 Z2331 45),Z3373⟩,⟨⟨(R u16 Z787 16),Z6244,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1821,Z7542,Z1821,Z1821⟩,(R u113 Z2554 113),Z3642⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4755 u8 8) u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z6668,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u39 Z2032 39),Z7773,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z499,(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127),Z499,Z499⟩,⟨(R u60 Z1423 60),Z6858,(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2233,(R u60 Z3068 60)⟩,⟨⟨Z585,(R (R Z5749 u63 63) u127 127),Z585,Z585⟩,⟨(R u29 Z1567 29),(R Z7265 u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 Z2363 109),Z3465⟩,⟨⟨(R u84 Z923 84),Z6380,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1837,(R Z7612 u108 108),Z1837,Z1837⟩,(R u113 Z2604 113),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z959 u17 17) u20 20),Z6408,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1850,Z7688,Z1850,Z1850⟩,(R u113 Z2615 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4763 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z6681,Z1254,Z1254⟩,⟨Z2041,(R Z7779 u108 108),Z2041,Z2041⟩,Z2874⟩,⟨⟨Z504,Z4925,Z504,Z504⟩,⟨Z1440,(R Z6863 u108 108),Z1440,Z1440⟩,(R Z2239 u108 108),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z605,Z5807,Z605,Z605⟩,⟨(R u93 Z1591 93),Z7278,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u45 Z2386 45),Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z6520,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u109 Z1905 109),(R Z7715 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z293,(R (R Z4803 u8 8) u72 72),Z293,Z293⟩,⟨Z1322,Z6753,Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R (R Z7802 u64 64) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z531,(R (R Z5234 u63 63) u127 127),Z531,Z531⟩,⟨(R u29 Z1483 29),Z6993,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u60 Z2261 60),Z3208⟩,⟨⟨(R u16 Z682 16),Z5996,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1736 u33 33),Z7371,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R (R Z2486 u80 80) u108 108),Z3564⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),(R Z6576 u108 108),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1954,Z7737,Z1954,Z1954⟩,Z2772⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4836 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1359,(R Z6811 u108 108),Z1359,Z1359⟩,⟨Z2160,(R (R Z7826 u64 64) u108 108),Z2160,Z2160⟩,Z2991⟩,⟨⟨Z556,Z5554,Z556,Z556⟩,⟨Z1500,(R Z7121 u108 108),Z1500,Z1500⟩,(R u109 Z2318 109),Z3333⟩,⟨⟨Z750,Z6128,Z750,Z750⟩,⟨Z1799,Z7514,Z1799,Z1799⟩,(R u49 Z2527 49),Z3615⟩⟩,⟨⟨⟨Z156,(R (R Z4737 u8 8) u72 72),Z156,Z156⟩,⟨(R u88 Z1181 88),(R Z6632 u108 108),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z1983 39),Z7754,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z478,(R (R Z4871 u8 8) u72 72),Z478,Z478⟩,⟨Z1408,Z6846,Z1408,Z1408⟩,Z2198,(R Z3049 u124 124)⟩,⟨⟨Z573,Z5658,Z573,Z573⟩,⟨(R u93 Z1532 93),(R Z7153 u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2336 45),Z3405⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z6287,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1826,(R Z7550 u108 108),Z1826,Z1826⟩,Z2575,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z970 84),Z6428,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1857,Z7697,Z1857,Z1857⟩,Z2628⟩,⟨⟨(R u65 Z239 65),(R (R Z4770 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1266 29),(R Z6688 u64 64),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2068,Z7783,Z2068,Z2068⟩,(R u88 Z2879 88)⟩,⟨⟨Z508,(R (R Z5028 u63 63) u127 127),Z508,Z508⟩,⟨Z1445,(R Z6867 u108 108),Z1445,Z1445⟩,Z2244,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z615 u108 108),Z5845,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7323,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u109 Z2409 109),Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1039 84),Z6536,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1930,Z7721,Z1930,Z1930⟩,Z2731⟩,⟨⟨(R Z297 u72 72),(R (R Z4809 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1336,Z6770,Z1336,Z1336⟩,⟨(R Z2133 u97 97),(R Z7807 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u60 Z2950 60)⟩,⟨⟨Z539,(R (R Z5257 u63 63) u127 127),Z539,Z539⟩,⟨(R u93 Z1487 93),(R Z7009 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2299 45),Z3306⟩,⟨⟨Z714,Z6006,Z714,Z714⟩,⟨Z1752,(R Z7378 u108 108),Z1752,Z1752⟩,(R u113 Z2506 113),Z3574⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1133 88),Z6588,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1962,(R Z7741 u108 108),Z1962,Z1962⟩,Z2778⟩,⟨⟨(R u1 Z420 1),(R (R Z4844 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1369,Z6830,Z1369,Z1369⟩,⟨Z2179,(R (R Z7832 u64 64) u108 108),Z2179,Z2179⟩,(R Z2995 u124 124)⟩,⟨⟨Z560,Z5592,Z560,Z560⟩,⟨(R u29 Z1504 29),Z7129,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2322 109),Z3351⟩,⟨⟨(R Z774 u80 80),Z6150,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7524 u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2531 49),Z3619⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4742 u8 8) u72 72),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1200,(R Z6644 u108 108),Z1200,Z1200⟩,⟨(R u39 Z1995 39),Z7760,(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z489,(R (R Z4884 u8 8) u72 72),Z489,Z489⟩,⟨Z1412,Z6850,Z1412,Z1412⟩,Z2212,(R u60 Z3055 60)⟩,⟨⟨(R u16 Z577 16),(R (R Z5701 u63 63) u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1536 93),Z7165,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u109 Z2356 109),Z3427⟩,⟨⟨Z883,Z6360,Z883,Z883⟩,⟨Z1830,Z7588,Z1830,Z1830⟩,(R u49 Z2587 49),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z6448 u64 64),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1866 u108 108),(R Z7705 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2660⟩,⟨⟨Z267,(R (R Z4775 u8 8) u72 72),Z267,Z267⟩,⟨(R u93 Z1287 93),Z6704,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z7789,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2883⟩,⟨⟨Z512,(R (R Z5072 u63 63) u127 127),Z512,Z512⟩,⟨(R u84 Z1453 84),(R Z6873 u64 64),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u60 Z2250 60),(R Z3180 u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5864,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1655 u80 80),Z7351,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u16 Z2453 16),Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z6546,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z7725,Z1940,Z1940⟩,Z2748⟩,⟨⟨(R u39 Z320 39),(R (R Z4821 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1349,(R Z6778 u64 64),Z1349,Z1349⟩,⟨Z2147,(R Z7818 u108 108),Z2147,Z2147⟩,(R u60 Z2962 60)⟩,⟨⟨Z544,(R (R Z5442 u63 63) u127 127),Z544,Z544⟩,⟨(R u93 Z1492 93),(R Z7020 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2306 45),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z720 u80 80),Z6020,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1759 u97 97),Z7383,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2512 113),Z3585⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,(R Z6602 u108 108),Z1146,Z1146⟩,⟨Z1968,Z7745,Z1968,Z1968⟩,Z2784⟩,⟨⟨(R u65 Z441 65),(R (R Z4855 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,Z6835,Z1385,Z1385⟩,⟨(R Z2184 u108 108),(R Z7841 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u60 Z3002 60)⟩,⟨⟨Z564,Z5606,Z564,Z564⟩,⟨(R u29 Z1508 29),Z7137,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2326 109),Z3357⟩,⟨⟨(R u16 Z781 16),(R Z6208 u108 108),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1818,(R Z7539 u108 108),Z1818,Z1818⟩,(R u113 Z2551 113),Z3637⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4749 u8 8) u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z6656,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u39 Z2001 39),(R Z7769 u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2846⟩,⟨⟨Z496,(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127),Z496,Z496⟩,⟨(R u60 Z1417 60),(R Z6855 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2230,(R u60 Z3062 60)⟩,⟨⟨(R u16 Z582 16),Z5736,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1556 29),Z7243,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2360 109),Z3458⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6370,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1834,Z7599,Z1834,Z1834⟩,(R u49 Z2591 49),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z6508 u108 108),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1870 u108 108),Z7710,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u84 Z2673 84)⟩,⟨⟨Z282,(R (R Z4782 u8 8) u72 72),Z282,Z282⟩,⟨Z1307,(R Z6741 u108 108),Z1307,Z1307⟩,⟨(R u45 Z2089 45),(R Z7798 u108 108),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2893⟩,⟨⟨Z519,(R (R Z5177 u63 63) u127 127),Z519,Z519⟩,⟨(R u29 Z1471 29),Z6879,(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2255,Z3195⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5980,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1727,(R Z7363 u108 108),Z1727,Z1727⟩,(R Z2482 u108 108),Z3534⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z6556,Z1095,Z1095⟩,⟨Z1948,Z7733,Z1948,Z1948⟩,Z2757⟩,⟨⟨(R Z347 u72 72),(R (R Z4827 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1355,Z6804,Z1355,Z1355⟩,⟨Z2156,(R (R Z7822 u64 64) u108 108),Z2156,Z2156⟩,Z2979⟩,⟨⟨Z548,Z5499,Z548,Z548⟩,⟨(R u93 Z1496 93),Z7050,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2314 109),Z3318⟩,⟨⟨(R u16 Z729 16),(R Z6074 u108 108),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1763 u97 97),(R Z7391 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2523 49),Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,Z6610,Z1167,Z1167⟩,⟨Z1973,(R Z7750 u108 108),Z1973,Z1973⟩,Z2791⟩,⟨⟨Z459,(R (R Z4863 u8 8) u72 72),Z459,Z459⟩,⟨Z1402,Z6842,Z1402,Z1402⟩,⟨(R Z2188 u108 108),Z7846,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3045⟩,⟨⟨Z569,Z5633,Z569,Z569⟩,⟨(R u93 Z1528 93),Z7146,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2332 45),Z3375⟩,⟨⟨(R u16 Z789 16),Z6252,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1822,Z7543,Z1822,Z1822⟩,(R u113 Z2555 113),Z3644⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4757 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z6672 u64 64),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u39 Z2033 39),Z7774,(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2869⟩,⟨⟨Z500,(R (R Z4899 u8 8) u72 72),Z500,Z500⟩,⟨(R u60 Z1426 60),Z6859,(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2235,(R u60 Z3072 60)⟩,⟨⟨Z589,(R (R Z5752 u63 63) u127 127),Z589,Z589⟩,⟨(R u93 Z1580 93),(R Z7272 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u109 Z2364 109),Z3471⟩,⟨⟨(R u84 Z924 84),Z6382,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1838,(R Z7613 u108 108),Z1838,Z1838⟩,(R u113 Z2605 113),Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22876 ok22876)
