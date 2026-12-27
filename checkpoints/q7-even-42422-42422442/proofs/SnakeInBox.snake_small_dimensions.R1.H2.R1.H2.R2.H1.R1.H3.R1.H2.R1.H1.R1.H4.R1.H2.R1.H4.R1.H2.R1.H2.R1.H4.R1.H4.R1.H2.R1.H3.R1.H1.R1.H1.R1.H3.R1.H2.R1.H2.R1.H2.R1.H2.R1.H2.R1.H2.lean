import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s13211 : Store4 := (node (node (node (node (node (lf 57349) (lf 15369674949) (lf 139104664395965) (lf 954862082686713908)) (node (lf 11879440525) (lf 16443416773) (lf 3424597) (lf 846773497975144484)) (node (lf 57728186064937) (lf 7315693637) (lf 10939531328) (lf 57728186064937)) (node (lf 401449) (lf 7449944145) (lf 1135023662652096540) (lf 401449))) (node (node (lf 4630814725) (lf 99740291179273090748661770) (lf 3227913) (lf 138546787385408)) (node (lf 116560313335940) (lf 1007709) (lf 3506545) (lf 12617908272)) (node (lf 128654337392778) (lf 16040911015) (lf 139651063988320) (lf 128654337392778)) (node (lf 12685058227) (lf 66528306045013) (lf 1135006070465789982) (lf 12685058227))) (node (node (lf 145138219294724) (lf 8707800064226900869260) (lf 3522847) (lf 1144050653250650208)) (node (lf 303139) (lf 8389402717) (lf 3408255) (lf 303139)) (node (lf 95119232770189) (lf 16040943787) (lf 810742494416699420) (lf 95119232770189)) (node (lf 139100905971885) (lf 17114800375) (lf 136347495694366) (lf 139100905971885))) (node (node (lf 9887797112474035109892) (lf 1712209) (lf 3350935) (lf 15973736558)) (node (lf 10847144904496058220550) (lf 12986944728738600517712) (lf 138551552344092) (lf 10847144904496058220550)) (node (lf 7449485355) (lf 1135037413930401964) (lf 112155286831132) (lf 7449485355)) (node (lf 2080959) (lf 16712106216) (lf 810742497369554988) (lf 2080959)))) (node (node (node (lf 1138821) (lf 1892551) (lf 14093884496544902398014) (lf 1135006070466150452)) (node (lf 14027202703) (lf 729111) (lf 3391835) (lf 846773498109362214)) (node (lf 128104447402149) (lf 6778560549) (lf 138549404860480) (lf 128104447402149)) (node (lf 11879686313) (lf 7315726385) (lf 139646433230876) (lf 11879686313))) (node (node (lf 1613957) (lf 13893197963) (lf 3244301) (lf 1144052852273938496)) (node (lf 2080612379) (lf 104576584825608356753915930) (lf 3424633) (lf 130854501072952)) (node (lf 24741897609229) (lf 8121032745) (lf 98959536406556) (lf 24741897609229)) (node (lf 12819259559) (lf 136905641320629) (lf 6442975262) (lf 12819259559))) (node (node (lf 9597722763) (lf 44535523139599) (lf 3326245) (lf 122606552809508)) (node (lf 1368227) (lf 8389369933) (lf 98966985670684) (lf 1368227)) (node (lf 130304007577765) (lf 7315497005) (lf 954857684640038940) (lf 130304007577765)) (node (lf 138551150149804) (lf 2023667) (lf 774711499179786280) (lf 138551150149804))) (node (node (lf 11610988683) (lf 6510223437) (lf 3506497) (lf 846770197829599244)) (node (lf 1384489) (lf 843877) (lf 13086752798) (lf 1384489)) (node (lf 7449485327) (lf 8523735119) (lf 136347495432220) (lf 7449485327)) (node (lf 175926223028280) (lf 1040507) (lf 927836086473326636) (lf 175926223028280)))) (node (node (node (lf 1597579) (lf 15638077639) (lf 140204578889919) (lf 954876376337989696)) (node (lf 1269907) (lf 974871) (lf 3440993) (lf 846774597889441834)) (node (lf 1044931881915957412) (lf 15906676933) (lf 113262784675918) (lf 1044931881915957412)) (node (lf 16308936883) (lf 1657385142991847472) (lf 92365419511838) (lf 16308936883))) (node (node (lf 2617319431) (lf 59928551661581) (lf 3391773) (lf 1117005965339394126)) (node (lf 1279072873654468620) (lf 1827019) (lf 3219847) (lf 13960183888)) (node (lf 59926672416805) (lf 15638241449) (lf 6442696732) (lf 59926672416805)) (node (lf 66524816023605) (lf 139104933028053) (lf 954875276826345502) (lf 66524816023605))) (node (node (lf 10403045515) (lf 100949364644900102929465358) (lf 3457327) (lf 1044957720908464176)) (node (lf 88255274378863047984037892) (lf 16980353237) (lf 116561319460892) (lf 88255274378863047984037892)) (node (lf 130303739076749) (lf 130307900154029) (lf 1144008871808172060) (lf 130303739076749)) (node (lf 8523358271) (lf 13872496543863466164312) (lf 927833887450071080) (lf 8523358271))) (node (node (lf 13758734477) (lf 1712333) (lf 3227973) (lf 846767998940528654)) (node (lf 31338833174537) (lf 1990887) (lf 107213658521640) (lf 31338833174537)) (node (lf 7449436175) (lf 140203773452495) (lf 954875276826345500) (lf 7449436175)) (node (lf 565315) (lf 16980599027) (lf 1135001672419377196) (lf 565315)))) (node (node (node (lf 2483101701) (lf 15570960582) (lf 1148555360443547838) (lf 1117009263874179136)) (node (lf 1745043) (lf 6510288981) (lf 3539297) (lf 103365904629808)) (node (lf 94569476931722) (lf 15369543845) (lf 116561319559252) (lf 94569476931722)) (node (lf 64325255864371) (lf 9224480056519836713138) (lf 94564442800158) (lf 64325255864371))) (node (node (lf 1188972292462395396) (lf 130306960629957) (lf 3359007) (lf 1135023662652194900)) (node (lf 10551960982613777399830) (lf 2056395) (lf 3506557) (lf 16376103028)) (node (lf 97318390292645) (lf 16040960235) (lf 774711497837576220) (lf 97318390292645)) (node (lf 1414164371210584090) (lf 9298276040563618513076) (lf 116554675683358) (lf 1414164371210584090))) (node (node (lf 1155085) (lf 8781650092566125297862) (lf 3178809) (lf 14966833214)) (node (lf 8412526040113757855906) (lf 1040479) (lf 13087014940) (lf 8412526040113757855906)) (node (lf 8707709974640019669132) (lf 139104127393965) (lf 98962489376796) (lf 8707709974640019669132)) (node (lf 516127) (lf 13872496542763149099064) (lf 9298086847040151207976) (lf 516127))) (node (node (lf 5301854223) (lf 1990867) (lf 3359055) (lf 103363622928398)) (node (lf 57727649128485) (lf 1925283) (lf 112163272884288) (lf 57727649128485)) (node (lf 1450033) (lf 1144045712696983758) (lf 113256140750876) (lf 1450033)) (node (lf 1663171) (lf 2072701) (lf 9371900847131911159852) (lf 1663171))))) (node (node (node (node (lf 90119) (lf 8412670172895966150788) (lf 1139548161054703836) (lf 98962489475124)) (node (lf 14026924173) (lf 1098999269653364932) (lf 3490133) (lf 1071960076413943844)) (node (lf 57727649128457) (lf 7315693605) (lf 13087014976) (lf 57727649128457)) (node (lf 532529) (lf 7449944113) (lf 1144030862041055260) (lf 532529))) (node (node (lf 11074117765) (lf 13893214411) (lf 3293449) (lf 139646433230912)) (node (lf 2080563219) (lf 761883) (lf 3252619) (lf 1071960077353467954)) (node (lf 1417261) (lf 16577781927) (lf 1144050657881211000) (lf 1417261)) (node (lf 134702859460787) (lf 66528305913909) (lf 112155286831134) (lf 134702859460787))) (node (node (lf 1138699) (lf 8707854109071898132620) (lf 3195173) (lf 1144052852273938528)) (node (lf 319523) (lf 6510321693) (lf 3441023) (lf 319523)) (node (lf 130303739125925) (lf 16846250155) (lf 94562295316508) (lf 130303739125925)) (node (lf 12685050028) (lf 16712130791) (lf 138546787385374) (lf 12685050028))) (node (node (lf 9887797121270128132100) (lf 53331750412365) (lf 3375425) (lf 1540104)) (node (lf 11342766215) (lf 1585320401457348696) (lf 139648916504604) (lf 11342766215)) (node (lf 3288653839) (lf 9298226494919463764140) (lf 113254932676636) (lf 3288653839)) (node (lf 35738356228145) (lf 2056315) (lf 9150395803058917769260) (lf 35738356228145)))) (node (node (node (lf 1138823) (lf 1630343) (lf 14093884496544365527102) (lf 954875276826345536)) (node (lf 14027202701) (lf 679959) (lf 3318163) (lf 1071960076548161574)) (node (lf 128104984289447) (lf 15906709733) (lf 138551552344128) (lf 128104984289447)) (node (lf 11879678120) (lf 7315529777) (lf 1135043453861691420) (lf 11879678120))) (node (node (lf 13221798021) (lf 1679437) (lf 3293453) (lf 927853679867445324)) (node (lf 237595) (lf 1827037) (lf 3449251) (lf 1540152)) (node (lf 59926403964965) (lf 16712016103) (lf 4295213084) (lf 59926403964965)) (node (lf 16510337202) (lf 139104664576213) (lf 136347495432222) (lf 16510337202))) (node (node (lf 10403029131) (lf 61028331806735) (lf 3162407) (lf 1044957720103157796)) (node (lf 1400995) (lf 6241755165) (lf 10939269148) (lf 1400995)) (node (lf 103915728511117) (lf 110016824868412175078228012) (lf 94564442800156) (lf 103915728511117)) (node (lf 1564735) (lf 2089207) (lf 774711501327269928) (lf 1564735))) (node (node (lf 13758472331) (lf 14027448525) (lf 3522881) (lf 846773496364531724)) (node (lf 22542605918217) (lf 1892581) (lf 10939531294) (lf 22542605918217)) (node (lf 2886000655) (lf 1040495) (lf 138546787123228) (lf 2886000655)) (node (lf 175926223028272) (lf 1007731) (lf 954857684640202796) (lf 175926223028272)))) (node (node (node (lf 1597587) (lf 15638077637) (lf 140204578824383) (lf 113256140750912)) (node (lf 1466515) (lf 2023635) (lf 3473761) (lf 1071960076816597034)) (node (lf 127555161366692) (lf 15906676901) (lf 1117005970372755534) (lf 127555161366692)) (node (lf 1089970077883973778) (lf 1657384043480219696) (lf 1134999473395925022) (lf 1089970077883973778))) (node (node (lf 11208351879) (lf 130306155323589) (lf 3440925) (lf 1135020364117311566)) (node (lf 156136825397274) (lf 2056415) (lf 3375485) (lf 15570796648)) (node (lf 59926672416781) (lf 16712016041) (lf 136347495153692) (lf 59926672416781)) (node (lf 66524279119913) (lf 139104933028021) (lf 112156629106718) (lf 66524279119913))) (node (node (lf 11476787339) (lf 100949364644900102929432590) (lf 3162419) (lf 127558314950712)) (node (lf 88255274414891845003001860) (lf 16980353229) (lf 6442737692) (lf 88255274414891845003001860)) (node (lf 6936768500368374268044) (lf 139104127590605) (lf 98960341893148) (lf 6936768500368374268044)) (node (lf 4362592287) (lf 13872496543863466164280) (lf 92365419708456) (lf 4362592287))) (node (node (lf 918828891447050372) (lf 696403) (lf 3293509) (lf 846770197963816974)) (node (lf 57727112241161) (lf 1892547) (lf 94568939257900) (lf 57727112241161)) (node (lf 7449403407) (lf 1144045712696983758) (lf 112156629106716) (lf 7449403407)) (node (lf 614467) (lf 16980599019) (lf 1144008871808335916) (lf 614467)))) (node (node (node (lf 4630585349) (lf 15570960580) (lf 3293443) (lf 1135023662652096576)) (node (lf 1482885) (lf 8120901717) (lf 3244397) (lf 11811618864)) (node (lf 128654404575394) (lf 16040927463) (lf 136352529055840) (lf 128654404575394)) (node (lf 64324987412517) (lf 2007157) (lf 1135001672419213342) (lf 64324987412517))) (node (node (lf 1188972292462395396) (lf 130305886822541) (lf 3408159) (lf 1144030862041153620)) (node (lf 10551960982613777399822) (lf 9224371956932425629850) (lf 3539325) (lf 10551960982613777399822)) (node (lf 103915728511147) (lf 15906726059) (lf 954855485616750620) (lf 103915728511147)) (node (lf 1414197357364789290) (lf 2023543) (lf 1117009263874179102) (lf 1414197357364789290))) (node (node (lf 42334217674757) (lf 8191291231262545068174) (lf 3359035) (lf 14966882372)) (node (lf 8412490009117514285188) (lf 778271) (lf 136350381572124) (lf 8412490009117514285188)) (node (lf 8707709976289488437388) (lf 1135037413930598604) (lf 1116991671687872540) (lf 8707709976289488437388)) (node (lf 1040447) (lf 16712122612) (lf 9371873823335123632168) (lf 1040447))) (node (node (lf 13892706443) (lf 1728659) (lf 3457359) (lf 1071960074937548814)) (node (lf 31338833158153) (lf 8929278100447367282850) (lf 113262784528448) (lf 31338833158153)) (node (lf 4362477613) (lf 7449976937) (lf 1144027563506122780) (lf 4362477613)) (node (lf 1613893) (lf 1711436586065756252) (lf 1116987273641721900) (lf 1613893))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1630279) (lf 1139548161054572732) (lf 1116991671687970868)) (node (lf 1450127) (lf 729171) (lf 3539285) (lf 12617809956)) (node (lf 57728185999369) (lf 7852564549) (lf 136350381572160) (lf 57728185999369)) (node (lf 4362477613) (lf 7449747505) (lf 136347495694364) (lf 4362477613))) (node (node (lf 13221601413) (lf 15772262603) (lf 3326217) (lf 1135043453861691456)) (node (lf 2080563207) (lf 614427) (lf 3375481) (lf 12617924658)) (node (lf 26941055131685) (lf 15503777959) (lf 92361661333532) (lf 26941055131685)) (node (lf 16443154611) (lf 68727329169461) (lf 113254932676638) (lf 16443154611))) (node (node (lf 1006739467) (lf 8707854107422429315212) (lf 3227941) (lf 14966423564)) (node (lf 417827) (lf 8389369941) (lf 3506559) (lf 417827)) (node (lf 130303739125901) (lf 15772246187) (lf 918828887084204060) (lf 130303739125901)) (node (lf 16912982196) (lf 2040055) (lf 139646433230878) (lf 16912982196))) (node (node (lf 81000834017453136196747268) (lf 5436465229) (lf 3408193) (lf 13959299080)) (node (lf 15503532199) (lf 1585320401457348688) (lf 139651063988252) (lf 15503532199)) (node (lf 7449485351) (lf 1135037413527748780) (lf 116553870213148) (lf 7449485351)) (node (lf 1441187619047669808) (lf 8523849851) (lf 9371756731943835041836) (lf 1441187619047669808)))) (node (node (node (lf 1204359) (lf 13893165191) (lf 14093884494345342271550) (lf 112156629106752)) (node (lf 1712305) (lf 778263) (lf 3375457) (lf 12617826342)) (node (lf 128104984289445) (lf 15638241477) (lf 139651063988288) (lf 128104984289445)) (node (lf 1466419) (lf 7047094321) (lf 1144052852273938460) (lf 1466419))) (node (node (lf 1105927) (lf 44535388872717) (lf 3326221) (lf 954875277631717452)) (node (lf 253979) (lf 1810635) (lf 3506553) (lf 12752224318)) (node (lf 59926403964941) (lf 15638257833) (lf 112155286552604) (lf 59926403964941)) (node (lf 16510238886) (lf 139104664576181) (lf 138546787123230) (lf 16510238886))) (node (node (lf 11476770955) (lf 100949364644900102929465414) (lf 3391789) (lf 14966669354)) (node (lf 1466531) (lf 8389369885) (lf 13086752796) (lf 1466531)) (node (lf 130304812916909) (lf 139104127639757) (lf 1116987273641295900) (lf 130304812916909)) (node (lf 532543) (lf 2023655) (lf 9150359772062875484200) (lf 532543))) (node (node (lf 11610988677) (lf 14027448525) (lf 3547567) (lf 12617613324)) (node (lf 31339370061863) (lf 1925349) (lf 13087014942) (lf 31339370061863)) (node (lf 7449436199) (lf 909391) (lf 139646432968732) (lf 7449436199)) (node (lf 1441187619047669808) (lf 1007723) (lf 94564442964012) (lf 1441187619047669808)))) (node (node (node (lf 7158066364012550996100) (lf 13960265924) (lf 140204310388927) (lf 1135020364117164096)) (node (lf 12013756563) (lf 2023623) (lf 3490145) (lf 12617859114)) (node (lf 368683) (lf 16443547845) (lf 1144027568137027662) (lf 368683)) (node (lf 1482805) (lf 7852679219) (lf 94562295316510) (lf 1482805))) (node (node (lf 13356032135) (lf 114912724033677) (lf 3490077) (lf 1144027563506270286)) (node (lf 1279072873654468620) (lf 1728715) (lf 3391869) (lf 15839232108)) (node (lf 59926403915789) (lf 1117020816129425576) (lf 138546786844700) (lf 59926403915789)) (node (lf 66524816023593) (lf 136905641205941) (lf 954876376337989662) (lf 66524816023593))) (node (node (lf 11476885643) (lf 131405666967695) (lf 3309875) (lf 1728700)) (node (lf 99517413531813) (lf 794719) (lf 10939531292) (lf 99517413531813)) (node (lf 8707709976289488486564) (lf 139104127590573) (lf 918833285130780700) (lf 8707709976289488486564)) (node (lf 8523358271) (lf 13872496543863466033208) (lf 1144006672785080360) (lf 8523358271))) (node (node (lf 1171471) (lf 1745107) (lf 3342661) (lf 846773496498749454)) (node (lf 31339370061861) (lf 1990891) (lf 107213926957100) (lf 31339370061861)) (node (lf 11142328850567661961254) (lf 139654017663206) (lf 1144026463994478620) (lf 11142328850567661961254)) (node (lf 1614019) (lf 17114816755) (lf 954857685445673004) (lf 1614019)))) (node (node (node (lf 2483134469) (lf 1663051) (lf 3178761) (lf 1144030862041055296)) (node (lf 1745029) (lf 8120967257) (lf 3457393) (lf 1071960077219250224)) (node (lf 1053936882281627786) (lf 16577798375) (lf 138551552344160) (lf 1053936882281627786)) (node (lf 64325255864357) (lf 68727597867093) (lf 98960341893150) (lf 64325255864357))) (node (node (lf 1188972292462395396) (lf 8707854109071898132676) (lf 3473695) (lf 9372062998708729348180)) (node (lf 10551960982613777367054) (lf 6510321749) (lf 3359103) (lf 10551960982613777367054)) (node (lf 97318390292621) (lf 16846282987) (lf 92365419511836) (lf 97318390292621)) (node (lf 1414197357364789274) (lf 8523817079) (lf 1135023662652096542) (lf 1414197357364789274))) (node (node (lf 42334217805837) (lf 8781650092566125297806) (lf 3391803) (lf 15839518828)) (node (lf 8412526037914533249156) (lf 1827023) (lf 136352529055772) (lf 8412526037914533249156)) (node (lf 3288686631) (lf 1135037413930598572) (lf 1135006070465789980) (lf 3288686631)) (node (lf 8523341855) (lf 136905708437736) (lf 1144006672785342504) (lf 8523341855))) (node (node (lf 13892706439) (lf 12544200349672429731908) (lf 3539279) (lf 12617629710)) (node (lf 57728185999397) (lf 7047258181) (lf 116559171977280) (lf 57728185999397)) (node (lf 401453) (lf 7449976913) (lf 116554675683356) (lf 401453)) (node (lf 11953940561512599404548) (lf 1711436586065690716) (lf 1135001672419639340) (lf 11953940561512599404548))))) (node (node (node (node (lf 1106053) (lf 1695943) (lf 1139548160517701820) (lf 1135006070465888308)) (node (lf 1712271) (lf 974937) (lf 3359067) (lf 846770199574429734)) (node (lf 97318121824421) (lf 7852564517) (lf 136352529055808) (lf 97318121824421)) (node (lf 4362477609) (lf 7315726417) (lf 138546787385372) (lf 4362477609))) (node (node (lf 1351813) (lf 13758980235) (lf 3195149) (lf 1144050653250650176)) (node (lf 1269787) (lf 1007643) (lf 3408249) (lf 104466221613112)) (node (lf 26941055131661) (lf 1908841) (lf 94560953024540) (lf 26941055131661)) (node (lf 16443220149) (lf 139104933028083) (lf 116553870213150) (lf 16443220149))) (node (node (lf 2885787659) (lf 8707854109071898083468) (lf 3309861) (lf 1004399484933111844)) (node (lf 1351843) (lf 6241820701) (lf 3539327) (lf 1351843)) (node (lf 97318390243469) (lf 8389501005) (lf 927836086473162780) (lf 97318390243469)) (node (lf 16912982188) (lf 17114783987) (lf 1144050653250650142) (lf 16912982188))) (node (node (lf 9887797121271134789636) (lf 6510223439) (lf 3440961) (lf 846766899294666764)) (node (lf 1035920284480454790) (lf 1585320401457315920) (lf 10939269150) (lf 1035920284480454790)) (node (lf 4228259855) (lf 1957999) (lf 6442975260) (lf 4228259855)) (node (lf 1441187619047669808) (lf 1024123) (lf 918828887084367916) (lf 1441187619047669808)))) (node (node (node (lf 1204363) (lf 15637995717) (lf 140204578889967) (lf 1144026463994478656)) (node (lf 114361021612172) (lf 581655) (lf 3408225) (lf 846773498377797674)) (node (lf 96768366002340) (lf 15638241445) (lf 112163273048140) (lf 96768366002340)) (node (lf 11289920812058490978322) (lf 1657385143260479568) (lf 92363272028190) (lf 11289920812058490978322))) (node (node (lf 1006706695) (lf 59928820162573) (lf 3375389) (lf 954876377143345230)) (node (lf 10403070090) (lf 2056413) (lf 3187075) (lf 13154877508)) (node (lf 26941055082509) (lf 16712016101) (lf 116553869934620) (lf 26941055082509)) (node (lf 35737953542185) (lf 139104933028069) (lf 139646432968734) (lf 35737953542185))) (node (node (lf 13624254603) (lf 100948774286038799349235726) (lf 3359023) (lf 122607358115888)) (node (lf 88253503491431971867082756) (lf 14832804045) (lf 113262784528412) (lf 88253503491431971867082756)) (node (lf 130304007577741) (lf 139104127639725) (lf 1135001672419213340) (lf 130304007577741)) (node (lf 4362592287) (lf 2039929) (lf 918826688061112360) (lf 4362592287))) (node (node (lf 13758472325) (lf 1712335) (lf 3195205) (lf 846766899428884494)) (node (lf 26940786663433) (lf 1925351) (lf 92369916002344) (lf 26940786663433)) (node (lf 4228210703) (lf 140203773485263) (lf 927853678659469340) (lf 4228210703)) (node (lf 175926222979120) (lf 17114833147) (lf 1116987273641459756) (lf 175926222979120)))) (node (node (node (lf 872488965) (lf 15570878660) (lf 1148555360443678942) (lf 116554675683392)) (node (lf 1482899) (lf 135254830104774) (lf 3514795) (lf 846774598292095024)) (node (lf 876587) (lf 16443547813) (lf 116559172075604) (lf 876587)) (node (lf 31339638579237) (lf 16443662515) (lf 954857684640038942) (lf 31339638579237))) (node (node (lf 108862792384647) (lf 130306155323533) (lf 3522845) (lf 1117009263874277460)) (node (lf 10551960965571011592206) (lf 2056403) (lf 3416479) (lf 15973449838)) (node (lf 11068532859376786292748) (lf 7315742763) (lf 139646432690204) (lf 11068532859376786292748)) (node (lf 1405189058262892584) (lf 139104664461525) (lf 1117005965339246622) (lf 1405189058262892584))) (node (node (lf 13624500363) (lf 131405532684431) (lf 3522869) (lf 1827004)) (node (lf 125905692598437) (lf 778319) (lf 6442999836) (lf 125905692598437)) (node (lf 8707709976289488486540) (lf 130307497500845) (lf 954862082686615580) (lf 8707709976289488486540)) (node (lf 69823350956063) (lf 13872496543862660726840) (lf 927833888658145320) (lf 69823350956063))) (node (node (lf 2080497675) (lf 1728707) (lf 3293515) (lf 846774596010393614)) (node (lf 26940786647049) (lf 1925315) (lf 98966985769012) (lf 26940786647049)) (node (lf 11142328850567661961230) (lf 131407344877774) (lf 954876376337989660) (lf 11142328850567661961230)) (node (lf 1630403) (lf 17114816747) (lf 9150539918246993887276) (lf 1630403)))) (node (node (node (lf 4630618117) (lf 5302231115) (lf 3211529) (lf 136347495694400)) (node (lf 1745077) (lf 761931) (lf 3482023) (lf 1098981674983522352)) (node (lf 1053936882281627786) (lf 15638257831) (lf 139648916504672) (lf 1053936882281627786)) (node (lf 1387172460663054386) (lf 68727597867061) (lf 98962489376798) (lf 1387172460663054386))) (node (node (lf 145138219294726) (lf 8117504253868195217548) (lf 3490079) (lf 9372081013107238862932)) (node (lf 86441664369572064459407374) (lf 6510321741) (lf 3383707) (lf 86441664369572064459407374)) (node (lf 130304007577771) (lf 16040943819) (lf 1116985074618007580) (lf 130304007577771)) (node (lf 1414197357364723738) (lf 16712130803) (lf 1144030862041055262) (lf 1414197357364723738))) (node (node (lf 9887652997285959254020) (lf 8781650092566125265038) (lf 3506491) (lf 15972810835)) (node (lf 1368103) (lf 2089183) (lf 138549404860444) (lf 1368103)) (node (lf 3288686607) (lf 1067481769849749676) (lf 1144013269854748700) (lf 3288686607)) (node (lf 8523341855) (lf 16712122600) (lf 810742495222071340) (lf 8523341855))) (node (node (lf 1171597) (lf 12544308438262711230546) (lf 3391829) (lf 846770199440212004)) (node (lf 57727112224777) (lf 7047258149) (lf 116561319460928) (lf 57727112224777)) (node (lf 4362477609) (lf 7449976881) (lf 1117009263874179100) (lf 4362477609)) (node (lf 14295867589) (lf 139104664527037) (lf 1144008871808598060) (lf 14295867589))))))
set_option maxRecDepth 524288 in
private def p13211 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb8c2f544b5891e12dc25a849b859a1c5a171c5ed053217c416682d50bf60b8a238c49b08e117ee2478431896e10c42fbc2cd0e45120e24184b887c30e6c1f044bd8bde06042f882cd0bda0a7425e85eb0bca123c25b84b50ea2178a2f2c2d505c5178e04f85de897b0e74253c3e70d8d11ae25383d08873031c39c418188d610e41e0818b03020ed438181870d4110e60c083b5097a10e40da85fa8873060405584bd076a061c2fd8329039a07bc23184bf087217ec2cc85e50e0912f61da84bd036a06bc2f181870bee125624a849708d217860e681ea897b0b0c3b5446b88d606041da84bd035e0ed42ff85e1030e074404f85f5058e1da40f544bd88d617fc1da818103a20fa416c818703ce118c25f84bd0e191d5e0e786f70bcb0a240f6446b858606041da876d035e179404f846b0bf217ce3ab804e88d70b5423545e585aa1794235c18707d207442f981eb050e11ac204846d098d0fce1f983f105f51db61618181076a1dae0c381ef0ed31d5423247038e060f6a21bc46d086d1d3616c83e90e991cd61eb84a5097e0b6425e84088be702ac16182d507d21cd417144a187d21daa0c0c5ed0be606041e080ab05860f6c1cd83b1094217aa2f9c5f30ed217b23b5c1db05b21c323b4c5950ecf0b0c1f480ab03ba120624084c585120a1c26244a1853210ca1c8c3c507bd06062f783b50bda165416d80ab05860a742e685f305be0fbc19482e3091a125425f8497087212841e58419082e072c1b380bb00ea060420d83908b9b0a741f481dd09010a0e24784b7086202d213ec3e905b21732037c06f002909ce139827c84030a0c24f820106bd07b616d81ed08c6119c25f84ab087212a405c829107ad1d9637c8464883709a413385e70d8a17a2002c455000a122c20d45f7809e027c2fb436581960d9213fc27304fd120e24b848288f312fc23c44538196114a3b1c2a7054202ca395c27305360e8c163827e893f09d4395449d893e12723b0c2d308051d7e0da875d82fe07b2228c49f08a11bde16d86f68eb71c1c23244c585b21312387c2d90e1d1d661cf86c68b9b076c2044295852a06aa2e5c1cd0a73125424b84690e150ed61da85cd0b960b5429c82c30e761d5e2478755896e10c43914753858e0e8c219475187ce0e7c1fd44c5898a02e23a7c273073a09fa3a6c3bd03a21c3a37ac6f503d91d2e37981ea8e930e7438b474783a607a23a2c2d50d921cea3a1c47f094d1d060d883a307a91cfe1de87008d8f0b5414e82c10d8d117625b845c8e7b11b4235447b893e11ea39dc29d05860b8a39cc30f01b10ed61da86fa8e3b118c23484bf092e10e424a871d01711cde0eb82d906d6060c0f58463097e10e425e80b90522103239ac1d105b21cd2220c46d08811cd62468495097e125c22d84bd08d206fc205816103d50efe1e183bf05f51bde37b80b88e67118c23484bf092e10e424a80b905460b8a379c6f309791cc61e083da8e5f0fdc1fa82fa8e5b09e41fa83988e5707fc141472985820b54231848d096607ac172838b07f90d76185835c8e4f09d41414725892e12520a2c33902891c8e05580b28e4310e425f871f88c607aa38ec28905c51c6e35286850b93065c35543b58e0617240c581830d410ea61d483b505f510ce13984328e33123c25b84b50e2f0f9c1fd448185b20b8c24684bf087212f424046ff859a1bfa38ac04f03d2125424b84688e271234388c4bf09791bfe0eb86fe8e1f102425e84bf08c607a2386c36b08151c2e0c181ea8e13081c10c4707896e12d2382c2db039e02b405c46cb84e61b2a381c1c70766070a365c29904fe1b2c027470185b20f943778409096a12dc26046ff85b20f9437784b5096e10ec260848181720a44204443384fe1204255843301651b1e1fd82e30d8e12d237ec3a7075e0bea21fc497087d1bee1e283da8d931b2405946f9896e10c2256c495092e12b237bc1e90deb10e4379c4bf08c51bc61e581aa8ddf0f941fd4325887212fc21740d180420342191c04d06c90be61928323052d0bd61a08374812b0bd417c809503251bb61858334828b0c2c1af411f867601340a2811e8dd70c841ba46e98676046a0d2c0cd03491b9e18f810b095d1b5618d8374834b024c0d286d48dcb0f1419983dc8dc7014c08e4473891611ca18ec31d05f51b8609e811e8dbf082c00a46dd808e019218ac04500bd00a60148314884f12c4213449b8946126a101c1f5040512be01980e6889712bc2254459818e00ac18c80dc848f041c063845901b60bac176824688b3001c00480e705de0472229c33b02390ab622984af08b1091e073800b0239090612382ad048110ae245842a8db710a436cc4a308e11b5e063802b0632036a222c4a308890d161a28057023d1b561cb819286cb0d0408e436186c20bb41b246d3897e10e2368c31108051b3e029833b02411b360f684a90956119a12fc2dd04bd083e1078296867f0d041bb431583ea0a0418a8202867b0cfc19e82ba8d97123c23fc4b708fd02c616180b105c21b2621886c7896e123a146c291051a1022362c2dd040e088c135825a84bf081c12f46c386820482360c2db015a0fa405d84c5881210fc24b84c48d7f02ac0de4355836207a21a9c34d06a60bea1a7c34f06aa0bea35ec295042d013e16a8299057a0b8a025c04b009e0aea35dc0c101a1) (ReplayFast.packedGroup 6 0x1e1a35ec31b0dd9046602686bc81a3014c08c40c181820342204c13f08110b9e09f82e688bf0fa40e886e8887f06f422f845d087e13043c1478d8e4202ea3c5c275052d1e2636982db07ce1c14056828b05511e1e13b81f707820a5a3c2c27109211e0e056878183ba1dfe16c877d852202e23bdc2df04ee07dc3bcc3cb052d12460fa81f704290a0e15e828309211a8e08687728d0709dc0fb835f878a0a5a12dc13f06bd08a61d9873083fb1a8c35481970d0506ee02681fc80f701ec114825a837306ec15381b88eef05ec1da465185be078432846678046199a3bac04d02311dce187802301b51dc621184468edf0bbc1af476d85be14340ee84e88ca70c7c07345db85ba0b7c1b685da8ca3073432c45db86d6176a327c42b00bd192e03c80ba8903073c1f482c1090119260f081aa807300bc01c46478642039a061c03101850d461a882fa86f30b7416f834106f1124614c849086f30c841bc4101864212ba067c01d019d03d607a86530c9e03e432440f581ea194407e864681eb03d4080864a8ed7007c0f886db00c119ae00c86ba806700d4019825a87e70cec09f86e280af007435d4009864207d4065836507e6002402a80570cd60aea3a9c46108490d6e19c835a8e670b441d887268dcb0b4c39940518122014400a46d186760c4c0a1835e8d7b0504011807281b3050c06c466b85a20b4c10146698d421a14097866c8ccf0c4c06d43b785a20edc3688726886702ac21946658682046a2f9c29b0ea5036618980d889eb13d435d45f1853a17922f7c1150d290a7e128829f05c117b615f82e08bd70afc13482e08bd3014c36145e784e2086a2efc20d00fa096a20dc41b03e1173610f82508b2b0d1c1f383fc8a870e7c25344f5888a10a2092c4f5024a150c3474125824a04bc3344543825219aa27ac6810cfe049c33344f385421792108c211052d066e35c86a503361a1208ec00902390e3e161838e893b0b0c24e846c88af10d422f427f858e17ca0cfc27f090a115c0cf44b1858e013c24ec48f0df20e3a249c1f90575124615e82e088ff0ef4243447d815a076405d4449815a07741f4848086630cb419882fa88830ce417d433386660f7a20dc46108910e861b8836f05f5094e20b841906ce072c1d0825287c302a405c43c787ce0aa21d0c47d088202ea1c9c6d30175072639285e480b3150c2f682c300b217bc14e85e5091e1be4161838f0b290606103825880b301642a181c903020ec437241c980b217b42f8809f0a86177c0e483a1072617ba1d0c2c1053a0e7c2f2848f0df21c1c2e6439386661b941ef82810d790e3e05480b2869b12e4171c72505c909ce10f82a8849b0f041ef423f87de0f0420b42178dfa0f720c8c319040502de23d84928163098c12640598bd6150c17185ed0ed60f842f78299057a1794247847f0e56177c248847509e613d42ca805904c2099c20d82690bd201d403f85e7040e12f411180b705a60964193832d04860a441e8834d06a60e6c1ba8191078d01662ca80a907c217bc14c82bd0bca123c23f8493093a123423c80e904fe09cc05883a103f6016400f86650bce08c41c9826f0bd208fc10b832706da0e3a11fc47900f208fa1c9c215096208fc1c9807502f2023a332c22b04e207c43328461084a01021f0c2bd05321794247847f07c11dae2f682bd053217c42f2848f08fe1dac3a785ee8ed717b415e829907c30ccc1f0827e8e770ce41af40bd8832105c0e58367017a094439cc47b08791cce1f982ba87ab0a441ea423d86a6089411e4399879206441cc472d854e0b6238ec05306c91c361f486e9877a0b62127c20704b508fe1028207049d089e113823e849f093c2f44049809201ca05bc2c30bca02a424686d3016d1b8638985e48d970ccc25e46c187ca0b622e6c76307f5093e10f824e897f0dac20644b787961062258c327043512ae1f78416849b087c12644a9888e10ac033420184ea0802219c2c70865128e16a8732892f0b5438e40b185aa02c2245c0ad0b99122615e86ca890f077436040d18612034223bc2cd0ddd11b616a873a8813032437442e781961ba20fec0cb0dc102ee16d80ba831f0b5417340c5818a063a0f8c1f103f9093e16b824e85cb0b5417242d985b2102205fc2db017d02de16d80b6817b0b6c05e440b85b2102a129c2d704a5093616b824c84a30b5c12840d38182034a067c0c1019d115e2368456886b125c21a442189461082237c4b108dd110e258844288eb12ac2544221896e0882226c4b708990aa625f82a888b712fc22d444f897e113a230c46108e9038624580e08847122c21142a9890e0aa2110c4890551038623b82208187030c07040b985b602e2170c2d505c1003e0078192893f0b3c24f440d85b21032371c0cb0dc512be06484ae8647032c19146cf81961b3a381c321067d1b0e06586c281bb031c06e439984f20e6206cc0c701b1036e06380da8233032c08c40e78192039a12dc2dd04b5048606581208237032c08d411d8196047212ec2dd04b9096616e8258882f0b7c20b4193819a064a20cc2df08310f1e1e3872c823f032c08f46e781921b9a1a2c0cb0689091e09c82468bff082414b44bd840e09bc10c41c9830212f417181c90bd9178e16e8207052d072613a85e3032a072432b83c507220a5c10882070d62099c2f442e38302)) (q (ReplayFast.packedGroup 6 0x9dc0fb82210506099c1d2874f09c9088620b84d901561244138850f043e0b2c3bd818f03a2105c16b82f705e60dcc29083e908be0da4260865f044107460c7827303a2146a24dc2cd05b317dc21b84bb0e2d074626e82c30e4610bc37c8711091e1dec29185e507d2074414382d888d7172c23643e1839e192a18bc1cd0b99063e1398507082e140c14e826709d2063c24686d300f211f216dc3fb0e0e11aa139c417099e140c0fa82730a161ccc27f82bd09d2112424d427384e61e1427c42738a060b0410f84cd015609cc18b84e9091a1b4c16d828b07c21db4341427387ce140c142826304e612341bc44fb83ea14743998518882f144420b851309f6133e3288682882f13ec267827703ee11b4246871108be0e9428a428381560b0c3a2405d80ba0a0a0cec19d082d0eb61f486e90e2617c2192c18306490e661d683988bfb0fa43cc459b86d607541f483248a9f06c4355432b80b217f42a782c3065610bc37c86d3091e166c205c5e505121c12195c7230a9d0c963a5840a84cb02a41c78325017102fe05f8265051e094a152c01b0f0502be1e0832b07bd004e0088013015e0a923dec031007b1184212803c8f77108c01d47658eca1c7a21dc0a905861eaa146c4c108760fa4146870486670f14199439987e20e623dcc2870bc91e7e0ed84c108ba1ec23cec1cb03cd1e0e17e81f08ef31adc34a816d0d1906de0cc81b68a1b0b141ce873e824b04940a9805889371e0c2864483839a1eb20c9c27903250e9616f87788407080c3128619074a181220bc3070f3d0d7e3ce81ea86870d0c3328416866b0d7c19a43c7873a126c24183c68873043421c42ad858e02ca0dbc1b7055a0b3a3dbc303026a015a3dac3c5035510fe1f480ad03ba10fa3d8c0ab0b991afe1f386be839307240f544c78942131c39e871e8e5b00d4073471f83061782370c1c50d55165614e86e108bd10f6231843d092e1c44143872c893f127c206848c854f075c153871e872b0c7c25742cf872a0312113c01b0f6200ea069c2ff01a507fe16781ff04e2027410a80990b2a01ac1134091812202ba3d9c2bd057e0b0c2b847b18ee203023d2c29d0f491ea617e80010ea607c23c3c02f0f03005c01d477d80a604823a7c7870e870a740c744b5896a013a38cc00b01cd03e607c805686870d0c08d427385ae0afc13946f7879604841a184168ddf0cec37144f385861792262c0ad0e9d0cbe1e2804086570cbc195872e893f02b41f484c5031d0de616082e480130de4004449385821c6437b447b8762127a228c3b10df5103605687110da60fa43c042f586420bd2128c07904a10a9e369871108161034153877c887b075c231846909461c4439284f3051909160fc81f504890b861b783710df901ee137807a854b09dc249429f85821bba0c0c22304d606020bbc0bb02ee114421e4251882e10641b381cb053e02ec15182a505c202dc128429f887a1b4c23d848d053d0f4e1d1872b0e860f4a3d2c2c30f4a0b823d1c7a9098112b617084ad036501f603e861286630d6403881c10f450cb603c8612847b0b4c138849f03fe0eac10d832d047a0cc23d4c45d037d1c3e38787a903d11ebe0e987208e6f02a439b47ad830a07aa3d5c49703d51e1e3c3848c83930724234476f85a601c41ac876e8f3b0a7423184690e221c943ce47a988ca1be43b147a7892e07a2366c18706521b323d2c48f0df20e3a3d1c0d50312056a3d0c18900b11e7e00c80d28f3b13cc374479b81661d940f540b58596017405a4799815a10fa1eac3d503d11e5e0d186488f17073c3c5476f844609b412147358ede1be4232842f08b61b4c05487348e930b143a442c983060b22390c72101711e560e980790f27060c3c64791853a1bda3b7c0a90edd0f1e16283c68bcf07fc2f346cd8d9a0f4a330c2c10cc21bda3c5c4970e15198624684970da6116c33046018c0202ea3bbc3e70c0e0fea3b7c2cd01651bde16085e487ab0f5437b475b88ca074c0f5474f83a602ea1eac46705120f5239ac1cf07ce198605d81eb0c03057c0df41b383661cd22ffc3cd0bfd130e0c38329036a180201fc20704de00fa1aac1b1015a073c1aa82890ded0d560e780ad03620d5437b83d508cd0f461de80ad03ba0fa433086e90982130c22e847507a206640de473983621d3237ac6f501751cd619483d287ab11d41ea42c9839e0b2236fc2910e0916560fb86de841b109c20f403781aa06243a74015806e0052071c26f04bd01f613280790b2900de071807d041a00da05fc26500f202fc39c85948323073c0ee8622805700ac0c84661877a0fa40ee87348127024c0c9420b84161e2a2edc5db0cc11d3e071810e8bdb031c0658152878f0a6c3a7436182920d8216dc2db078d0c5e13185ec81bb0c5c06e475787de101a16ec2dd040e1e2a386c1dd0e1901ee103807a87730c5c1dc45cd822a06fa2cac36d0b990b2616485950c0f1d6c0f54601815a1d5a1ecc1870eed0c3605681cf0f19080e101839f073a1802101c6070746186a036c0d5021d012e16f827505a20fbc025406980d201b400a40cd8dda0c2c3b74041819a03240d6403f843208541868202800300fc000804087a70f4c14383d88f1f12943c3c71108bd0f1e05683c6849f09bc127425b859216520f9c33b04b503860f980e08dff02a437f478385be) (q (ReplayFast.packedGroup 6 0x1be436984650e0a07a40f580a3030e06da05ec21f00f2094c14780bc817f01e405f412183060d1c0904199852218dc1618619033201be134806e85230aa4148846b0b710aa6148846b0152073c38f82850f2a118c23286390c5e116c37c82a9056e0b2c39142a98ede17d43b187b08523185c0cc829d0bd6123c37c82c30e45038e1b380e2850b085c38f4271864e12f2126c4a10b0502d605580b4848b0c6c1ef42258eea19b210ec40d085e17da0f1c3e90f3e12820ccc2b70026159429781e3015a06642bf829d0986087429d8581052206c42ab83310a921eb43c584630542116c2e641998aca078c297822509a2060c16d858103320932112c5830a5e02b40ee8565090210341a1858108c6099c3d68318843b14bc05681e307ce198210bc43108c901be171871e8027004c10b806f0b760ae42de4217856e004c112821700de16f40e683e7079602ac16182d50e5217ec22d85e505ca1afc142826104ce063415485b5035a08740c085df0d960dc4073406f802601bc112c61b0b4e076416185fb0bca0a241324013856e085c16f80ab05860b4c1f7801304e20934112878b048908961128618849b0b4c1978229047e093439881c306360e9c1a9875684e30adc10b82df07de0b4c0098271033201bc23585ba848309043914199865e0662138c21705be0fbc169801309fa169c0cc861908da1234369847d00f21dbc308422588da123c37c838f0b4d06661ac823f0e62093418d86fd00e208941388198848b16ec2cb846d09321cf42414241885e1be4369848f0815085e10b83bb048216fc2cb81850b3509060e780ab05861d9c24b87ad0bf1085e16183bb0156085c1eb85950f1616fa10bc2c3078a085c1dc83db07360b6210bc3c5065e01c41698359048a09c41208199056a0ac411285ff041e085a1ebc63d0ece16ea1ddc5a70ece18721dcc63f0ece16f2148c1d3053a1d1c2338469094611d439282910e860f5c1338327097a15da1d5c18303aa07ac23184690e221c943dc84be85c70b8c234434d823e17ba1a5c48f09e501be0e98183087501ae035806e863315243b78576856f182c15b85b0857317ec23642a786d6060c15342b78c5a074c0c1843b0ae103fe331868501fe1aca12cc6a10143028434a41f982be1a520fbc1f703f209640c7411d823a036a157c2fb024f0b441f883ab08090286093866c801b003400380a084fb0fa408a81db0f4609f2155c3390da90a2e15582b3080509ee1dd8486848309c41ac824084bb172c027425b8582096c134834c84930c0410184710695090e05681cf0f4d06be0d7875c84070c0400f81f083fb0bfc07f86ba833700c4075803a83330b4c121411b81ce00d419a40d78d4202be33e805382c61a32007c1fd07c60fbc0078053015e046c1fa809301ad046e101811b0c0a129c301411b823610cc14c829b0c3d046e30b87590c31035e15783ef07ea003c02980af038a1dec1e580ab059a0adc16f80b30df2123c06b81990a0a066c1cd811b0e4d066e029849b015d066616680ab01661be424780d7086e12ec3a8411b81760be40cd83190e5d035e30287910c0502ee04981ac815f003c2a98053015e15a42a18566815f003c26684cb015d014e1f78053001e15aa029c3ef00a6003c3104053801e0fbc2d680a905860b54029800f07de0ae41f185090a16035c0e580af0c4a0e3c3d28265085e098414586d3055202ec124807504ba1852029c3f50826103c08d400f87de003c029855d01561824161878b0b41048630383fc80a707f400781cd0242156c02984690e4a1e442ac405387de07140294121859a1d540e683ef038a1194029c1e900a607aa007c1fd0242073400783ef038a0fd435581af033214fc1e58093035a014c38d81070d41066635583e3059a06641fd84b9086a17da0ccc199049f17dc22b86be83fb0b7c1978683015d078e0e7852e8237024c0d5400f81ae104c00740d787ea024c378400f87de07143558053049e0fd41fb8411001e1df4042869d0d1e05b434481a90d2e06640cb869f0d020ee408483de801f0fbc0e283f507ee003c34e867502e205cc347868901961bdc08d81a901ca004434b82fb032e035c340400f87de0714007867b03c61a4c1e48107035207f2007c3ef038a0fd41fb827b087a19c40b686730dee046c09c800f083510f608381a9083719bc0cb867684f705c40b981e30d0e041c0d4867f032e1a420f1c3f70312046a029c3f703c609ec35b816102d2014c34a427b88261ab2127c27b07de07141f1824f0b2602ac0e681af02fe1a9c20986a90d3207340f2808508c6106c33c424f8152060c0e7843d035e1e341f782b900ea01e412785d8887b073c1f186a70dea079420984630d52106e22d8171037d0f260b581710d1509ee1f781210b160fbc26f84e1015d04860d883ef0dc1014e09080530cf9064e13d819285270a4c0d543758642039c00586c285db0ce41bb42eb85d60bb41ba431d87920c721d0c3a1047d105e0eb843c86e7006c3d44343839e127a16bc02105ad04be1e5834281f304bc07c419d81f606721aec33906b90da60a386a285ef054433342f3836a1b3216dc0ad05821eaa16bc3090836030213bc3030d75025604a833c84e70c0c33542218b5a169c1ce85aa817702a405d41d1858a0a6c1f3839d05b5063e0e8818f082e) (ReplayFast.packedGroup 6 0x7e35a82530d620a6c11782530d62022c33686b5003e043416686af0056027c22c42cd860208b4022825484a7023400f4105820a1aaa117c01f011619b435a822f04a61aba00fc6b50d42007c165c38b0d61085e0b1867c803f198c045866d0d6a1a84099801f0d5e084c359810303e7021c0f9867c81171ad410b808b01021ac433e82cb0232051c1b4869502d61a3408386d704350b2e3428291024604ac34a804d06ca0df435b42178d420b2c08c82170d290b2e33186a10d6a1a1400c80f7026209cc156c44708460ab2113c0f7044e00bc0f742c983561ada163c6ef0cf903f607e86aa856f0e1c35842ad807207ba148c6850cc603ec331801904e6111c211829085370e1c35942918cc600ec0178285810219f2001c017000507ce00b8315041a00e20cdc66d0cc60c440cd8685025207cc34a419b8cda078c342801700be10a4222842103fa1acc142867d0dce066c34642858d0a19b407d8786845f198c00b8685026a08bc35080f704e6111c001c42b0846017c001803a845f1a1409a8663002e08bc35882130d6607f4223842b062a022433e422f8d0a04d41818663002e08bc0338429088a01b435d427d84da1a520fdc01f0d6a07ec10d827184da1b4434a426d82ba1a340af831f021212bc33e401f803e04cc11882030db6019a060c66d0d42007c342866901ee030411384470006193a066c14903c607ec358821b045a043421c830506c203341d986b884ab021433e40fb81f61aaa116c22d0ed5094e3428663003e08c4101813505ae118407f80eb085a1a3418a86e70cf9090633680170d421a1433480f7061213d4033423d85fa1daa078c0f10d55078e023804503c61a5210fc08d0d61085e0af81ef80fe19f20f6c1690d6d07a62b780790a5907960b5867c83c70fcc33e41df84aa0cfa0edc68d02e61ada0eac1610d2906be08a8058835705c434a419f815a1eba0c8c1710cf902fe05f819103c21ab40e781db0ad9064629584c70a6d02fe0c8819f0ae614c405684d509b20f041f780bf0df615e41d383af0741067e29885670b0a130c29e81830d4206242a5812f0bdd064629885870ae60b242b340b98ad20e742b240b382161a32036c6ab0d0a03ec331406b80d6078c036409988ba1304250406d802a188a035c06d00d6005431183c5032207a2035c06d002a187c31183bd00b201ac2438099059618343b7832c80d70054301862100d6187c31186fb073611dc20684b280d70054035862281331c343aa84c080d7077c035407b82be19f2037c5e90d6d01b600a85a880d70e7c166873e80d30e7410f4037844609b42ef806a802b060c12980150e6e13b42758241002a0ef4034806d0b8601bc2cf80ab04fa00dc2cc406f802a075412081b104820ef4387406d802a075412083bd059a143438085b9073e027c2cf4069802a0754120859108be1bcc3af4037831200da00ac217033e00540c1806e806f01b407280d5073200dc0e0834f02b6025c034406f80f601bc04c8291033102660c183cb0ef6074c05481eb08ca1be405982cb050a0104054823d0f2a18aa03dc0a900de01ec15b819880f7060c1e580a90482074c0f584630da60f8416e84c30bad00560cf80b90152074c0c1879503d618d423286f9002a0ab431d40158a42147c04c809d00f6005205cc5dd048206d405481d302fe1bd40f2807908c618d436980b9051209c40f6419f842e17140cf859f0156027c15b85b8833f060c12083cb036206bc2dc819f0e56063424281ab0e7a1e720d7c241036206bc0c184ed09d607bc23286f90e460b2c11e85b2835f09042c881af013e16e416381cd0ed21d7a0d7c3cb05be09042c881b50b3e0ca41e985b9039a06bc23286f908c6116c05582750ec60cc40de42178536060c10b81d305aa027c31c82c701521e6a10bc5c3039a085a14dc29b030609040e282d50a9e182216ac1d3042f085c0f5429b8b8609042cf839f0935094e12082c3053a094a0cfc2c704820a6c0d8819e822f0fb408b81be833f0e8c0cf41d18e920c9c25981d10da61b7a147c1cf05b507f600c81fc840708c410140f985fe03e2037c3cf00dd0a360ee828c84f719f40b186a080d701ac047426582be09ea120c265051e090416183aa84830b0c03782410b8d0a3e0378641054e1702142c3cb05b90996147806f03320f2c13282c3048201bc161828f03321c7c234872505ca099c16e85b684cb01bc05582750b821e542f18630843f027c0cc41e985b217f2037c1e9051e114410f8013058601ba10fc5b90152087c31d87370b71087e28b83f909f608fc3ca86fb05c218ba0f4c1e90586087a0f4c265050a07a439b864283d3099414286fb07360f140f486ff01521e5416e8634850b170c16a85c484cb07a413280a907820a143ca82dd0c650a1639a8265850a170a12dc38f04ca1be4144834a83d30a3c0f482c30026090412d85bc83d30a3c2dc8639059a07a21abc16b0d290d4e0b5868c86a31c4436043478d92013a198c18d035a0c9614b82f90e590b8e263864285b3063432442d586d607541f2832485a70dac0ea8324856f1d9415640bf8832072c05f42b583060722158c35706a10aa614c81c8851f060c1474291858e02a405986f90eb50a3e16387690bc1094e24a85e4849f0d643b0421f8eca1c8a0f4c1cf015202cc24d824f085e)))) (q (q (ReplayFast.packedGroup 6 0x201ec0030002008c35a80250d6600f4336801d0456041c08080450cf90076012868501fe000c00080230d6a0094359803d0cda007409a822b0f6e111c215805700ca1a5402186c2807b00f40828662807b198c0458685028e08ac03d802d8642041c07386d7005a1abc152801b0079022e01586950256022c331407b80f61a32045c22b03fa111c23982a50d5e0e1c11a86b0804b0094346808b014303c4331408b8002008c012868d00f619b435a808b0d0a0c3c08680b30d2a198c001822b0062005c0508429015d02ce09c8341023902be023812d00c9028621087808117000c0008023004a1a3403d866d0d6a08ac09a801d09521eda03dc02b006b1a5404281e480570d040dd402580460c6c00086550cae042c0738035066a0bac1e583248047000435b802500461a340b9867d07e61de2011c02b0d66000401280230292000c115810705ee1b5c33686af03c608f2011c0250d6e00040018685004600ac359807b0cfa0fcc34a81290cda08dc041c3810d6101ee03d81da80430bfc115823b0d5e00840f8407b8d6e1a14011800100f61a54094866d02e20a1203dc02508120002029c0030456198c07f804480570094000802b0ef20004012802b0d1a1adc1f9800880571adc373867d081206aa011c68500561acc0118695004a198c01cc003045607f4223842b08e6015c152805280471a14015802300720092029c6af047619b201cc6850d660bfc001822b023e114c3368043003a0194214844501fa1aea015c02b0d2a1de400080530d6d00ae0128685004600041f9867d0d6e198c01580eb08121a32015c3b502e602ca011c0250d6e0004001822b0246053c09f866d0d2a015c214844502e21de433e86e70045009601281230d6e1ad4000807b00561a54096866d06d200e2015c001048e00aa03dc6b5004a1a140958695026a048c11240258d6a0094359807386f61ada02bc01d0db90096012866300021adc02b810d048e04e434680f10769009635a86630d0a1adc012866d00f601cc346407b800205cc12a40738d0a006400086e70cfa0c54214844501f61eda012c6b70002009402bc6950ef2014e3738190804b000409e802500571a340b98056804b000409e810b01f60ed2004c1730cf9000635080030456198c00480250002048c029866d01420cec01586b302060114371867c808b005c0228787041a0182015c66300061a8400480250002048c02980a100561a34033c1650d6e1c7410b4053845608ec17b86af01d2014c1b986b280a7006c07481090d1a00c401d841d083e112c23781f105d2030a015c31f02121c642294001804a002433186a1000608ac015866d002e019c214842100a61acc081800080a70024350827d004a000c00486a10cc601cc015807b02861c74029407b8d421adc0ea81430dde023a015c66300e6000c11d815105ee086c084868d02ca00ac35b4073800608ac11982370d5e19b400d806708521b6415286b300f61a340b286b700e609f203dc2330d5e031c115831f02121bb413581f1031e0c1413686b90d2a0cec1d480d8804b002433186a1000608ac35a80250cda005c099806708521084041869500f60b2a041c26d009101ee1bf86b700e61acc08185e90f0e19f2039c31b03be014e33e80530d8a1c0a02bc0d10cf900e61bd86b2804b1ad400486a1004a00e4024c3890d6500e635086b506fe1adc3b981090d1a00ae191802982ba1a52012c0710005002633186a1000608ac32a86570d0a006407b8025005219b433482410d5e019c0fa83110852111407c866b019e1acc18386b9007200ac35b833906ba002434a815d0d1a032418e820e8013195438e8009015d00ae0b0802b0d2900e60fa86a100521a142f6815300561adc18d82b1072e1724352402b82d21b3c33e40298d421a1407b8019045608ec357830905ae07c409185ef08c2109401c82c6804b198c350868501ee0064001822b0d6a04c413b844708560094033866c804b1a8435a82cb0d421ad4331837f0d6e0094041867d02be0c8c34a4025800608ac35086b50d0a04c400c80f704ee0dfc35b844708e608d435782a50d660c6c211815503be00e433e40238d660bfc07e8056803f0e343594003803e000c012831302921cec35b80290cda008c0fb80cd0d5e00ac36b810d020e0864346820902da012419d869480bf043401380da80530c4c0a4873b02320bdc34a8081020e0f2433e40258006007c34280230d62009433681e303361abc184822c804b008c001801f029e020433e80290436009418880730e76013416440298cfa1ac400f80bf028a1adc12f824b04d215ba011c08d0007198c00f80bf0d42000c011866d00f61ac404586b30436040c0fa802b0e120864104805f009200a419d80a080bf005c00f805f08521084000408b80f61ac4350801f011605141c286b68117000c011866d00f61a8400f8313018e050c0fd86950d5e07d401581610d6e0c6c1ad8127069d01ee33186a1004619b4001801f00f61acc08186d104b207ca03dc01f04e21a8202fc1230286017c023869480930c4c06382af06c500a62a282630a8d008e350800302321a5400f81510046012403d40038d42198c34280f7011619b433480c100061abc223802900ad022e33186a1003e0d3434280f70032089c35782ad0cd600a618380290d71) (q (ReplayFast.packedGroup 6 0x1b1a001c0250006005404f825d0b05000e001809f078a00942b6861d07b60e6c25a4003804a15b43138003094d00960198025005200aa01bc2a305420c5a012c025006600ac00a81950a6200dc29e8187013e15f416280ad039e0f9c0cf878d0eee07ac0908795014601dc231845b0f1206f408b80e108aa0b3a01bc0150a6202b40e784d909aa0f9c1e0809f0afa069c0d08097058a060c090879507ba06b43c685730af2042c03a8036804b00cc0158015004a1612019c02b002a009401c8535015a00ca01cc039039a0b0404f81830552001a01cc2c104860a3c05681cf07ce1ca40c386d308b61c140de8289014606dc249402d83a60ad2015c02d004a00ac30f402d805a00ae1e5802a805b00942d5802d0ad100be0c0836d0c2500ae0d383da804b009401780150056161c29e81b502fe07340f384650e0e1d2401ac09f0af90096012802f002a00ac2a5802b005e00542c3801501aa0624298809f022607442be402f805618842b3809f078e185a015c02f0056006405680150067027c2c08031857a1e2a017c02b0ad60064016c1d904b500ae01582c10f22123c383874907ce123422d86d3002a0a740e681c9013e14bc056860080570f3c15c83e70d8e027c05c4029802a161a012c123038d008e04f822080430e8c2b2401f854e14d200ec6fb078a1e5a00dc58b002a189200cc5ad002a14d2008c1b107a900261f481be800f169c00a852e80070f3c03440018002021400480010316198c00386b3000219f401780090006048c0a4868501fe07f43b88024800f0004004818b00060c2c33e86570caa04fc34a800706a5002600480850001002600080090d1a042c35980110d6e020c046800080230004004868d02161acc08386850cc60064355867d005e03a4001801d00221a5401d841f0886034c0b781970d5a06a43524011827e04ba004c67d0042000600d86a1003e000434681010d6e00241c186b28013007c00d8001072a1a32000c01f0d420004359838d010e1ac2000c001002a006c33186a101de13bc2e984f1003e000c18580870d62059413482670d6e173c2e8833906361af411182fb00220efc0ae82ab0472002434a401f80361a8433e80d700521acc1c186b706ea07e200dc6a100561ac400f801b0006008c08486cf0002005403f81248047000c00d86a10002005434681650d6e008c02c815d0d2a050c087402b810e006e350867d03da035c014867d0006006c17a812f0286044a014c67d0d4207b433e800304f61a34014801b023e023a014c6a10cae195400d82f502ce1ab420a8210804b000c3c0803b0cda006417b86848047048c38e85ee8043000c1738356803b0ce4375400b80161352004c27907ea002420c4017802a1612008c33906360ddc12b821480130b7c209800880170054280400380061ad4008800b048e1a8400b81090091005e001801106ea000c00580110d6e005c33e84af05de1df200bc24702d21a82005c6850d6a002c35081310022000400a805902b60134361800b0002005434286b50d4204c402c815b0d6e05a40f7400b8d0a002c35a8011002e00ac33681350041005e001810b0d6601cc35a400b800600441ba86b70006004400080150d6a01b41bd836b0d661754329800b0ded004635a86570caa000c00b801d0d420e2435981090021007600b86b50cae195400181070022007435940178d2a000400a86b50d0a04ac00b815500b1008600080150f41005e34a86b50d0a04ac000801500b20a440ac4011861e001e18f811a8007000400a868d0d6a008435080030cda04cc02c801702ad000e00180210d421a34003811100220504033402180061acc35a801d870e087a00dc1f90d41000e00080150d1a1ad400186a1003619b4099805902ae059435b831b0716008200dc0030d421a340b181ee802300a435040038002005435a8007021a1a14001866d026a1e82004c2bb00aa1b0a003c00700120044359401782c60594037867c80231ad41c486a08013001c34686630d42004435a801d07161ac410986af002e19b400487530405005e00b801100360ed200ec6b50d42005c008801c80431ac40ef8216803b00c435a8685003209cc3dd8446803705040144017824604cc098866d0ee61a12008c0ed0d55001e00380030cda1a3435a80110cc6005c00080150ba6002420f842708de080c35786d7024604e434a804702d6018c33e826901121ac2008c007000619b434686b50d0a1edc22384230cc600260188780800f02843464003800600ac34686b701020022001c081004a1a32000c0010046007400881490626198c02f86b3000603a407980db0d1a001c32340038002008c00e801102920c4c02f86b30cc6000c115801b0cda078c00b802d0d1a00c4030820d0075006e331822b04760da417b86af0d66041c00d82a50f7a1a32008c06d0cc60004010868d006a007401180010006195432b80cb027e0fcc08f8453068a19f4336801100aa014c185831b0dca0d72010c6850032008c00e800100060c841768223007a00cc073810b0d661aac2048695007204a4336802108e6111c069819d032e1ae40d286a4807b0074011832105da09ac001401d803a198a012c3570cf9007600e8025020a1aca00ec6630d6a009435982b7007a1a340008023003a010c33e816b0d2a04e433240438112) (ReplayFast.packedGroup 5 0xedc01b833908060e6c16f833d014e0dbc01a80250832072c228809f007200ec00885290a66060c0d882f30a4a062434d4011807a16140088558807b1e4c0ff81e9057e1e2a01dc5670ad214ac2b1829d04ce094201cc3ef05a20f2c2558275074a001401b833908060e6c16f833d014e0dbc20c81cb08a200e404f803b002a096c301861f0ba6184c0d980790726129201dc0150b5216742d285ab0b1e0b0c133829d095900e600a83cb05be082c13a82d109561dec1d2800507de0edc01b833d014e0dbc01a802506ce114404e8205012201440258189011e07fc13080390b5216942d185ab016202dc2364039802a10640e5825b0c1a02f43094037840e0dda01ac2d1080e049c220402789ee0054264400584ea17fc159802705de0b440028035080a05341004035800a0ffc01a400584ea17fc159802705a20fe4203828b0cba0094091814b027619143268337000a0a0432d4027813e0b4413a803705f20c84072831f004e03d42ed4037879a0bc404f80ba806b195c13a85fe806709bc248402f87860912013c459004e0374393402b8d8a00fa014c32f0a09009600181c28047000c0e2401383260252002c2310491000e0118003002600942b981c10a96135c2698567032a06141a48531015a073c390830d0f5a028c052846308ca116c2268317022a01dc1f581370372031402d8004804b000c01180130ace07042a581cd030a14c405687950f1a15e403a86c48047000c009809f002a070402c85a90046183405a842f08f2026c01f807c8047004c00180150b5202ac0e08059022a05f40ec802302ee0d9c017402380ea01e4362861280270094011809f00261c2c009801500060704231846908b61c94027857f0a920a7401b85e48047000c114809f0026009400a8183004607aa012c1cd0025007e0eb801e8047118c23487110e4a013c12640138006004c04f8565057a0a640e080230bca1234369844f08b614ac1e58059035e07640be847d037201d403c818d0ac606b406f80e302e9008e009809f0aca0af42b684490a55004e00181c100b202ac04f8013004a1d9c161802304520d1c0cc40238c1e008c30e40258b46001c011c26900b9004e04f822b04fe004a00ec537002a16ba001c01d000600941718620803b0094001801d0c4600542c4401d8006006400e821d03ba16142868034803b009400e40198b5200542984003804a000c00c8022803f07ac23184170da61c4415182a10efd00660018019002a007a00cc0190ece15aa011c629002a1632001c02300061bec1cd81a3053e124c3da84b3050e072c1a8402380060f94169800307ca0b0422485ab0046))) (q (ReplayFast.packedGroup 4 0x2e00b80ad039e0054005858903c20fa43da818d013206f2005c017004608fc00182df078a002c37d8451005e10040088013035a003419980e6802f009c00b801506aa0e8c011802b000a15f2015c017002a009c39c8588804f000c01b8033004e000c0ec825b0aa5009e0138003002a156c0198025004602b4016855f001e1e2c15e82bf0aae15541d8802a805b00541a1844904d20af42aa847b0aad009e00a8003039a00b42af835f02f60054001803306be05e41d6874f08fe0afc13080750aaa009c047402d8046000c019829d002a00142ab82bd005900ce001859d002a14a2015c24f005500a63b7802a804b048c012402780e200aa008c0330df9002e00880290022139c005849d099500460138011002a0cbc26d40118022005439c84e2806f156400a8602806700cc0c74035839612da018c3bd0e8100ae015801500b100ae29381d90a960164018802b0a9a00dc29382690a8a1b2c36283d900ea0a3c262832b0da611ec246804f006900de13385468057016401285270d5606c42a0809f006a013c24686d3098a01d40154031806e154402c8039065600142938035015a00c201cc0590a720de2015c0790a8e026c015403780b20d0c293403580b200542a4401187960102002c3cb00820fbc16883cb09561dec13a83a5000a) (q (ReplayFast.packedGroup 3 0xc9c15f85e70ac100560138003002a005c00d806b0b5202a42f98617000a008a00dc021093a005e00a80170b56187c00d8767000a189a00cc533001215a2006c00d0df5002e0058018804300542d482830b55007e0138021002f15a400b8618802300442b5401b8022006a00bc0150b5612c430f40138f1e00c2008c3f9004500361998023074e0ec41c883c50006024c00686530359002e2b38009815a002c01280230012001400a878b0f2a0af418c87b28013008c012800b015a073c00a8009030607ac3c6849700f20afc2bd80290ae900260f0800b015a073c00f828d087e11740c6829500120a4c32c8265052d) (ReplayFast.packedGroup 2 0x2003400a80090046000c00c80270a5606c43a680050039000e0018009004e005400c800b053a001c2958013003a003c0d880350e29002600a800b001200442b2801f0911004600480150032009c008800b053a00142b683d10916)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13211 : (runProg 5 (evenMask 217) (s13211,get4 s13211 0) p13211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h56 h64 h72 h76 h78 h87 h91 h92 h93 h100 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u76 (R u72 Z185 72) 76) 100)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u107 (R u100 (R u76 Z2277 76) 100) 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have u74 := (R (R (R u76 (R (R Z615 u68 68) u75 75) 76) u92 92) u108 108)
  have u80 := (R (R (R u76 (R (R Z616 u68 68) u75 75) 76) u92 92) u108 108)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s13211 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u100 Z1771 100),Z3203,(R Z5611 u96 96)⟩,⟨(R u72 Z382 72),(R u74 Z2201 74),Z3710,(R Z7425 u30 30)⟩,⟨Z1007,(R u49 Z2528 49),(R (R Z4570 u96 96) u112 112),Z1007⟩,⟨(R u56 (R u23 Z1208 23) 56),(R u56 Z2846 56),(R Z5181 u78 78),(R u56 (R u23 Z1208 23) 56)⟩⟩,⟨⟨(R u1 Z45 1),Z1913,Z3353,(R (R Z5781 u96 96) u112 112)⟩,⟨(R (R u74 Z510 74) u78 78),(R u45 Z2300 45),Z3831,(R (R (R Z7659 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1094 u87 87) u93 93),(R u113 Z2614 113),(R Z4708 u112 112),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u74 Z1339 74),Z2960,(R Z5245 u79 79),(R u74 Z1339 74)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z1992,Z3467,(R Z5867 u112 112)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2332 45),Z3882,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1127,(R u113 Z2720 113),(R Z5089 u78 78),Z1127⟩,⟨Z1563,(R u107 Z3031 107),(R (R Z5304 u79 79) u112 112),Z1563⟩⟩,⟨⟨(R Z269 u8 8),Z2049,Z3613,(R (R Z6708 u64 64) u128 128)⟩,⟨(R Z960 u27 27),(R Z2457 u16 16),(R Z4184 u78 78),(R Z960 u27 27)⟩,⟨(R u23 Z1152 23),(R Z2784 u120 120),(R (R Z5149 u78 78) u96 96),(R u23 Z1152 23)⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u93 93) u96 96),(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z5438 u112 112),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u107 (R u100 Z1818 100) 107),(R Z3234 u64 64),(R Z5645 u112 112)⟩,⟨(R u72 Z389 72),(R u43 Z2214 43),Z3735,(R Z7503 u30 30)⟩,⟨Z1019,(R u49 Z2532 49),(R Z4582 u96 96),Z1019⟩,⟨(R u72 Z1239 72),(R u56 Z2853 56),(R (R Z5186 u78 78) u112 112),(R u72 Z1239 72)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u109 Z1931 109),Z3375,(R Z5788 u96 96)⟩,⟨(R u45 Z622 45),(R u45 Z2312 45),Z3860,(R (R Z7738 u30 30) u92 92)⟩,⟨Z1101,(R u56 Z2646 56),(R (R Z5060 u78 78) u79 79),Z1101⟩,⟨(R u91 Z1397 91),Z2976,(R (R (R Z5272 u79 79) u96 96) u112 112),(R u91 Z1397 91)⟩⟩,⟨⟨(R u65 Z221 65),Z2000,Z3496,(R Z6312 u92 92)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2337 45),(R Z4138 u78 78),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1134,(R u56 Z2750 56),(R Z5096 u78 78),Z1134⟩,⟨(R (R Z1571 u78 78) u96 96),(R u107 (R u91 Z3041 91) 107),(R Z5317 u96 96),(R (R Z1571 u78 78) u96 96)⟩⟩,⟨⟨(R u72 Z276 72),(R u56 Z2063 56),Z3618,(R Z6962 u30 30)⟩,⟨Z989,(R u49 Z2490 49),(R (R Z4216 u79 79) u96 96),Z989⟩,⟨(R u23 Z1158 23),(R u56 Z2795 56),(R (R Z5154 u78 78) u96 96),(R u23 Z1158 23)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R u45 (R u29 Z3121 29) 45),(R Z5466 u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u100 Z1869 100),Z3250,(R Z5768 u96 96)⟩,⟨(R u74 (R u65 Z437 65) 74),(R u43 Z2224 43),Z3760,(R Z7579 u30 30)⟩,⟨(R Z1038 u68 68),(R u113 Z2554 113),(R Z4656 u112 112),(R Z1038 u68 68)⟩,⟨(R u91 Z1284 91),(R (R u56 Z2865 56) u64 64),(R (R Z5203 u79 79) u112 112),(R u91 Z1284 91)⟩⟩,⟨⟨(R u1 Z91 1),Z1962,Z3452,(R Z5844 u112 112)⟩,⟨(R (R Z693 u10 10) u16 16),(R u109 Z2319 109),Z3868,(R (R (R Z7786 u30 30) u64 64) u128 128)⟩,⟨Z1108,(R u100 Z2670 100),(R (R (R Z5068 u78 78) u79 79) u112 112),Z1108⟩,⟨Z1426,Z2984,(R Z5286 u79 79),Z1426⟩⟩,⟨⟨(R u65 Z231 65),Z2020,Z3540,Z6476⟩,⟨Z906,(R u109 Z2361 109),(R Z4168 u78 78),Z906⟩,⟨Z1140,Z2770,(R Z5101 u78 78),Z1140⟩,⟨(R u29 Z1576 29),(R Z3073 u64 64),(R Z5375 u96 96),(R u29 Z1576 29)⟩⟩,⟨⟨(R u72 Z289 72),(R u100 (R u72 Z2088 72) 100),Z3635,(R Z7086 u30 30)⟩,⟨Z997,(R u113 Z2512 113),(R Z4276 u96 96),Z997⟩,⟨(R u23 Z1164 23),Z2830,(R Z5166 u78 78),(R u23 Z1164 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u109 Z3137 109),(R Z5471 u96 96),(R u49 (R u1 Z1688 1) 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u100 (R Z1888 u68 68) 100) u108 108),(R Z3260 u128 128),(R Z5776 u96 96)⟩,⟨(R u76 (R u74 Z489 74) 76),(R u43 Z2243 43),Z3764,(R (R Z7643 u30 30) u92 92)⟩,⟨(R (R Z1089 u87 87) u93 93),(R u113 Z2558 113),(R Z4676 u112 112),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1311,Z2942,(R (R Z5217 u79 79) u112 112),Z1311⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z1986,Z3460,(R Z5855 u112 112)⟩,⟨(R Z747 u16 16),(R u109 Z2325 109),Z3878,(R (R (R Z7796 u30 30) u64 64) u128 128)⟩,⟨Z1122,(R u113 Z2708 113),(R Z5073 u78 78),Z1122⟩,⟨(R (R u29 Z1487 29) u30 30),Z2994,(R (R Z5298 u79 79) u112 112),(R (R u29 Z1487 29) u30 30)⟩⟩,⟨⟨Z247,Z2043,Z3581,(R (R Z6628 u64 64) u128 128)⟩,⟨Z931,(R u45 (R u43 Z2394 43) 45),(R (R Z4172 u78 78) u112 112),Z931⟩,⟨Z1146,Z2780,(R (R Z5122 u78 78) u112 112),Z1146⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z3078 u64 64),Z5401,(R u29 (R u23 Z1586 23) 29)⟩⟩,⟨⟨(R u23 Z320 23),(R u109 (R u107 Z2140 107) 109),Z3680,(R (R Z7128 u30 30) u92 92)⟩,⟨Z1002,(R u113 Z2517 113),(R Z4560 u96 96),Z1002⟩,⟨Z1201,(R Z2839 u87 87),(R (R Z5173 u78 78) u112 112),Z1201⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3158,Z5498,(R u113 (R u65 Z1723 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1782,(R Z3205 u128 128),(R (R Z5612 u96 96) u112 112)⟩,⟨(R u72 Z383 72),(R Z2202 u108 108),Z3713,(R Z7458 u30 30)⟩,⟨Z1008,(R u49 Z2529 49),(R (R Z4572 u96 96) u112 112),Z1008⟩,⟨(R u56 (R u23 Z1210 23) 56),(R u56 Z2847 56),(R Z5182 u78 78),(R u56 (R u23 Z1210 23) 56)⟩⟩,⟨⟨(R u65 Z67 65),(R u109 Z1918 109),Z3357,(R (R Z5782 u96 96) u112 112)⟩,⟨(R u43 Z525 43),(R u45 Z2301 45),Z3854,(R Z7702 u30 30)⟩,⟨Z1095,(R u113 Z2616 113),Z4728,Z1095⟩,⟨Z1340,Z2962,(R (R Z5269 u79 79) u96 96),Z1340⟩⟩,⟨⟨Z194,Z1993,Z3489,(R Z5868 u112 112)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2333 45),Z3883,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1128,(R u113 Z2725 113),(R (R Z5092 u78 78) u96 96),Z1128⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R u107 Z3033 107),(R (R Z5305 u79 79) u112 112),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩⟩,⟨⟨(R Z270 u8 8),Z2051,Z3614,(R (R (R (R Z6855 u30 30) u64 64) u68 68) u128 128)⟩,⟨(R u91 Z970 91),(R (R Z2458 u16 16) u64 64),(R Z4186 u78 78),(R u91 Z970 91)⟩,⟨(R u23 Z1154 23),Z2785,(R (R Z5150 u78 78) u96 96),(R u23 Z1154 23)⟩,⟨Z1630,Z3105,Z5440,Z1630⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u107 (R u100 Z1819 100) 107),(R Z3235 u64 64),(R Z5762 u96 96)⟩,⟨(R u72 Z395 72),(R u43 Z2218 43),Z3756,(R Z7536 u30 30)⟩,⟨Z1022,(R u113 Z2549 113),(R Z4584 u96 96),Z1022⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R u56 Z2856 56),(R Z5190 u78 78),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z71 65),Z1943,Z3378,(R Z5818 u112 112)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2313 109),Z3861,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128)⟩,⟨Z1102,(R u100 Z2662 100),(R (R (R Z5063 u78 78) u79 79) u96 96),Z1102⟩,⟨(R (R u91 (R Z1409 u75 75) 91) u92 92),Z2978,(R (R Z5274 u79 79) u96 96),(R (R u91 (R Z1409 u75 75) 91) u92 92)⟩⟩,⟨⟨(R u65 Z225 65),Z2006,Z3498,Z6332⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2338 45),(R (R Z4150 u78 78) u96 96),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1135,Z2759,(R (R Z5097 u78 78) u112 112),Z1135⟩,⟨Z1572,(R u107 (R u91 Z3044 91) 107),(R Z5322 u112 112),Z1572⟩⟩,⟨⟨(R u72 Z277 72),(R u100 Z2076 100),Z3619,(R Z6973 u30 30)⟩,⟨Z992,(R u113 Z2506 113),(R (R Z4234 u79 79) u112 112),Z992⟩,⟨(R u23 Z1160 23),(R u56 (R u23 Z2796 23) 56),(R (R Z5155 u78 78) u96 96),(R u23 Z1160 23)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R u45 (R u29 Z3124 29) 45),(R Z5467 u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z1875 100),Z3252,(R (R Z5769 u96 96) u112 112)⟩,⟨(R u74 (R u65 Z440 65) 74),(R u107 Z2233 107),Z3761,(R Z7602 u30 30)⟩,⟨(R (R Z1041 u68 68) u92 92),(R u113 Z2555 113),Z4664,(R (R Z1041 u68 68) u92 92)⟩,⟨(R Z1305 u93 93),(R (R u56 Z2866 56) u64 64),(R Z5206 u79 79),(R Z1305 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),Z1981,Z3454,(R Z5845 u112 112)⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R u109 Z2320 109),Z3873,(R (R (R Z7790 u30 30) u64 64) u128 128)⟩,⟨Z1111,(R u100 Z2674 100),(R (R Z5070 u78 78) u79 79),Z1111⟩,⟨Z1428,Z2985,(R (R Z5287 u79 79) u112 112),Z1428⟩⟩,⟨⟨(R u65 Z232 65),Z2021,Z3553,(R Z6552 u92 92)⟩,⟨Z907,(R u109 Z2363 109),(R (R Z4169 u78 78) u112 112),Z907⟩,⟨Z1142,Z2777,(R (R Z5117 u78 78) u96 96),Z1142⟩,⟨(R u23 Z1580 23),(R Z3074 u64 64),(R (R Z5377 u96 96) u112 112),(R u23 Z1580 23)⟩⟩,⟨⟨(R Z298 u78 78),(R u45 (R u43 Z2103 43) 45),Z3639,(R Z7098 u30 30)⟩,⟨Z999,(R u113 Z2513 113),(R Z4330 u96 96),Z999⟩,⟨(R u23 Z1167 23),(R Z2834 u120 120),(R (R Z5167 u78 78) u112 112),(R u23 Z1167 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R u109 Z3139 109),(R Z5472 u96 96),(R u49 (R u1 Z1697 1) 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u100 (R Z1889 u68 68) 100) u108 108),Z3325,(R Z5777 u96 96)⟩,⟨(R u76 (R u74 Z499 74) 76),(R u43 Z2245 43),Z3813,(R (R (R Z7651 u64 64) u92 92) u128 128)⟩,⟨(R (R Z1090 u87 87) u93 93),(R u113 Z2602 113),(R Z4700 u112 112),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1316,Z2946,(R Z5220 u79 79),Z1316⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1988,Z3462,(R Z5856 u112 112)⟩,⟨(R Z748 u16 16),(R u109 Z2328 109),Z3879,(R Z748 u16 16)⟩,⟨Z1123,(R u113 Z2714 113),(R Z5082 u78 78),Z1123⟩,⟨(R (R u29 Z1488 29) u30 30),Z2999,(R Z5300 u79 79),(R (R u29 Z1488 29) u30 30)⟩⟩,⟨⟨Z266,Z2044,Z3589,(R (R Z6652 u64 64) u128 128)⟩,⟨Z932,(R u45 (R u43 Z2395 43) 45),(R Z4178 u78 78),Z932⟩,⟨Z1147,(R Z2781 u120 120),(R Z5124 u78 78),Z1147⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R (R Z3101 u92 92) u108 108) u128 128),Z5402,(R u29 (R u23 Z1587 23) 29)⟩⟩,⟨⟨(R u72 Z330 72),(R u109 (R u107 Z2141 107) 109),Z3684,(R Z7142 u30 30)⟩,⟨Z1003,(R u113 Z2521 113),(R Z4564 u96 96),Z1003⟩,⟨(R u23 Z1203 23),(R u56 Z2841 56),(R Z5177 u78 78),(R u23 Z1203 23)⟩,⟨Z1731,(R (R Z3181 u30 30) u64 64),(R Z5500 u112 112),Z1731⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1784,(R Z3207 u128 128),(R Z5614 u96 96)⟩,⟨(R u80 (R u72 Z387 72) 80),(R u43 Z2210 43),Z3715,(R (R (R Z7460 u30 30) u64 64) u128 128)⟩,⟨Z1009,(R u49 Z2530 49),(R Z4578 u96 96),Z1009⟩,⟨(R u56 Z1216 56),(R u56 Z2850 56),(R (R Z5184 u78 78) u112 112),(R u56 Z1216 56)⟩⟩,⟨⟨(R u65 Z68 65),(R u109 Z1924 109),Z3359,(R Z5786 u96 96)⟩,⟨(R u43 Z530 43),(R u45 Z2310 45),Z3858,(R (R (R Z7704 u30 30) u64 64) u128 128)⟩,⟨Z1096,(R u113 Z2617 113),(R (R Z5057 u78 78) u79 79),Z1096⟩,⟨(R u74 Z1343 74),Z2965,(R (R Z5270 u79 79) u96 96),(R u74 Z1343 74)⟩⟩,⟨⟨(R u1 Z195 1),Z1994,Z3491,(R (R Z6100 u64 64) u128 128)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2335 45),Z3885,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1131,(R u113 Z2726 113),(R Z5094 u78 78),Z1131⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R u107 (R u91 Z3035 91) 107),(R (R Z5306 u79 79) u112 112),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩⟩,⟨⟨Z272,(R u56 Z2052 56),Z3615,(R (R (R Z6873 u64 64) u68 68) u128 128)⟩,⟨(R u91 Z971 91),(R (R Z2459 u16 16) u64 64),(R Z4188 u78 78),(R u91 Z971 91)⟩,⟨(R u23 Z1155 23),(R Z2786 u120 120),(R (R Z5151 u78 78) u96 96),(R u23 Z1155 23)⟩,⟨(R (R Z1646 u16 16) u30 30),(R u45 Z3108 45),Z5442,(R (R Z1646 u16 16) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u107 Z1828 107),(R Z3236 u64 64),(R (R Z5763 u96 96) u112 112)⟩,⟨(R u80 (R u72 Z399 72) 80),(R u43 Z2221 43),Z3758,(R (R (R Z7538 u30 30) u64 64) u128 128)⟩,⟨Z1028,(R u113 Z2551 113),(R Z4588 u96 96),Z1028⟩,⟨Z1254,(R u56 Z2859 56),(R Z5192 u78 78),Z1254⟩⟩,⟨⟨Z88,Z1956,Z3380,(R Z5823 u112 112)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2315 109),Z3863,(R (R (R Z7775 u30 30) u64 64) u128 128)⟩,⟨Z1105,(R u100 Z2664 100),(R (R Z5065 u78 78) u79 79),Z1105⟩,⟨(R (R u91 (R Z1410 u75 75) 91) u92 92),Z2979,(R (R Z5275 u79 79) u96 96),(R (R u91 (R Z1410 u75 75) 91) u92 92)⟩⟩,⟨⟨(R u65 Z226 65),Z2017,Z3528,(R (R Z6448 u64 64) u128 128)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2339 45),(R (R Z4152 u78 78) u96 96),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1136,Z2768,(R Z5099 u78 78),Z1136⟩,⟨(R u29 (R u23 Z1574 23) 29),(R u107 (R u91 Z3045 91) 107),Z5324,(R u29 (R u23 Z1574 23) 29)⟩⟩,⟨⟨(R u72 Z285 72),(R u72 Z2079 72),Z3620,(R (R (R Z7008 u30 30) u64 64) u128 128)⟩,⟨Z994,(R u113 Z2507 113),(R (R Z4236 u79 79) u112 112),Z994⟩,⟨(R u23 Z1161 23),(R u56 (R u23 Z2797 23) 56),(R (R Z5156 u78 78) u96 96),(R u23 Z1161 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R u45 (R u29 Z3125 29) 45),(R (R Z5468 u96 96) u112 112),(R (R Z1650 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u100 (R Z1885 u68 68) 100) u108 108),Z3255,(R Z5772 u96 96)⟩,⟨(R u65 Z449 65),(R u107 Z2238 107),Z3762,(R (R (R Z7604 u30 30) u64 64) u128 128)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R u113 Z2556 113),Z4672,(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1307,(R u49 Z2902 49),(R (R Z5212 u79 79) u96 96),Z1307⟩⟩,⟨⟨(R u65 Z130 65),Z1982,Z3456,(R Z5846 u112 112)⟩,⟨(R (R Z695 u16 16) u30 30),(R u109 Z2322 109),Z3874,(R (R (R Z7793 u30 30) u64 64) u128 128)⟩,⟨Z1114,(R Z2676 u120 120),(R (R Z5071 u78 78) u79 79),Z1114⟩,⟨Z1431,Z2987,(R Z5292 u79 79),Z1431⟩⟩,⟨⟨(R u65 Z237 65),Z2032,Z3560,(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨Z920,(R u45 (R u43 Z2383 43) 45),(R (R Z4170 u78 78) u112 112),Z920⟩,⟨Z1143,Z2778,(R Z5119 u78 78),Z1143⟩,⟨(R u23 Z1581 23),(R Z3075 u64 64),(R Z5381 u96 96),(R u23 Z1581 23)⟩⟩,⟨⟨Z300,(R u109 (R u107 Z2129 107) 109),Z3641,(R Z7109 u30 30)⟩,⟨Z1000,(R u113 Z2515 113),(R Z4332 u96 96),Z1000⟩,⟨(R u23 Z1170 23),(R (R Z2835 u87 87) u120 120),(R Z5171 u78 78),(R u23 Z1170 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u109 Z3143 109),(R Z5494 u112 112),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1890,Z3351,(R Z5778 u96 96)⟩,⟨(R u76 (R u74 Z500 74) 76),(R u43 Z2248 43),Z3829,(R Z7657 u30 30)⟩,⟨(R Z1091 u87 87),(R u113 Z2603 113),(R Z4704 u112 112),(R Z1091 u87 87)⟩,⟨Z1322,Z2958,(R (R Z5237 u79 79) u96 96),Z1322⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1990,Z3464,Z5861⟩,⟨(R Z749 u16 16),(R u45 Z2330 45),Z3880,(R Z749 u16 16)⟩,⟨Z1124,(R u113 Z2718 113),(R (R Z5083 u78 78) u112 112),Z1124⟩,⟨(R (R u29 Z1489 29) u30 30),(R u43 Z3005 43),(R Z5301 u79 79),(R (R u29 Z1489 29) u30 30)⟩⟩,⟨⟨Z267,Z2046,Z3591,(R (R Z6700 u64 64) u128 128)⟩,⟨Z933,(R u109 (R u107 Z2419 107) 109),(R Z4180 u78 78),Z933⟩,⟨(R u23 Z1149 23),(R Z2782 u120 120),(R Z5125 u78 78),(R u23 Z1149 23)⟩,⟨(R u29 Z1588 29),(R (R Z3102 u92 92) u108 108),(R Z5411 u112 112),(R u29 Z1588 29)⟩⟩,⟨⟨(R u72 Z333 72),(R Z2177 u10 10),Z3688,(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨Z1004,(R u49 Z2525 49),(R Z4566 u96 96),Z1004⟩,⟨(R u56 (R u23 Z1205 23) 56),(R u56 Z2843 56),(R (R Z5178 u78 78) u112 112),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R Z1754 u36 36),(R (R Z3182 u30 30) u64 64),(R Z5501 u112 112),(R Z1754 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 (R u100 Z1815 100) 107),(R Z3208 u128 128),(R Z5615 u96 96)⟩,⟨(R u80 (R u72 Z388 72) 80),(R u43 Z2213 43),Z3733,(R Z7492 u30 30)⟩,⟨Z1016,(R u49 Z2531 49),(R Z4580 u96 96),Z1016⟩,⟨(R u56 Z1219 56),(R u56 Z2852 56),(R (R Z5185 u78 78) u112 112),(R u56 Z1219 56)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u109 Z1925 109),Z3373,(R Z5787 u96 96)⟩,⟨Z618,(R u45 Z2311 45),Z3859,(R (R Z7733 u30 30) u92 92)⟩,⟨Z1098,Z2628,(R (R Z5058 u78 78) u79 79),Z1098⟩,⟨(R u74 Z1352 74),Z2973,(R (R Z5271 u79 79) u96 96),(R u74 Z1352 74)⟩⟩,⟨⟨(R u1 Z200 1),Z1995,Z3495,Z6304⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2336 45),Z3886,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1133,(R u56 Z2748 56),(R Z5095 u78 78),Z1133⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R u107 Z3037 107),(R Z5311 u79 79),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩⟩,⟨⟨(R Z273 u8 8),(R u56 Z2057 56),Z3616,(R Z6937 u30 30)⟩,⟨(R Z985 u87 87),(R (R Z2460 u16 16) u64 64),(R (R Z4214 u79 79) u96 96),(R Z985 u87 87)⟩,⟨(R u23 Z1156 23),Z2787,(R (R (R Z5152 u78 78) u96 96) u112 112),(R u23 Z1156 23)⟩,⟨(R (R Z1647 u30 30) u64 64),(R u45 (R u29 Z3115 29) 45),(R Z5465 u96 96),(R (R Z1647 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u100 Z1866 100),Z3248,(R Z5767 u96 96)⟩,⟨(R u72 (R Z402 u68 68) 72),(R u43 Z2223 43),Z3759,(R Z7569 u30 30)⟩,⟨(R (R Z1036 u68 68) u92 92),(R u113 Z2552 113),(R Z4632 u112 112),(R (R Z1036 u68 68) u92 92)⟩,⟨(R Z1278 u27 27),(R (R u56 Z2861 56) u64 64),(R (R Z5198 u79 79) u96 96),(R Z1278 u27 27)⟩⟩,⟨⟨(R u1 Z89 1),Z1959,Z3451,(R Z5838 u112 112)⟩,⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R u109 Z2316 109),Z3866,(R (R (R Z7781 u30 30) u64 64) u128 128)⟩,⟨Z1107,(R u100 Z2668 100),(R (R Z5067 u78 78) u79 79),Z1107⟩,⟨Z1424,Z2983,(R (R Z5276 u79 79) u96 96),Z1424⟩⟩,⟨⟨(R u65 Z227 65),Z2018,Z3536,(R Z6456 u92 92)⟩,⟨Z904,(R u109 Z2360 109),(R Z4164 u78 78),Z904⟩,⟨Z1137,Z2769,(R Z5100 u78 78),Z1137⟩,⟨(R u29 Z1575 29),Z3052,(R Z5374 u96 96),(R u29 Z1575 29)⟩⟩,⟨⟨(R u72 Z286 72),(R u100 (R u72 Z2082 72) 100),Z3633,(R Z7073 u30 30)⟩,⟨Z995,(R u113 Z2511 113),(R Z4274 u96 96),Z995⟩,⟨(R u23 Z1162 23),Z2827,(R Z5165 u78 78),(R u23 Z1162 23)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R u109 Z3134 109),(R Z5470 u96 96),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u100 (R Z1887 u68 68) 100) u108 108),(R Z3258 u128 128),(R (R Z5774 u96 96) u112 112)⟩,⟨(R u76 (R u74 Z488 74) 76),(R (R u107 (R Z2241 u75 75) 107) u108 108),Z3763,(R Z7634 u30 30)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R u113 Z2557 113),(R Z4674 u112 112),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1309,(R u113 Z2928 113),(R Z5216 u79 79),Z1309⟩⟩,⟨⟨(R (R Z139 u68 68) u75 75),Z1985,Z3458,(R Z5854 u112 112)⟩,⟨(R Z746 u16 16),(R u109 Z2323 109),Z3875,(R (R (R Z7795 u30 30) u64 64) u128 128)⟩,⟨(R Z1119 u30 30),(R u49 Z2688 49),(R (R Z5072 u78 78) u79 79),(R Z1119 u30 30)⟩,⟨(R (R Z1437 u12 12) u27 27),Z2989,(R Z5295 u79 79),(R (R Z1437 u12 12) u27 27)⟩⟩,⟨⟨(R u65 Z239 65),Z2041,Z3570,(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨Z922,(R u45 (R u43 Z2393 43) 45),(R (R Z4171 u78 78) u112 112),Z922⟩,⟨Z1145,Z2779,(R Z5121 u78 78),Z1145⟩,⟨Z1582,(R Z3077 u64 64),(R Z5398 u112 112),Z1582⟩⟩,⟨⟨(R u23 Z314 23),(R u109 (R u107 Z2139 107) 109),Z3668,(R Z7119 u30 30)⟩,⟨Z1001,(R u113 Z2516 113),(R Z4430 u96 96),Z1001⟩,⟨(R u23 Z1172 23),(R (R Z2836 u87 87) u120 120),(R Z5172 u78 78),(R u23 Z1172 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R u109 Z3145 109),Z5496,(R u113 (R u65 Z1720 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z1892 45),Z3352,(R (R Z5780 u96 96) u112 112)⟩,⟨(R u76 (R u74 Z501 74) 76),(R u45 Z2299 45),Z3830,(R Z7658 u30 30)⟩,⟨(R Z1093 u93 93),(R u113 Z2605 113),(R Z4706 u112 112),(R Z1093 u93 93)⟩,⟨(R (R Z1330 u10 10) u30 30),Z2959,(R (R Z5242 u79 79) u112 112),(R (R Z1330 u10 10) u30 30)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z1991,Z3465,Z5862⟩,⟨Z750,(R u45 Z2331 45),Z3881,Z750⟩,⟨Z1125,(R u113 Z2719 113),(R Z5085 u78 78),Z1125⟩,⟨(R (R u29 Z1490 29) u30 30),(R u107 Z3028 107),(R Z5302 u79 79),(R (R u29 Z1490 29) u30 30)⟩⟩,⟨⟨(R Z268 u8 8),Z2047,Z3595,(R (R Z6705 u64 64) u128 128)⟩,⟨Z936,(R u109 (R u107 Z2420 107) 109),(R Z4182 u78 78),Z936⟩,⟨(R u23 Z1151 23),(R Z2783 u120 120),(R Z5126 u78 78),(R u23 Z1151 23)⟩,⟨(R u23 Z1592 23),(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z5433 u96 96),(R u23 Z1592 23)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z2178 u10 10),Z3708,(R Z7414 u30 30)⟩,⟨Z1005,(R u49 Z2526 49),(R Z4568 u96 96),Z1005⟩,⟨(R u23 Z1206 23),(R u56 Z2844 56),(R Z5180 u78 78),(R u23 Z1206 23)⟩,⟨(R u100 Z1768 100),Z3202,(R Z5502 u112 112),(R u100 Z1768 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13211 ok13211)
