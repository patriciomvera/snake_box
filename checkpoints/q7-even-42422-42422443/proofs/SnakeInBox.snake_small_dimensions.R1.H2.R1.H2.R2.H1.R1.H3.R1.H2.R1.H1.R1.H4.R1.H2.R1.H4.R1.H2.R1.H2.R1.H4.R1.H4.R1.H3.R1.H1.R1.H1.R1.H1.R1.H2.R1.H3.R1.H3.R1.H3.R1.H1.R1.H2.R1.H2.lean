import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s35749 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3383707) (lf 8707854084876131860516) (lf 155655)) (node (lf 15503532199) (lf 116561655914580) (lf 15503532199) (lf 15503532199)) (node (lf 954873085387358340) (lf 1008916280579457088) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500755045) (lf 81372987424776) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171595) (lf 3457393) (lf 114362497499206) (lf 1171595)) (node (lf 12819226767) (lf 1144052853146370172) (lf 12819226767) (lf 12819226767)) (node (lf 16040845519) (lf 1152996279987888136) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696983726) (lf 8781650052977196253192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893331) (lf 954848892238331932) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361316282518) (lf 774704905331245084) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255152219) (lf 891802890870874148) (lf 8255152219) (lf 8255152219)) (node (lf 2023543) (lf 8560289127390813863950) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 963864887586111532) (lf 2080595991) (lf 2080595991)) (node (lf 139101174472891) (lf 8265006128515753967656) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371950412022486253726) (lf 13959299123) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104127525053) (lf 8560136011600552755226) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335435) (lf 3359023) (lf 8781541995173441486908) (lf 1335435)) (node (lf 10920940896786378440712) (lf 116561319592020) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128106595147973) (lf 123158724903008) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129196200) (lf 7674584199774221926408) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1712271) (lf 3391869) (lf 8560289158177139441734) (lf 1712271)) (node (lf 1466419) (lf 8264852997332330070040) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 16577052686) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 9445399576558056931342) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84122707067016) (lf 1144021518205829148) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526425) (lf 8264979100320919928860) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 12617932860) (lf 16846119067) (lf 16846119067)) (node (lf 141303956185273) (lf 90169885884436) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122608365592719) (lf 878300895061114926) (lf 122608365592719) (lf 122608365592719)) (node (lf 7084401006900703232156) (lf 8264952087519248678956) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123709958095056) (lf 16577691740) (lf 123709958095056) (lf 123709958095056)) (node (lf 141304358887615) (lf 8117504225823265783834) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 7674737355146901635140) (lf 2617319431)) (node (lf 3959808035) (lf 123152819290179) (lf 3959808035) (lf 3959808035)) (node (lf 876623) (lf 136347495825508) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 107761266884616) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 837753102903230488) (lf 8560289163674697580624) (lf 1220629)) (node (lf 103916265447589) (lf 900822190256504856) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879364) (lf 12013699092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007267) (lf 8117414147233648443406) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 107212987826206) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 1117002669220626460) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053766813) (lf 13154803780) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816747) (lf 8781532965983954173972) (lf 17114816747) (lf 17114816747))) (node (node (lf 35186385584152) (lf 107214464122932) (lf 35186385584152) (lf 35186385584152)) (node (lf 12953575599) (lf 1008900881242652716) (lf 12953575599) (lf 12953575599)) (node (lf 55531981545509) (lf 999920069864292403) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023808577) (lf 8781695098869074690074) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 21991843241990) (lf 3473751) (lf 129755526299716) (lf 21991843241990)) (node (lf 7315365933) (lf 139647305891940) (lf 7315365933) (lf 7315365933)) (node (lf 6376005711) (lf 1112479277041090568) (lf 6376005711) (lf 6376005711)) (node (lf 16913375404) (lf 8560226073697495678984) (lf 16913375404) (lf 16913375404))) (node (node (lf 99516071190661) (lf 711654512359882780) (lf 140753058660456) (lf 99516071190661)) (node (lf 417831) (lf 6862945485923151052828) (lf 417831) (lf 417831)) (node (lf 1098999269653250196) (lf 12013748250) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131109) (lf 8560181040999756775438) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241361941) (lf 107213658816552) (lf 6241361941) (lf 6241361941)) (node (lf 35738221977645) (lf 1144000075715706908) (lf 35738221977645) (lf 35738221977645)) (node (lf 52232909938719) (lf 13288128563) (lf 52232909938719) (lf 52232909938719)) (node (lf 114852675792889672658288700) (lf 140747421515796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528894308389) (lf 954870336271843392) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559225) (lf 900825490670485556) (lf 12953559225) (lf 12953559225)) (node (lf 61029808136231) (lf 5460875831733246869512) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002337) (lf 108862657576996) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548883) (lf 3490067) (lf 8781713118765142343716) (lf 548883)) (node (lf 15503581351) (lf 13423370340) (lf 15503581351) (lf 15503581351)) (node (lf 459414446226858050) (lf 1008911877164236864) (lf 459414446226858050) (lf 459414446226858050)) (node (lf 66527500754985) (lf 7305604282303086018568) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 43433863536647) (lf 3391859) (lf 8707800060372300988486) (lf 43433863536647)) (node (lf 131404458745999) (lf 6420169582758764707864) (lf 131404458745999) (lf 131404458745999)) (node (lf 61579094270030) (lf 806225706689396750) (lf 61579094270030) (lf 61579094270030)) (node (lf 9372022478413690945710) (lf 9445777875628221857800) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546515) (lf 1008913529384468508) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 900815593455075356) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 1112503468176310308) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 9445777878926756741134) (lf 974935) (lf 974935))) (node (node (lf 2080563215) (lf 94567328940076) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021037) (lf 109962437984296) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338141) (lf 990906273405468723) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513899808129212) (lf 107762474844186) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597603) (lf 3375413) (lf 122058407919676) (lf 1597603)) (node (lf 128104447402149) (lf 1135023667417153620) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 136352864600164) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742819) (lf 8560027915313891016712) (lf 7315742819) (lf 7315742819))) (node (node (lf 1543675923) (lf 3383707) (lf 8781713137456840015942) (lf 1543675923)) (node (lf 417811) (lf 756688307798474776) (lf 417811) (lf 417811)) (node (lf 14698586323) (lf 1044913186862333966) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 84671925010446) (lf 1007733) (lf 1007733))) (node (node (lf 1269787) (lf 783713205909569566) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9371783744745506291740) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605909) (lf 999902483382517820) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521933496) (lf 7305757411287486660628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 999903581552459918) (lf 107214061469742) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298010295745849426076) (lf 8264979109117012951084) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752589652176) (lf 15570722920) (lf 140752589652176) (lf 140752589652176)) (node (lf 9445881521099734106334) (lf 8781587012478017601562) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 8707755023276515573828) (lf 4764852231)) (node (lf 58278008963116) (lf 1135030264486920288) (lf 58278008963116) (lf 58278008963116)) (node (lf 1695939) (lf 1144052852273938544) (lf 1695939) (lf 1695939)) (node (lf 68727060930661) (lf 8707745983091911983112) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46732801155093) (lf 109964250251288) (lf 9445795929609149972560) (lf 46732801155093)) (node (lf 103915996881045) (lf 1135017067461705752) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785989) (lf 1044933529773604884) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 7305793436785970806798) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 1144021518340046878) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 963856089681149980) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053717661) (lf 1112510067393658948) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 114359142055956) (lf 16846119099) (lf 16846119099))) (node (node (lf 1335331) (lf 1144021519816441908) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 1144008871808729132) (lf 12819325087) (lf 12819325087)) (node (lf 64328477483077) (lf 1153042459476590643) (lf 64328477483077) (lf 64328477483077)) (node (lf 70926889590897) (lf 103365099356196) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10268778631) (lf 3490139) (lf 8560280149878373056580) (lf 10268778631)) (node (lf 130304812884133) (lf 1135033563021803622) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731143) (lf 936823494652878856) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 122054918258696) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822122132367603810436) (lf 774704902311346204) (lf 8560289170271767347292) (lf 7822122132367603810436)) (node (lf 1515687) (lf 756690506821730332) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 999883785980239898) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 8191291195521168441358) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093878293) (lf 1135014319756378152) (lf 4093878293) (lf 4093878293)) (node (lf 33538661785629) (lf 8264916051025648255006) (lf 33538661785629) (lf 33538661785629)) (node (lf 4649011904371877330974) (lf 990900781685899334) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 139105067180253) (lf 8707863083279293595668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 450388552992464930) (lf 1008913531800387648) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 1597507) (lf 9371810779537410097204) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 7674485120582419595272) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358772929) (lf 8117504231320823922724) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 8117450201319434911804) (lf 1204357)) (node (lf 22542605918217) (lf 13423370352) (lf 22542605918217) (lf 22542605918217)) (node (lf 3763523143490421145606) (lf 1116998268758130752) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 66528037642281) (lf 8191047997842755108872) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42884040613894) (lf 3539315) (lf 122059079008326) (lf 42884040613894)) (node (lf 1433773) (lf 900805697581842456) (lf 1433773) (lf 1433773)) (node (lf 7516979281) (lf 882803942785318926) (lf 7516979281) (lf 7516979281)) (node (lf 70926084202601) (lf 6051198666989325418510) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1677910025) (lf 1035935127148740636) (lf 1677910025) (lf 1677910025)) (node (lf 8120705081) (lf 900818891990007836) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 990882084149420068) (lf 14967087323) (lf 14967087323)) (node (lf 2023639) (lf 7305604288900155785236) (lf 2023639) (lf 2023639))) (node (node (lf 52228882915343) (lf 94565516730412) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 1116985074618499112) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 1044949470746050640) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023726687) (lf 8707745992987516633114) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13221568645) (lf 3506485) (lf 140750105870396) (lf 13221568645)) (node (lf 15637749925) (lf 117660831219798) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035209) (lf 139651399532656) (lf 128107132035209) (lf 128107132035209)) (node (lf 876643) (lf 103363220307976) (lf 876643) (lf 876643))) (node (node (lf 5570256915) (lf 3539327) (lf 127557308317776) (lf 5570256915)) (node (lf 1466515) (lf 900814493674995736) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 1153057303823384590) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007715) (lf 90169483231246) (lf 1007715) (lf 1007715))) (node (node (lf 261225272941174802) (lf 109961767116830) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 4094124059) (lf 864776897878818844) (lf 4094124059) (lf 4094124059)) (node (lf 68725718556701) (lf 1062952874139287612) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 8707709960891962720276) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362330141) (lf 1135014320159031342) (lf 4362330141) (lf 4362330141)) (node (lf 4362592303) (lf 9298023798844391161900) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 15839158380) (lf 15772475619) (lf 15772475619)) (node (lf 9408965512754617893054) (lf 127553684439066) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 8117504248913009967172) (lf 10134610055)) (node (lf 4094009381) (lf 126453166162020) (lf 4094009381) (lf 4094009381)) (node (lf 1794243) (lf 135803645329459) (lf 1794243) (lf 1794243)) (node (lf 504463088763568172) (lf 108860778528776) (lf 504463088763568172) (lf 504463088763568172))) (node (node (lf 378330957880664082) (lf 83572212662296) (lf 130856648556636) (lf 378330957880664082)) (node (lf 6936804533563976614036) (lf 6198817663272125448220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 738675004706947098) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056403) (lf 8191237152325639897102) (lf 2056403) (lf 2056403))) (node (node (lf 6241361947) (lf 878300894658461736) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026781) (lf 9150593952646429409308) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703452) (lf 1062957276212330564) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727731888189) (lf 8707800032884510294036) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 11208532131) (lf 954870335869190202) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 1008916279371497518) (lf 17114325151) (lf 17114325151)) (node (lf 64328745918501) (lf 1112516666208354398) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889525313) (lf 7305793448880598712356) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11342520453) (lf 3457381) (lf 8707863109667572662340) (lf 11342520453)) (node (lf 7449468967) (lf 138547794247792) (lf 7449468967) (lf 7449468967)) (node (lf 7449731087) (lf 9127780360) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324327) (lf 140746616209416) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7822230220957885309060) (lf 810733704162213916) (lf 9445804944504986124382) (lf 7822230220957885309060)) (node (lf 1466535) (lf 6641602571436743295004) (lf 1466535) (lf 1466535)) (node (lf 122609976533143) (lf 1112516661644951578) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 122055320911886) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572230805) (lf 878300894926897196) (lf 121506572230805) (lf 121506572230805)) (node (lf 2361457992901419434012) (lf 8265006123018195828766) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 140202833862815) (lf 1044943972181000243) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719069) (lf 9445804903823055896596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 774711505958748292) (lf 105562445316160) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630403) (lf 1116991671688364084) (lf 1630403) (lf 1630403)) (node (lf 131407143297191) (lf 8559928836122088685576) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956119745) (lf 8781587017975575740452) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 9445615774628938547260) (lf 1204359)) (node (lf 57728185999369) (lf 139651400097918) (lf 57728185999369) (lf 57728185999369)) (node (lf 7896134315035445444742) (lf 9372062987713613070400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835670185) (lf 9445426594857286320136) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13892837519) (lf 3449251) (lf 140750776959046) (lf 13892837519)) (node (lf 1417385) (lf 702645112269930520) (lf 1417385) (lf 1417385)) (node (lf 1728595) (lf 1112497969141694478) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 81373390077966) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330428896601853558792) (lf 1116999920441557020) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 9150395794262824747036) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 1071946878650048548) (lf 14967070931) (lf 14967070931)) (node (lf 13872496543863466164280) (lf 8707556838504631844884) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014032031887) (lf 1135001673426501676) (lf 105014032031887) (lf 105014032031887)) (node (lf 103915996946589) (lf 900815594528817196) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025212113) (lf 1071971072536854608) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457101795695841518534718) (lf 8560181047596826542106) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 882795696851320965) (lf 3424567) (lf 8707863105269526151228) (lf 882795696851320965)) (node (lf 15637749897) (lf 1144031966183538774) (lf 15637749897) (lf 15637749897)) (node (lf 1044945627757707400) (lf 9298276029010826690656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846266603) (lf 8707709954294892953608) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161191059) (lf 878287699444989976) (lf 8560280156475442823248) (lf 14161191059)) (node (lf 33538661720085) (lf 900815593186639896) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 891811142442729492) (lf 64327672045637) (lf 64327672045637)) (node (lf 679987) (lf 9445471634152094990350) (lf 679987) (lf 679987))) (node (node (lf 87421711769747) (lf 1008893187278503966) (lf 87421711769747) (lf 87421711769747)) (node (lf 8254873627) (lf 1008916278163537948) (lf 8254873627) (lf 8254873627)) (node (lf 558499136593887260) (lf 936856486645727300) (lf 558499136593887260) (lf 558499136593887260)) (node (lf 17114833147) (lf 8117450179329202356244) (lf 17114833147) (lf 17114833147))) (node (node (lf 6510092319) (lf 109964250480692) (lf 6510092319) (lf 6510092319)) (node (lf 4228243487) (lf 109962706419756) (lf 4228243487) (lf 4228243487)) (node (lf 57731139264581) (lf 15973376110) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023841377) (lf 8560280126788628873242) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 8781587035567761784900) (lf 13356032135)) (node (lf 7315365933) (lf 136348770959460) (lf 7315365933) (lf 7315365933)) (node (lf 1925259) (lf 806222407751811080) (lf 1925259) (lf 1925259)) (node (lf 16913375466) (lf 8781541966586139164680) (lf 16913375466) (lf 16913375466))) (node (node (lf 99516339626131) (lf 107212585173016) (lf 130856782774366) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 8264852999531353325596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 891797393312735258) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1728691) (lf 9445615749340171108366) (lf 1728691) (lf 1728691))) (node (node (lf 6241361947) (lf 954870334661230632) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860085) (lf 1116978477548732444) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034719) (lf 1153029268759904324) (lf 53332690034719) (lf 53332690034719)) (node (lf 68727329366077) (lf 122055723565076) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 55528088969251) (lf 107214866874426) (lf 55528088969251) (lf 55528088969251)) (node (lf 8657575993) (lf 8264979113515059462196) (lf 8657575993) (lf 8657575993)) (node (lf 107598678076773038304280612) (lf 1062977062656868403) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926620958785) (lf 8191237164420267802660) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13490135177) (lf 3457383) (lf 9445777908613570691140) (lf 13490135177)) (node (lf 61026049777679) (lf 1135043454868357240) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448463) (lf 1112516660436992008) (lf 14027448463) (lf 14027448463)) (node (lf 4649083970763082219598) (lf 8781641045777941495816) (lf 4649083970763082219598) (lf 4649083970763082219598))) (node (node (lf 5838675991) (lf 864776899690758172) (lf 5838675991) (lf 5838675991)) (node (lf 2023615) (lf 7822194192156302082076) (lf 2023615) (lf 2023615)) (node (lf 1108007568553853078) (lf 1153006175592538138) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 140747018862606) (lf 16980549845) (lf 16980549845))) (node (node (lf 120956816408724) (lf 878307491996762156) (lf 120956816408724) (lf 120956816408724)) (node (lf 4575080794194715181084) (lf 1144001175227334686) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 140202699579551) (lf 1071965574978715718) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224522429) (lf 8781388854094412939290) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3154452519) (lf 1135012668542779456) (lf 3154452519) (lf 3154452519)) (node (lf 54981219098690) (lf 9150449853951027707962) (lf 54981219098690) (lf 54981219098690)) (node (lf 9076870068535266164902) (lf 6936642379230459625480) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157564758855778496) (lf 127554355527716) (lf 1157564758855778496) (lf 1157564758855778496)))))) (node (node (node (node (node (lf 286727) (lf 3358995) (lf 9445732855025110859812) (lf 286727)) (node (lf 11745419427) (lf 117661167542358) (lf 11745419427) (lf 11745419427)) (node (lf 109964384813188) (lf 109964048498752) (lf 109964384813188) (lf 109964384813188)) (node (lf 57731273498665) (lf 8559955857719852957704) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1269899) (lf 3482023) (lf 8117504250012521594950) (lf 1269899)) (node (lf 16040583343) (lf 1144052856904466556) (lf 16040583343) (lf 16040583343)) (node (lf 14966972559) (lf 1153019920025387016) (lf 14966972559) (lf 14966972559)) (node (lf 1076488969238724782) (lf 9445732839631948070920) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671562903) (lf 954870333855924252) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 9150359765465805717532) (lf 1515577) (lf 1515577)) (node (lf 6241869851) (lf 936838887815667748) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 8707863079980758712334) (lf 991351) (lf 991351))) (node (node (lf 2080595983) (lf 1008900883859898412) (lf 2080595983) (lf 2080595983)) (node (lf 103916399665325) (lf 1008916278968844328) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 13960110160) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 8707709964190497603610) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597579) (lf 3408175) (lf 114361826410556) (lf 1597579)) (node (lf 10920940896786378424328) (lf 116561319690324) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 110514274869385) (lf 1135030264822464608) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355079848104) (lf 90169080578056) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1712265) (lf 3416479) (lf 8781650087062056714310) (lf 1712265)) (node (lf 434227) (lf 900812294651707416) (lf 434227) (lf 434227)) (node (lf 5839151123) (lf 990890333842407438) (lf 5839151123) (lf 5839151123)) (node (lf 13577380161132323209296) (lf 7231817309306648477710) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 101165338640532) (lf 878294296917508126) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711688377) (lf 837755300114546716) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 12617441340) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 8117306064141126238228) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 855771350710796430) (lf 109964250431534) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808194401697964) (lf 9150395803058917769260) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140752589668572) (lf 14899634270) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358756543) (lf 8191291202118238208026) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 108864805060676) (lf 4764803079)) (node (lf 7181131823) (lf 123158389456992) (lf 7181131823) (lf 7181131823)) (node (lf 745539) (lf 1117019159479058534) (lf 745539) (lf 745539)) (node (lf 62129722712165) (lf 8117450172732132589576) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 46730922074131) (lf 864774700667502616) (lf 8781650092559614853200) (lf 46730922074131)) (node (lf 103916265447573) (lf 8265006119719660945432) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879316) (lf 990873288056397844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007251) (lf 8560136005003482988558) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 1116999920575774750) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 1135017067730141212) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218709) (lf 13154312260) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 7674737328758622568468) (lf 17114816731) (lf 17114816731))) (node (node (lf 52778571628568) (lf 107214464221236) (lf 52778571628568) (lf 52778571628568)) (node (lf 12953575583) (lf 1008900882047959084) (lf 12953575583) (lf 12953575583)) (node (lf 64328745951333) (lf 999920075568562268) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023743073) (lf 8781713113267584204826) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1610686470) (lf 3490135) (lf 130855037943876) (lf 1610686470)) (node (lf 12684992677) (lf 139651063988324) (lf 12684992677) (lf 12684992677)) (node (lf 7449747535) (lf 882803942382665736) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 8707800026287440527368) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 756690508633669660) (lf 130857722298476) (lf 117110136316053)) (node (lf 93696104730989123072213014) (lf 900812294920142876) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 10335739930) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 9445624756539425865742) (lf 8121131093) (lf 8121131093))) (node (node (lf 499741) (lf 1035935127954047016) (lf 499741) (lf 499741)) (node (lf 35738221977629) (lf 9298275991627431346204) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 13289021510) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768237) (lf 8560280123490093989908) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528894341157) (lf 963877535526600768) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559293) (lf 8265006135112823734324) (lf 17248559293) (lf 17248559293)) (node (lf 108203214782563847118798886) (lf 5682236760618164142088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002305) (lf 8707755005684329529380) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 36286165565446) (lf 3522835) (lf 9445795905419894161444) (lf 36286165565446)) (node (lf 15503515783) (lf 126457260105830) (lf 15503515783) (lf 15503515783)) (node (lf 387352453672615942) (lf 9150593972437638709312) (lf 387352453672615942) (lf 387352453672615942)) (node (lf 66528037642341) (lf 7674539163777948139528) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43433863667727) (lf 3424627) (lf 8781587036667273412678) (lf 43433863667727)) (node (lf 1071961176664227982) (lf 6641530511643681980440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6443114574) (lf 1112470481350590478) (lf 6443114574) (lf 6443114574)) (node (lf 62129856946281) (lf 9445795890026731372552) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642899) (lf 85771235917852) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 8264925057125391384604) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 11006271524) (lf 6107586587) (lf 6107586587)) (node (lf 2040055) (lf 9445804900524521013262) (lf 2040055) (lf 2040055))) (node (node (lf 4228112399) (lf 107213927252012) (lf 4228112399) (lf 4228112399)) (node (lf 139100906021021) (lf 1117002670025932840) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329681) (lf 990906275217506384) (lf 70925010329681) (lf 70925010329681)) (node (lf 9335178535360133824700) (lf 8117450182627737239578) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 127555966140476) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1144030866671910996) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035269) (lf 126457259884646) (lf 128107132035269) (lf 128107132035269)) (node (lf 893035) (lf 9445471630853560107016) (lf 893035) (lf 893035))) (node (node (lf 1812111379) (lf 3441023) (lf 9445795924111591833670) (lf 1812111379)) (node (lf 1482931) (lf 9150341748868272947224) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 1071955127135223822) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 8191048001141289992206) (lf 958547) (lf 958547))) (node (node (lf 32437673631771) (lf 878300893987373086) (lf 32437673631771) (lf 32437673631771)) (node (lf 9150449853405299277976) (lf 900825489059872796) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057749) (lf 1044938475629772860) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186360) (lf 103364025614356) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 999903581552427150) (lf 1035935128356700206) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808193998979228) (lf 9150422824656682041388) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1859683) (lf 15570231400) (lf 1859683) (lf 1859683)) (node (lf 9445881521099734106302) (lf 9445669799132769419290) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 8781541999571487998020) (lf 4764917767)) (node (lf 58278008946722) (lf 1144037459983581280) (lf 58278008946722) (lf 58278008946722)) (node (lf 1794255) (lf 9372081032898448162936) (lf 1794255) (lf 1794255)) (node (lf 62129722662957) (lf 8781532959386884407304) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 122060555403356) (lf 46732801187861)) (node (lf 134702859460773) (lf 1008889886126374936) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330785941) (lf 1112516661242298388) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023635) (lf 7674728318260832927758) (lf 2023635) (lf 2023635))) (node (node (lf 1946378261) (lf 774711504212951080) (lf 1946378261) (lf 1946378261)) (node (lf 1548349) (lf 9371909845535072895004) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 999906881429028932) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9372081034554964132026) (lf 8117504222524730900500) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 303139) (lf 864793392365174842) (lf 303139) (lf 303139)) (node (lf 17114325179) (lf 900818893197967406) (lf 17114325179) (lf 17114325179)) (node (lf 64328477483045) (lf 1153042462899437660) (lf 64328477483045) (lf 64328477483045)) (node (lf 70926889590881) (lf 8560136017098110894116) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13490004103) (lf 3514795) (lf 8707854102468317904964) (lf 13490004103)) (node (lf 129754989961380) (lf 1144040762276560998) (lf 129754989961380) (lf 129754989961380)) (node (lf 5302181903) (lf 936823497270362120) (lf 5302181903) (lf 5302181903)) (node (lf 62129856897071) (lf 127552476479496) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230220957885309074) (lf 878296495806578716) (lf 9445732885811436437596) (lf 7822230220957885309074)) (node (lf 1515671) (lf 9150341751067296202780) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 999897533902471194) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 8560226076996030562318) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241361941) (lf 1144021519011135528) (lf 6241361941) (lf 6241361941)) (node (lf 68723570810925) (lf 9371720695450234617886) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195735) (lf 999907975236206643) (lf 123710025195735) (lf 123710025195735)) (node (lf 139105067180221) (lf 8781695095570539806740) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413531813) (lf 105562445217856) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 109963243290676) (lf 565315) (lf 565315)) (node (lf 131407277777063) (lf 78074452492296) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751841) (lf 8191291207615796346916) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 8560172059089269456956) (lf 1335429)) (node (lf 57727112241161) (lf 136352864755832) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 1135012667536048192) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 8559982879317617229832) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42884040736783) (lf 3375481) (lf 127556637229126) (lf 42884040736783)) (node (lf 1433769) (lf 7822122132363240767512) (lf 1433769) (lf 1433769)) (node (lf 15101206735) (lf 1112496869630050318) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913489) (lf 6936642382528994508814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677893641) (lf 85771236016156) (lf 1677893641) (lf 1677893641)) (node (lf 3825541145) (lf 8264952078723155656732) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 999897534573559844) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 7674539170375017906196) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572064459407374) (lf 107213927350316) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557073053) (lf 1035920280788975656) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510321745) (lf 1062963868517138483) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711704186634747966) (lf 8781532969282489057306) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 8560280145480326545468) (lf 11074183301)) (node (lf 101716168319113) (lf 117660831318102) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044949476249747652) (lf 1117015860944175200) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1007723) (lf 8117414143935113560072) (lf 1007723) (lf 1007723))) (node (node (lf 82814444134824463330082835) (lf 85771235647516) (lf 129756331606096) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 7822194189957278826520) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 806229005626982420) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 8117306060842591354894) (lf 1007699) (lf 1007699))) (node (node (lf 405340461017030674) (lf 109964250300446) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 8254890043) (lf 9150449837458353291292) (lf 8254890043) (lf 8254890043)) (node (lf 432396697558745116) (lf 1071960072789655603) (lf 432396697558745116) (lf 432396697558745116)) (node (lf 8389615675) (lf 7305793440084505690132) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509813789) (lf 1144021519413788718) (lf 6509813789) (lf 6509813789)) (node (lf 4362592287) (lf 1008916279237279788) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 15838666860) (lf 15504007331) (lf 15504007331)) (node (lf 2105473) (lf 129752707727386) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 8191291225207982391364) (lf 11208351879)) (node (lf 368677) (lf 126456924258404) (lf 368677) (lf 368677)) (node (lf 1925315) (lf 114361222750288) (lf 1925315) (lf 1925315)) (node (lf 558507933760831532) (lf 8117459179931387346952) (lf 558507933760831532) (lf 558507933760831532))) (node (node (lf 378330957880688661) (lf 107212585074712) (lf 140752253354076) (lf 378330957880688661)) (node (lf 9002857885867424759972) (lf 6346391615862070296604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206549) (lf 806234503587856410) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056371) (lf 8560172033800502018062) (lf 2056371) (lf 2056371))) (node (node (lf 1946378261) (lf 878304193193394216) (lf 1946378261) (lf 1946378261)) (node (lf 68723839311931) (lf 9298167905236374257692) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232471708) (lf 1112518863486812228) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889492573) (lf 8781587009179482718228) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15235063971) (lf 963877535123947578) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751483038) (lf 109962840637486) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930162274341) (lf 1062971569863491678) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889394241) (lf 7674728330355460833316) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13490004101) (lf 3359079) (lf 8781650085962545086532) (lf 13490004101)) (node (lf 4228243471) (lf 138551552344176) (lf 4228243471) (lf 4228243471)) (node (lf 14027448519) (lf 16577003528) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 8191345235418162102280) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1677910035) (lf 878300893853155356) (lf 8781713156148537688168) (lf 1677910035)) (node (lf 1466519) (lf 6862963500321660567580) (lf 1466519) (lf 1466519)) (node (lf 1108007568553951430) (lf 1062947928685772826) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 127552879132686) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730843) (lf 837764098019508268) (lf 121508719730843) (lf 121508719730843)) (node (lf 4575080794195117899820) (lf 9150449838557864919070) (lf 4575080794195117899820) (lf 4575080794195117899820)) (node (lf 140202699612375) (lf 1062958370958917683) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719037) (lf 7231862351899992031258) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 810740302977712260) (lf 107215269527616) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1728707) (lf 1144013269855240244) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394310) (lf 8781289765007005958152) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564759124410592) (lf 9445669804630327558180) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 108864268189756) (lf 1335431)) (node (lf 10920724715757726105608) (lf 963886881576763476) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8486430125394151096454) (lf 9372081002112122585152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093896) (lf 6936714436824497684488) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7600842271574514024582) (lf 3473785) (lf 8560280150977884684358) (lf 7600842271574514024582)) (node (lf 1581229) (lf 9150287705672744402968) (lf 1581229) (lf 1581229)) (node (lf 5839167571) (lf 9529876494) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186193) (lf 8117234003248553295886) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 84122774184073) (lf 1134992877333479452) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 9297969746852769595420) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 882808893070671932) (lf 16846151899) (lf 16846151899)) (node (lf 141303956283625) (lf 9445426601454356086804) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606218076303) (lf 1135014320024813612) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971885) (lf 8264925065921484406828) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490653) (lf 1112519963803762768) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985967) (lf 8781541976481743814682) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1105927) (lf 3506487) (lf 8707908141265799938108) (lf 1105927)) (node (lf 128105521160329) (lf 123154631262304) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044949476249747592) (lf 9372063005305799114848) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943843) (lf 8781496930589865377800) (lf 16040943843) (lf 16040943843))) (node (node (lf 10403111059) (lf 711652313336627224) (lf 8707854109065387671632) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 8264925054926368129048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 936830091722645524) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 7231970431693979353102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 1008913529518686238) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 109961632579612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 936856482619195460) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 8191237155624174780436) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362313753) (lf 954870335466537012) (lf 4362313753) (lf 4362313753)) (node (lf 8523341871) (lf 1135017068803883052) (lf 8523341871) (lf 8523341871)) (node (lf 57731139264549) (lf 15972884590) (lf 57731139264549) (lf 57731139264549)) (node (lf 70927023841345) (lf 8707854079378573721626) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 120959433146436) (lf 7305658333200028598407)) (node (lf 892973) (lf 136352529055844) (lf 892973) (lf 892973)) (node (lf 1053962173398139018) (lf 693629112828510216) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 15906717868) (lf 114358336749576) (lf 15906717868) (lf 15906717868))) (node (node (lf 117108525670547) (lf 1116999920173121560) (lf 140752387571806) (lf 117108525670547)) (node (lf 466995) (lf 9371657643955939688476) (lf 466995) (lf 466995)) (node (lf 1098999269653364884) (lf 891811142845382682) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056518695862450) (lf 7674737325460087685134) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569883) (lf 963877533915988008) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 1035913683719208988) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701911) (lf 936857579513495603) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 127553281785876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528894275619) (lf 1116999922454822970) (lf 55528894275619) (lf 55528894275619)) (node (lf 11806492703664705601592) (lf 837768494254080052) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 1062977067421630568) (lf 1892455) (lf 1892455)) (node (lf 70926084087873) (lf 8707745998485074772004) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13490266249) (lf 3375473) (lf 8781713136357328388164) (lf 13490266249)) (node (lf 11142328850567594819598) (lf 1135043458626453624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972615) (lf 1062947927477813256) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 9445723832432693313544) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2080563219) (lf 878307490923020316) (lf 2080563219) (lf 2080563219)) (node (lf 1368215) (lf 8264916049926136627228) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 846766893926080548) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 8560280120191559106574) (lf 16980549813) (lf 16980549813))) (node (node (lf 120958896808090) (lf 109962706640940) (lf 120958896808090) (lf 120958896808090)) (node (lf 106115557187765) (lf 9372080983420424912926) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 1153030364848504883) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664527069) (lf 7231970438291049119770) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2751782919) (lf 1135014321366990912) (lf 2751782919) (lf 2751782919)) (node (lf 5637709890) (lf 9298023806540972556346) (lf 5637709890) (lf 5637709890)) (node (lf 9076870067985174806694) (lf 7231790284410349322248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157563659344150720) (lf 129753378816036) (lf 1157563659344150720) (lf 1157563659344150720)))))) (node (node (node (node (node (lf 548871) (lf 3391763) (lf 8707908128071660404772) (lf 548871)) (node (lf 15503515811) (lf 123158725681248) (lf 15503515811) (lf 15503515811)) (node (lf 116561454579844) (lf 1117002671636545600) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642343) (lf 6936669400828223897608) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3539313) (lf 8191291226307494019142) (lf 1171471)) (node (lf 16040452239) (lf 5829873772398985314328) (lf 16040452239) (lf 16040452239)) (node (lf 16040714383) (lf 1152996279988445192) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712696787118) (lf 8707908112678497615880) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10268893319) (lf 1008892087766876188) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 9297933718055750565916) (lf 4362543157) (lf 4362543157)) (node (lf 6376087635) (lf 936847139790258212) (lf 6376087635) (lf 6376087635)) (node (lf 1040503) (lf 8707908115977032499214) (lf 1040503) (lf 1040503))) (node (node (lf 4228112411) (lf 1008900880973979692) (lf 4228112411) (lf 4228112411)) (node (lf 103916399665309) (lf 109962437885992) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051153) (lf 13959618640) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131196) (lf 7305793443383040573466) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335443) (lf 3440943) (lf 8707800054874742849596) (lf 1335443)) (node (lf 11342766245) (lf 1117009268907638868) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035271) (lf 1144037464077221984) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 8117306057544056471560) (lf 1925227) (lf 1925227))) (node (node (lf 13959807112) (lf 3539325) (lf 8781695123058330501190) (lf 13959807112)) (node (lf 483379) (lf 8264898033328603856920) (lf 483379) (lf 483379)) (node (lf 6107586579) (lf 999897533097164814) (lf 6107586579) (lf 6107586579)) (node (lf 13577380161132188991568) (lf 7305604285601620901902) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 101165338640520) (lf 774706006654812190) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416524441) (lf 9150422815860589019164) (lf 12416524441) (lf 12416524441)) (node (lf 53332555817045) (lf 16577429564) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 8707601874500905631764) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999886538786652302) (lf 1008913530592428078) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298023808194401697948) (lf 9297969755648862617644) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564942032) (lf 16577708126) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204578824415) (lf 8560226083593100328986) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 8191246189211708604484) (lf 1543626759)) (node (lf 31888924573730) (lf 1117015862219309152) (lf 31888924573730) (lf 31888924573730)) (node (lf 876635) (lf 1135043453861691504) (lf 876635) (lf 876635)) (node (lf 68727060930667) (lf 8191237149027105013768) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 29139004497941) (lf 878307490654584856) (lf 9445732879214366670928) (lf 29139004497941)) (node (lf 101716973625493) (lf 109961364144152) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 990890334245060628) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 8707709957593427836942) (lf 2007219) (lf 2007219))) (node (node (lf 8043618171440365453450) (lf 1134993976845107230) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 8265096193911231774748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 16577495108) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816699) (lf 108861583835156) (lf 17114816699) (lf 17114816699))) (node (node (lf 52780853346332) (lf 1116999922052169780) (lf 52780853346332) (lf 52780853346332)) (node (lf 17114341567) (lf 9150593961442522431532) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971973) (lf 1044956066809086003) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023743041) (lf 7231970443788607258660) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2684428294) (lf 3539287) (lf 140750642741316) (lf 2684428294)) (node (lf 15906218149) (lf 126456924340326) (lf 15906218149) (lf 15906218149)) (node (lf 5436465167) (lf 891787497708085256) (lf 5436465167) (lf 5436465167)) (node (lf 62129856929895) (lf 8781587002582412951560) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136348821) (lf 878294296783290396) (lf 140753327095916) (lf 117110136348821)) (node (lf 1515699) (lf 756690506016423964) (lf 1515699) (lf 1515699)) (node (lf 52232641470535) (lf 990876586591281178) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131061) (lf 114358739402766) (lf 8121131061) (lf 8121131061))) (node (node (lf 761885) (lf 107213658914856) (lf 761885) (lf 761885)) (node (lf 68723839311925) (lf 900814494077648926) (lf 68723839311925) (lf 68723839311925)) (node (lf 3542202753600629358622) (lf 13288529990) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 141304224768221) (lf 8707854076080038838292) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 234211372563734562) (lf 1008911878976176192) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 17248559289) (lf 9150449850652492824628) (lf 17248559289) (lf 17248559289)) (node (lf 131407277777123) (lf 6936615357632695353352) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969569) (lf 8781541981979301953572) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 7305793462074738245692) (lf 1106053)) (node (lf 8486285992611741450374) (lf 126457260564582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 459410047710543878) (lf 9298167925027583557696) (lf 459410047710543878) (lf 459410047710543878)) (node (lf 62129454227497) (lf 84671522357256) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 25290780827654) (lf 3473779) (lf 9445669823322025230406) (lf 25290780827654)) (node (lf 11745468585) (lf 6862891440528599253016) (lf 11745468585) (lf 11745468585)) (node (lf 7516856398) (lf 806229005224329230) (lf 7516856398) (lf 7516856398)) (node (lf 70926084202605) (lf 9445804897225986129928) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429708439) (lf 107212853510172) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 6862999529118679597084) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 12013830180) (lf 8255135771) (lf 8255135771)) (node (lf 2089207) (lf 6936669407425293664276) (lf 2089207) (lf 2089207))) (node (node (lf 6375596047) (lf 1035922481624170540) (lf 6375596047) (lf 6375596047)) (node (lf 106115557138605) (lf 1035920280117870632) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510338129) (lf 999913472794427443) (lf 6510338129) (lf 6510338129)) (node (lf 9445872510601273245884) (lf 8191237158922709663770) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 129754989428796) (lf 10000343173)) (node (lf 12416524453) (lf 1008923977362178134) (lf 12416524453) (lf 12416524453)) (node (lf 114912455598217) (lf 1117019164847833190) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255299691) (lf 7231970428395444469768) (lf 8255299691) (lf 8255299691))) (node (node (lf 5570207763) (lf 3473791) (lf 120960238452816) (lf 5570207763)) (node (lf 1532083) (lf 6641602569237720039448) (lf 1532083) (lf 1532083)) (node (lf 14698602707) (lf 1071934784626606094) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 6936714440123032567822) (lf 958515) (lf 958515))) (node (node (lf 32437673615379) (lf 837756401438113822) (lf 32437673615379) (lf 32437673615379)) (node (lf 1531963) (lf 7822284264148849655836) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 1112516663926652988) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 8117414150532183326740) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 107214061568046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 9297996777246626889772) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 16577790056) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 120956614574106) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 9445624786226239815748) (lf 10134560903)) (node (lf 58278008963106) (lf 1144037459110920259) (lf 58278008963106) (lf 58278008963106)) (node (lf 1925327) (lf 135802974158899) (lf 1925327) (lf 1925327)) (node (lf 68727060930605) (lf 9445615746041636225032) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 234202575396839442) (lf 1008889888743620632) (lf 127558113624156) (lf 234202575396839442)) (node (lf 134702859460757) (lf 1008889886931681304) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 1062947928283119636) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 107761669537806) (lf 2023603) (lf 2023603))) (node (node (lf 237595) (lf 878296496611885096) (lf 237595) (lf 237595)) (node (lf 35738222026805) (lf 1008892085149630492) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008927827197329564) (lf 1044942877702815812) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2072701) (lf 8191291198819703324692) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 878307492936286266) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 900825490267832366) (lf 12819226783) (lf 12819226783)) (node (lf 57731139018789) (lf 1044957166320730163) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889590849) (lf 8707709969688055742500) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 92919001325703) (lf 3375461) (lf 9445723865418042146884) (lf 92919001325703)) (node (lf 1433647) (lf 136348770959472) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 9127223304) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574767) (lf 129751499767816) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230218758660702340) (lf 783712106397941788) (lf 8781695136252470034526) (lf 7822230218758660702340)) (node (lf 2023609) (lf 9297915703657241051164) (lf 2023609) (lf 2023609)) (node (lf 103367511432038389123694614) (lf 1044919782925033498) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564565) (lf 8781587005880947834894) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241624093) (lf 878297596391964716) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810909) (lf 7084360459103108497438) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 999907980940656710) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067049149) (lf 8781713109969049321492) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6641602578041397330052) (lf 107215269429312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 1008905280094470196) (lf 581699) (lf 581699)) (node (lf 128108608413863) (lf 8117206978352254140424) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751809) (lf 8560226089090658467876) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 8707746011679214305340) (lf 1597573)) (node (lf 31338833158153) (lf 136352865214584) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 1144019866925006912) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915945) (lf 8707556831907562078216) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671480967) (lf 3408249) (lf 129755660517446) (lf 10671480967)) (node (lf 1581231) (lf 8264843990133075312664) (lf 1581231) (lf 1581231)) (node (lf 15101206729) (lf 891811142040076302) (lf 15101206729) (lf 15101206729)) (node (lf 70926084202577) (lf 7305577264003856629774) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 3825410069) (lf 107212853608476) (lf 3825410069) (lf 3825410069)) (node (lf 8120639529) (lf 810733701544968220) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 1044925281490239524) (lf 16846135515) (lf 16846135515)) (node (lf 113643749955258445950943288) (lf 84672327663636) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87421577519247) (lf 1116987274916986924) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472877) (lf 9150620980841263448104) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838173) (lf 1062963869255565392) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634616894) (lf 7674737332057157451802) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 8707854098070271393852) (lf 13221666949)) (node (lf 128104447385737) (lf 1135024766928781398) (lf 128104447385737) (lf 128104447385737)) (node (lf 936859236700815496) (lf 1135030259722092640) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 8191201120230085984264) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 94567328669740) (lf 130855843250256) (lf 10134659219)) (node (lf 33538930286629) (lf 8264916047727113371672) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995625029) (lf 882803943187972116) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007667) (lf 8560027918612425900046) (lf 1007667) (lf 1007667))) (node (node (lf 405355854314045467) (lf 954870333990141982) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 67624059232283) (lf 9298023790048298139676) (lf 67624059232283) (lf 67624059232283)) (node (lf 558499136593936412) (lf 891820490371940420) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 8523833403) (lf 7674728321559367811092) (lf 8523833403) (lf 8523833403))) (node (node (lf 4362330137) (lf 878304193998700596) (lf 4362330137) (lf 4362330137)) (node (lf 8523358271) (lf 109962706321452) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 16577822828) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841401) (lf 130852219371546) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 8560226106682844512324) (lf 13355835527)) (node (lf 7315234853) (lf 9329049700) (lf 7315234853) (lf 7315234853)) (node (lf 1925339) (lf 135805658841139) (lf 1925339) (lf 1925339)) (node (lf 558506284292014124) (lf 8191246156226359771144) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 86321931657363) (lf 1035935126880305176) (lf 127558247841886) (lf 86321931657363)) (node (lf 9002857885867424759956) (lf 7084261378811794538524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 846761396367941658) (lf 134704470204565) (lf 134704470204565)) (node (lf 1859795) (lf 8707745986390446866446) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069845) (lf 878307491728326696) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504365) (lf 9371954881531346681884) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1071964475467087940) (lf 1826911) (lf 1826911)) (node (lf 70926889492541) (lf 9445669795834234535956) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1017911383462019235) (lf 1008913531397734458) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 1135017068938100782) (lf 1581121) (lf 1581121)) (node (lf 64328208785445) (lf 1071978764487606323) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926621089889) (lf 107763145932836) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 92919001325701) (lf 3408231) (lf 8707908145663846449220) (lf 92919001325701)) (node (lf 7449600047) (lf 139647305891952) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 990866690986631176) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324271) (lf 8560280116893024223240) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2080579607) (lf 837755301926486044) (lf 9445804950002544263272) (lf 2080579607)) (node (lf 1564839) (lf 7084324429206577840156) (lf 1564839) (lf 1564839)) (node (lf 1108007568553951382) (lf 1071941381091909658) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 129751902421006) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730837) (lf 878304193461829676) (lf 121508719730837) (lf 121508719730837)) (node (lf 4575080794195117834268) (lf 1008893185466564638) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 122610245099679) (lf 1062958375723958342) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224653533) (lf 90170288537626) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 810742502000967812) (lf 1116998270033264704) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1859779) (lf 8265006138411358617658) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394278) (lf 9445372551661757775880) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564759124410560) (lf 120957285662756) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 8560181066288524214332) (lf 1597575)) (node (lf 10920940896786378440740) (lf 1008922877850550356) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8486466157489704943750) (lf 1008922878186094676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355080093864) (lf 7231862342004387381256) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1171593) (lf 3506553) (lf 8781641079862801956934) (lf 1171593)) (node (lf 1581225) (lf 9297861658262689251352) (lf 1581225) (lf 1581225)) (node (lf 6107603027) (lf 12013649934) (lf 6107603027) (lf 6107603027)) (node (lf 70926084153425) (lf 8191020979543525720078) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 101715094446217) (lf 1135014318951071772) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 7084387479601361141788) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 891816092325429308) (lf 14967070875) (lf 14967070875)) (node (lf 141303956283577) (lf 6936714443421567451156) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 122608365592731) (lf 1144008872681259052) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905971869) (lf 6862999537914772619308) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490641) (lf 14764703795) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358985951) (lf 9445624763136495632410) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 8781695117560772362300) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 123158389358688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044949476249731208) (lf 126451354222692) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16846282987) (lf 7305793433487435923464) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161240211) (lf 774702708119928856) (lf 8781641085360360095824) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 900818891721572376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045589) (lf 936830094340128788) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023669) (lf 7305757407988951777294) (lf 2023669) (lf 2023669))) (node (node (lf 120407194837147) (lf 86870747545630) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559963) (lf 1035937875927810076) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218715) (lf 1112503470323793988) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 8560172037099036901396) (lf 16980599003) (lf 16980599003))) (node (node (lf 6510092317) (lf 1008913530995081268) (lf 6510092317) (lf 6510092317)) (node (lf 8523341855) (lf 8265105209906579554348) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520133) (lf 16577839214) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808625) (lf 9445723842328297963546) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1122313) (lf 3408215) (lf 122058944790596) (lf 1122313)) (node (lf 4094009381) (lf 138547794247780) (lf 4094009381) (lf 4094009381)) (node (lf 1695823) (lf 738665109102297096) (lf 1695823) (lf 1695823)) (node (lf 138554371817644) (lf 8117504215927661133832) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 86321931657349) (lf 1134990678310223896) (lf 129757942218856) (lf 86321931657349)) (node (lf 466983) (lf 6346436651858344083484) (lf 466983) (lf 466983)) (node (lf 1098995421161226388) (lf 936833390257528858) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 108861181181966) (lf 2007157) (lf 2007157))) (node (node (lf 237589) (lf 1008913530189774888) (lf 237589) (lf 237589)) (node (lf 68723570860077) (lf 9150620974244193681436) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 936857582130823238) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419804) (lf 129752305074196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29140078370853) (lf 1144021520219095098) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575613) (lf 9150422829054728552500) (lf 12953575613) (lf 12953575613)) (node (lf 61029942616135) (lf 1062977063395098728) (lf 61029942616135) (lf 61029942616135)) (node (lf 4759827492747887771712) (lf 8781532974780047196196) (lf 4759827492747887771712) (lf 4759827492747887771712)))) (node (node (node (lf 110512261243017) (lf 3408241) (lf 9445795923012080205892) (lf 110512261243017)) (node (lf 11745419407) (lf 1144050654123114616) (lf 11745419407) (lf 11745419407)) (node (lf 16040714439) (lf 1071931485487259656) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 8560289124092278980616) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838659603) (lf 109961632899100) (lf 5838659603) (lf 5838659603)) (node (lf 2023591) (lf 774704904525938716) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 882803944261713956) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 8781641049076476379150) (lf 16443416757) (lf 16443416757))) (node (node (lf 120958896808084) (lf 109964250415148) (lf 120958896808084) (lf 120958896808084)) (node (lf 106115557187757) (lf 8264916056523206393896) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 1153030368271532102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527037) (lf 103364428267546) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6912548903) (lf 1144019867797536832) (lf 6912548903) (lf 6912548903)) (node (lf 6711451714) (lf 109963645943866) (lf 6711451714) (lf 6711451714)) (node (lf 1908841) (lf 7305577260705321746440) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 130852890460196) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286739) (lf 3473683) (lf 8781695104366632828964) (lf 286739)) (node (lf 11745419399) (lf 13422911588) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 1008911876358930496) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 7231817306008113594376) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 25840603750407) (lf 3359091) (lf 8560226107782356140102) (lf 25840603750407)) (node (lf 131403384938639) (lf 6198808653873847435288) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1153057303420731400) (lf 1712209) (lf 1712209)) (node (lf 1144045712428351662) (lf 8781695088973470040072) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14429659287) (lf 1008892084880957468) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 6641611578635998052380) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 936838890433151012) (lf 8255168603) (lf 8255168603)) (node (lf 974951) (lf 8781695092272004923406) (lf 974951) (lf 974951))) (node (node (lf 6375596059) (lf 1008913530458210348) (lf 6375596059) (lf 6375596059)) (node (lf 139100906021045) (lf 1035937876733116456) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329693) (lf 16577593424) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345000124) (lf 7674728324857902694426) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597587) (lf 3457327) (lf 120958896275516) (lf 1597587)) (node (lf 92919941079177) (lf 1135023663659057236) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 13422690404) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 8191093033839028895752) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3359103) (lf 9445777909713082318918) (lf 1204243)) (node (lf 417827) (lf 756688306993168408) (lf 417827) (lf 417827)) (node (lf 14430150867) (lf 1044913185855266830) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 7674539167076483022862) (lf 974965) (lf 974965))) (node (node (lf 101165338624136) (lf 878296495940796446) (lf 101165338624136) (lf 101165338624136)) (node (lf 16711622825) (lf 9297996768450533867548) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 990895278289027123) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284664) (lf 7231970434992514236436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999903581552459926) (lf 95666840567854) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808194401632412) (lf 7084387488397454164012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140752589668560) (lf 15570108467) (lf 140752589668560) (lf 140752589668560)) (node (lf 140203773386943) (lf 8707800036183045177370) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 8560181070686570725444) (lf 2617368583)) (node (lf 58277203640354) (lf 1117015865977405536) (lf 58277203640354) (lf 58277203640354)) (node (lf 58280156708930) (lf 1144050653250650224) (lf 58280156708930) (lf 58280156708930)) (node (lf 68726792478821) (lf 8560172030501967134728) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 46731190542357) (lf 109961363873816) (lf 9445777915210640457808) (lf 46731190542357)) (node (lf 134702591025301) (lf 109961364242456) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509764628) (lf 999897533499818004) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056439) (lf 9445579720543152078862) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539877081226) (lf 1144001176099864606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 8265105201110486532124) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218653) (lf 990899682174271556) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 8560181044298291658772) (lf 16846250171) (lf 16846250171))) (node (node (lf 52780853329944) (lf 1135014320561684532) (lf 52780853329944) (lf 52780853329944)) (node (lf 12819325103) (lf 9371954890327439704108) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971941) (lf 1071977664975962163) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023611969) (lf 7305757420083579682852) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2684551177) (lf 3359067) (lf 8191345268403510935620) (lf 2684551177)) (node (lf 15906349229) (lf 1117019164512288870) (lf 15906349229) (lf 15906349229)) (node (lf 6375989319) (lf 891811141637423112) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 120955406614536) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6641530511650192507012) (lf 774704907143184412) (lf 140753461313646) (lf 6641530511650192507012)) (node (lf 1564857) (lf 8486258964412544385052) (lf 1564857) (lf 1564857)) (node (lf 52232641372183) (lf 990890334647713818) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566565) (lf 8117504219226196017166) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241624093) (lf 1116999921246863400) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311917) (lf 7895981169550786134046) (lf 68723839311917) (lf 68723839311917)) (node (lf 4649011904371877396510) (lf 16577511494) (lf 4649011904371877396510) (lf 4649011904371877396510)) (node (lf 141304224768189) (lf 8560289130689348747284) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 450384154677518370) (lf 1008911876090257472) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 1153027620231151800) (lf 9298023803242437673012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608643271) (lf 7231763262812585050120) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969537) (lf 114360215797796) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 107764756545596) (lf 1138821)) (node (lf 1384489) (lf 13422911600) (lf 1384489) (lf 1384489)) (node (lf 459414445757054982) (lf 9371954901322555981888) (lf 459414445757054982) (lf 459414445757054982)) (node (lf 66527500738601) (lf 8117261021547782684680) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42882966872070) (lf 3506547) (lf 120959567364166) (lf 42882966872070)) (node (lf 12953444525) (lf 7084252369413516525592) (lf 12953444525) (lf 12953444525)) (node (lf 61579094270030) (lf 806234502782550030) (lf 61579094270030) (lf 61579094270030)) (node (lf 62129856946257) (lf 5682263785514463297550) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 1035913685531148316) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 7084360458003596869660) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357961242) (lf 11006828580) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023655) (lf 7231817312605183361044) (lf 2023655) (lf 2023655))) (node (node (lf 6375858207) (lf 1035935128222482476) (lf 6375858207) (lf 6375858207)) (node (lf 106115557138589) (lf 92366493745192) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838175) (lf 1044949469739221043) (lf 8657838175) (lf 8657838175)) (node (lf 2089087) (lf 8560172040397571784730) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3473717) (lf 130854501072956) (lf 11074084997)) (node (lf 11342749833) (lf 117657073123414) (lf 11342749833) (lf 11342749833)) (node (lf 128106595131529) (lf 136352864600176) (lf 128106595131529) (lf 128106595131529)) (node (lf 909419) (lf 7305757404690416893960) (lf 909419) (lf 909419))) (node (node (lf 1812127763) (lf 3506559) (lf 122059750096976) (lf 1812127763)) (node (lf 1466531) (lf 6862963498122637312024) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 1153019920428040206) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 7674584203072756809742) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 864777999202385950) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228358203) (lf 8265006121918684200988) (lf 4228358203) (lf 4228358203)) (node (lf 68725987057693) (lf 1062952878165819452) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849851) (lf 8560136008302017871892) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080612377) (lf 1116999921649516590) (lf 2080612377) (lf 2080612377)) (node (lf 4362592315) (lf 8265006130714777223212) (lf 4362592315) (lf 4362592315)) (node (lf 7181475939) (lf 15838576691) (lf 7181475939) (lf 7181475939)) (node (lf 9445881518900173848766) (lf 122056126218266) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 114362363281476) (lf 13355786375)) (node (lf 1417261) (lf 1144037463741677664) (lf 1417261) (lf 1417261)) (node (lf 1695883) (lf 108863664611398) (lf 1695883) (lf 1695883)) (node (lf 68726792429613) (lf 7674737322161552801800) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 378317763472695314) (lf 1008913529116033048) (lf 129757136912476) (lf 378317763472695314)) (node (lf 134702322458773) (lf 9150593950447406153752) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 1071955127537877012) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056419) (lf 8117450176030667472910) (lf 2056419) (lf 2056419))) (node (node (lf 4093878299) (lf 878297596123529256) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026797) (lf 1008892085954936860) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520860) (lf 1112516664463523908) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889607277) (lf 8560226080294565445652) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 811043) (lf 109964250529850) (lf 811043) (lf 811043)) (node (lf 17114325167) (lf 8265006131814288850990) (lf 17114325167) (lf 17114325167)) (node (lf 64328745918533) (lf 1044957171353976926) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889525345) (lf 8781496945983028166692) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10268778629) (lf 3391845) (lf 8560289157077627813956) (lf 10268778629)) (node (lf 3154436111) (lf 136352529055856) (lf 3154436111) (lf 3154436111)) (node (lf 6375989263) (lf 12013600776) (lf 6375989263) (lf 6375989263)) (node (lf 62129856700463) (lf 130851011411976) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7822230220957683957892) (lf 878297595318222876) (lf 8781713150650979549278) (lf 7822230220957683957892)) (node (lf 1564851) (lf 6420241642551826022428) (lf 1564851) (lf 1564851)) (node (lf 122609976631495) (lf 1044919783932100634) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 120955809267726) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386186389) (lf 810742500255236140) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570745373) (lf 9371783745845017919518) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025162911) (lf 999907976914124870) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 9445795896623801139220) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 810742502202319010) (lf 1035935129564659776) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1614019) (lf 9150593965840568942644) (lf 1614019) (lf 1614019)) (node (lf 131407143526599) (lf 8190993954647226564616) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224555201) (lf 8707800041680603316260) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138823) (lf 3375401) (lf 8781532987974186729532) (lf 1138823)) (node (lf 57727112224777) (lf 138551888470140) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466157489772093634) (lf 9298276011418640646208) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608430249) (lf 8781343808202534502408) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745353871) (lf 3424633) (lf 130855172161606) (lf 11745353871)) (node (lf 12953428137) (lf 702645111464624152) (lf 12953428137) (lf 12953428137)) (node (lf 123159329751240) (lf 891790799531458574) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926084186217) (lf 7674512145478718750734) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3825410057) (lf 1116978478823964700) (lf 3825410057) (lf 3825410057)) (node (lf 8120639513) (lf 810733702350274588) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 1062947929356861476) (lf 14832853147) (lf 14832853147)) (node (lf 13872528070710259515448) (lf 8559982885914686996500) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122606218076311) (lf 1116999921515298860) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472861) (lf 1116985074618597416) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838161) (lf 1071971067906097203) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711701987074490430) (lf 108861986488346) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 8560289152679581302844) (lf 13221798021)) (node (lf 15637881001) (lf 1144031962425442390) (lf 15637881001) (lf 15637881001)) (node (lf 8560226109437932765320) (lf 1144037459111051360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726115) (lf 8560136001704948105224) (lf 15906726115) (lf 15906726115))) (node (node (lf 10403094675) (lf 702645114081869848) (lf 140751448047696) (lf 10403094675)) (node (lf 33538930286613) (lf 9297933715856727310360) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 1112496870032703508) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 8707601871202370748430) (lf 811091) (lf 811091))) (node (node (lf 405355854179819538) (lf 963877533244899358) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 4228341787) (lf 954873082634993692) (lf 4228341787) (lf 4228341787)) (node (lf 558497487125119004) (lf 1112497972765573188) (lf 558497487125119004) (lf 558497487125119004)) (node (lf 8255135803) (lf 107762072190996) (lf 8255135803) (lf 8255135803))) (node (node (lf 6509813785) (lf 878307492533633076) (lf 6509813785) (lf 6509813785)) (node (lf 4228341807) (lf 1035937877001551916) (lf 4228341807) (lf 4228341807)) (node (lf 1053968771877191842) (lf 15972810803) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 70927023841393) (lf 140747824168986) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13355901063) (lf 3490133) (lf 8707800059272789360708) (lf 13355901063)) (node (lf 499757) (lf 13087146084) (lf 499757) (lf 499757)) (node (lf 1794187) (lf 140754065293363) (lf 1794187) (lf 1794187)) (node (lf 139104127639725) (lf 8707754990291166740488) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190675) (lf 83572212760600) (lf 129757271130206) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 7895918118056491204636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 882803943590625306) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859763) (lf 8781532962685419290638) (lf 1859763) (lf 1859763))) (node (node (lf 4093878299) (lf 109964250382376) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 85769423978524) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034775) (lf 1112519962998456388) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889361469) (lf 120956211920916) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1351717) (lf 102263910334522) (lf 1351717) (lf 1351717)) (node (lf 8657575997) (lf 7084387492795500675124) (lf 8657575997) (lf 8657575997)) (node (lf 107598678076773038304280644) (lf 1071978769118249054) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926621089857) (lf 8117450188125295378468) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11342651529) (lf 3424615) (lf 8781695121958818873412) (lf 11342651529)) (node (lf 7449468943) (lf 139651063988336) (lf 7449468943) (lf 7449468943)) (node (lf 16040730831) (lf 999897532694511624) (lf 16040730831) (lf 16040730831)) (node (lf 69826438291503) (lf 8707854069482969071624) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910023) (lf 878304192388087836) (lf 9445804952201567518828) (lf 1677910023)) (node (lf 1564823) (lf 900814493943431196) (lf 1564823) (lf 1564823)) (node (lf 1108003719927611542) (lf 1071955127940530202) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 130851414065166) (lf 16712114357) (lf 16712114357))) (node (node (lf 103364630364308) (lf 864785695783780396) (lf 103364630364308) (lf 103364630364308)) (node (lf 4575067281746565627932) (lf 9371954882630858309662) (lf 4575067281746565627932) (lf 4575067281746565627932)) (node (lf 140202699612319) (lf 1071965570347876403) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653501) (lf 8707601877799440515098) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 810742502202318980) (lf 1116999922857476160) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 864793390553235514) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 5682263782215928414216) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157564759124213952) (lf 122056797306916) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1204363) (lf 3522857) (lf 8707755018878469062716) (lf 1204363)) (node (lf 10920940888539839889416) (lf 116557561495636) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912455614661) (lf 1135023667752697940) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541313192) (lf 7305649318299359805448) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14026924169) (lf 3539321) (lf 9445723866517553774662) (lf 14026924169)) (node (lf 105564794618024) (lf 9371648634557661675544) (lf 105564794618024) (lf 105564794618024)) (node (lf 5704933395) (lf 9530433550) (lf 5704933395) (lf 5704933395)) (node (lf 13577380161132323242088) (lf 8559955861018387841038) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 828746454143238280) (lf 1144000076588236828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 900822190524940316) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 12616958003) (lf 14698569883) (lf 14698569883)) (node (lf 136905641238713) (lf 7674584206371291693076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606218043535) (lf 1144021519279570988) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905906333) (lf 7084360466799689891884) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345474257) (lf 14765416540) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358887647) (lf 114359544709146) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 8781713131959281877052) (lf 1543577607)) (node (lf 3959808045) (lf 123154631360608) (lf 3959808045) (lf 3959808045)) (node (lf 745551) (lf 1117019159478976612) (lf 745551) (lf 745551)) (node (lf 1126030764565946594) (lf 7674728314962298044424) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7748434236364146507923) (lf 878300893584719896) (lf 9445723872015111913552) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 8264952076524132401176) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327135043605) (lf 1112503467102568468) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056437) (lf 103363622961166) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 86870747643934) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 109961632677916) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766869) (lf 13153894451) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 8707745989688981749780) (lf 16980598971) (lf 16980598971))) (node (node (lf 6510092313) (lf 98965375451188) (lf 6510092313) (lf 6510092313)) (node (lf 12953575611) (lf 9371909854331165917228) (lf 12953575611) (lf 12953575611)) (node (lf 59930162520101) (lf 17181335680) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023808609) (lf 8560289133987883630618) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 22541666164743) (lf 3424599) (lf 127556503011396) (lf 22541666164743)) (node (lf 7315234853) (lf 138551552344164) (lf 7315234853) (lf 7315234853)) (node (lf 5436465223) (lf 806234502379896840) (lf 5436465223) (lf 5436465223)) (node (lf 138554371817644) (lf 8191291192222633558024) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 99516339658901) (lf 1135014318682636312) (lf 130857453863016) (lf 99516339658901)) (node (lf 516147) (lf 6641584557038233780252) (lf 516147) (lf 516147)) (node (lf 9003002017000365523092) (lf 936833392875012122) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389599349) (lf 8191246159524894654478) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093878293) (lf 92368305684520) (lf 4093878293) (lf 4093878293)) (node (lf 68723570860061) (lf 1116978477548830748) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 1112503470458011718) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419772) (lf 130851816718356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 55528357437477) (lf 109964250579008) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248559295) (lf 9297996781644673400884) (lf 17248559295) (lf 17248559295)) (node (lf 61029808365639) (lf 1071984262045827123) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002361) (lf 7674737337554715590692) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 7379454317793297612932) (lf 3441009) (lf 9445804930211334963268) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 1144050657881211000) (lf 16040452263) (lf 16040452263)) (node (lf 13893165199) (lf 1071955126732570632) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712696983758) (lf 8707863076682223829000) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5838725143) (lf 109964250284060) (lf 5838725143) (lf 5838725143)) (node (lf 2023575) (lf 8486276978811053899804) (lf 2023575) (lf 2023575)) (node (lf 6241869907) (lf 1112496871106445348) (lf 6241869907) (lf 6241869907)) (node (lf 1135043461982617780) (lf 9445723835731228196878) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1302559) (lf 954857688331354156) (lf 1302559) (lf 1302559)) (node (lf 106115557187741) (lf 900825489865179176) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 1153057307581481030) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664395965) (lf 8117414153830718210074) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6912598055) (lf 1144021520621748288) (lf 6912598055) (lf 6912598055)) (node (lf 116561655931074) (lf 1144016568390123578) (lf 116561655931074) (lf 116561655931074)) (node (lf 62129454243941) (lf 7674512142180183867400) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 140748495257636) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p35749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c63a187aca45f1e841448684868b0ab41e48344a45b165429a522b855a0d12914c6db24220fd422d52278e421fe243bc89910ed489609b80070495222644486baa44702dc077522182060f340d1521f803607c290ec42b092d485e1f792170a95486e26784c9242148660818c42a42f133c2649212a36b1c448da5215815604da42fc89910bd477621f91dc86870ab41a15213a422116a452c7111149484631e863b0db5483e1628300a41b482c845846d2109482e231846121454826013845aa40f043c07452058f3e1a12901c6f30f15480639f8342a3ff0fd436d51fd8b0e14d28dbc43f236d13de38884f6a3f314443cf91f8a3f714448fcc59b0afd47de2328edca3eb020c05b916ca3e702dc28e8140a3e3110432951ef8e221c342c051ed8e221c342bd51eb866240ba8f4c2f10dae17d28f3c5e90d054796099800100c9478e2cb90d2a3c31c7c36d51df829a46da8eec33102691dce018807e8ecf1d9c3b986daa3b7171c7ea51d78eb6475a8ecc03501d1475e1308652a3ab0ac4157802aa3a7164c86551d18bd2108420d51cf891610fc299423b8476047403f51cd806a134420051cb83fa43e28e4c5930921471e1928124a38b113422a857ca387042c27a518b8e1a0f2c8c547ad8e1a1eb28e0c3890e7e1e128d9c72f0e0a1edc3368792a34b0aac06f831d05a90d0604182ad068127d68d289f514f21f44536514f8396079a1a0c3c906811c9e38587268e571c2c8a7436f8e161caa1afc35f11ea0d74473435f86be0dbc4b949299252249411f892ca24f115c227857f117615ea4f2c7c513c929f6385912693cb1f5c53e48cd8652449a461c17911c122ee0418081078604340d1489d913a27948d988cc913b227445d88c2913b06fc44e51bf804600840078017089e041c8a24a758f6a1f2453a51bd94fa1edc536433b854a0cea8ddc08301020bac17381a2928f0ebc1da892d1066251a453c8a9114d46e62848191026546de0558132a29f18648a751b5821a229625384f69097212c42688a4905b226441648bb837222ea8d9c1b5037e24e28d8c1591e1d46be041838722d5469e10085f6a337245c3de891ea3071c2c1939182948b1c2c8c14a3f94da29f43e18a4493fb0f3c3414811902228fc53687d913e1204640889fd0faa27924fec7d70fb228fa270c9fd09c146668cd87d50f7e29d242dc7030dc6444438c91a710b5447e10e82e3223e205a4fed19913f9467e0b68f2e90670f2c8cf47ff8ffe20ca15ec2a3057946b638687390f5121464518850a35723e43eb89128ffb1ff408c51818a8e46028d4c2ab07220c6437d82d4a303020c8c051a79152224a8d2d1a50f9a1f244f851a594e21f5c4fc51a3836a46844a25195862a1c0c8ca481d910620728d0c083010215c40d2519f81060ab43a283489497246c3e4891293fb27f43ec8a4aa33b211c44bc899112d466e51f87bd149522760db892e8ffb1ff444e42d985560b628ccc7bf0f82279243cc083055a21e28cbc7390f094656110871923272074441889a9e1b0534786519187220e6c4bb87d9130506a64158894834b069417b81a8835b0f440d6518f8df61e1a8c6c7ff10953ee60a68fb890f30efc1a041ad8106020408681ac90c321844418878910f1c2c37b831f0e49200640088870d7520ae451882aa3171d143d65189860e0a8c10b821322420afa41ac801106a0b8a8c3c8471037226440d4873915221ca8c2c2e3223e20328c1c6f30e4922064418880a3030e5c0bd51358e7244d43c1481193ea1f6c52247fd8ffa20420d6c5790359442e156910aa2ff0ab438687450db545f68be81df03ba26fa8bec98903c225ba169c2ab05a50b5e15582d6a2171d14885517b90e622a440b517984b645de3158652a2eb22a442d51738e721eaa8b8cab5159a192c565420d83a208328b7c4a709b945b628b81408f1b0ab41a186c706010b4615582d08f131e3435f8788a2d70ab439f8346a2d31c4408384a709e9459e1568340a2cb1be43c551638e1e08142d985f4824f1afc36884da8243049c1758120a2c300148afc4fd088d45766078c370fae30ea8adc325024a0bec11e5159982231143dd8c46a2af1fa41e287ac87cb0f941ef8300a2ab0c8c395515384f60b8c41288991071106e1f8841aa2a31c2c8a7c3270e55138653e8a450f8e27d226cc4d90d861382413c6bf0da2135a3cbc70507761e5c13d88ad1106209a8a6c3252297041c0925149840217e28a3c3270e51451608181010afa115c015514381c613728a0c3290e5544fe086857907a213d436887aca27b0fac2e283fca2770c641f3513987d6174c1fe51378b8e085c0f3513584ce1e1a899c21700c944c631a845aa25f1dec36d512d8a3a116a895c4770d0544a60218064a24f1bcc393512589d21aec42e912391462222890c2e31052447e4548834a23b044c0e1511b8092024206ec3d10e72037288cc091222f110412351158b8e1942889c52b0dd21d82888c49b09d1037638685710fc21eb206ac0d501ba00aa887c4810d0d443638782010601442e1e58348a2130f2c3a28344a20f121404d4c438642049233ec70d0cfa2e5e10485fa972b2e5c621860d17292e5e2ff8603172d441610085f4a20717fc2d685d8a203041c27a50ff846e08ac18050fd80ae107287dc305069a0f6a87cc5ad0bc5) (ReplayFast.packedGroup 6 0x4b729a3c18324bd4d1610285b303a94d0e08684f8a68311b4223533f863a0b52273c4e703dd4cf626592cca677067c0d08300a67312bc27b52918b124a4299bc171016e051299ac45b028a1d1c1a153338a22152a998c17f01354cbe05c932d89de12c2995c1870a1204ca994c40d081e119c27453278c5e091a992c05100a60c02933c46924cd4c8e0cc92448a1b142c286932189864c7e42b8868a63b0994009531b8bb221c442a517b83fa45ec4545319893613a4261885110b94c5e9068580a62b20d440b8220a627484489653118c56096c125530f8f3e16a2986c83d10c94b5e1f892d6a61705fc0475309805e08bc03f530782360c02982c05906014c0e23792faa603060c97fd1b7011d4bf605580cea5f7063404752f9810618d4240912d25ef0fd495b52f5809211ac979c183011d4bc63bd84d30aa14bbe31a912d810644b2976c18301194bae0a292e987922232973c21722514b96211803509a24b8e07480ef02064b8618e8124a5bf00f403152dd8226018a900c47d24014b6e19b833903dd4b662f4861ea5af18d492152d58eea29f20edc1db01a14b4e37b92c0a5a311bc0c88092a59f039c37e80e8a59b18e431b86daa597103413685db0d054b26129927d8c5e072c93e512f88b6153c31c912ea58f145436d863908b54af604084850c6a4af2962c3ef08b54b0e1078064a3cf18d48f352ad88de4ab2960c31f0e4d4afe05c84b0a49300940f840f1a4920b52075c0f1002203aa95ed25b256d4aee28f86daa57321d443785d8a56f196491cc77b0ed2145491c86daa56b0994118803303e2009407452b3878e2232958c635255f099432d52ad8322023a955c7750cb14aa60018090a54f108c92a52a5897622622b9c4ad0ae613d2951c31b0dfa0b52950c74d0cb14a7e01b84048f631fec3fc87390f61445e88b91d0a53b1f7c3c3529b88e209dc8e85299889a196a94bc4a709e94a5631a865aa527140c09b529189fa14ca947c5cd07f94a3637c8786895712ac05f528b8f3e15ea944c0ab02aa04ca943c7490689191e3238536a50b072c12352838bd2105a896c48122594a06027802aa4b7074c92d527f8c1a019293ec277048d49ee2718410a4f311fc02a826d013549de0e8802aa4eb140c09a5273899a1b6a938c035080949be281926b026549b6281813724d7002422352698a064852933c5dd0819499605b8140a4c700d42688404a4c310848e651e788fa479a92fc03d011d497623e8418a4b717942db41db83b6002a92cc47f00aa026a917c57f241b1d141e58342a37306448dc920b8002023a900c5e9083547e602a886aa3a300f404851cb907a12dc35d51bd8122000c1235145820604928a1c1052289444622f848ca1f71214917423b805a08ea87cc481240929d653a91bc91531c1c8e548a38dfa450a450c70721f1178e38385e291330fac1fd43f987d60fe21fec3eb07f913b638484ec89d31c2427448918e12444238bc7030e2d1c5638187148e331c0c38c44eb8e1213aa3cac7050f291e6638287988f271c143c9441187da1042204c3ed0811103e1f6840e881b0fb420642bb85460aea15fc2a3057d102e1f6840a911f0ebc87d488d855a4802441d20d08be482a435c47d23a1213624091f890172134405481f909a207a433c89910cd20de44c883690a72264429483990d620e2404c86b1011218e435886290af21ac42b4871910621c2444c8a31111201645188049117228c450486f914621ba41fc8a3107d143e454850e816722a405948219152208235dc8910d7521a644786ba90cf222c35d483b911a1aea287c8670a1d20e6434850e85c720ec171483790720b8a401c83705c502ce40180b2900f201c0594809901202ca405c80b0165201640280b2a4af020c04081a4a23711ac88d52558062100a466c70b119946ce1dd91b2a34f1c3c8d351c3895e470a8b9c70d22e5455e3869156a2db020c8b6513f8e1a44fa8a0c70b228145563859154a28f1c2c8a351498e1e45220a1c083028504fe041813e828b020c0a241478106051a20ec3f10839105e1f88416a20f0204883409b8102026a87ec3f121f91ea638687a886930ab41a44347855a0d1a3d8c70d0f611eae38687aa8283020c0a044b187e612c2394c70b0e511c9638587248e471c2c39147af8e1a1eba05fc2b1017d0b5615582d48bef1c3c2fb4b978e1e2e5a2fdc70f0bf517ce38785f2a20b1c3c88245f58e1e17d22fcc70f0bf110661f884188b6f0fd42db43ff87de0ffa202c3ef0809100e1f7840283ab0abc0ea51018e224402279c71109e513d638884f489f31c4427c51e987de4952366c6cd23d147361f791cc928f0ecc4a35255806e133c202524388fa116a28ac5152485494e13e820ca4a30fbc21d8402a49f18ac12d8650a49b1214925c2850d05492601981f0a48f01241f6806300ca023c048840b01f20ee40fc911f80ca018c189911ea2f745ec10e5123887e07de3ad853483df0b8c35d9123106d004e0fb801303dd49160ca8300a487144c36d520da41a119c23490c2a483484433f483d85c6213441e52038fee480c3fc523f82ce053c7d0523d804a03b291dc4350c3d10061f784009eff05340b28f7ea4730fcc22d523787de00dc2015019a0221d4c80c51f3810647ca884c2ad221148d64f489ff0f7e27da919c5110a99)) (q (ReplayFast.packedGroup 6 0x2c9215fc30b0faa0afc8a6860f16620a7457442b5856a2be65ac87d516ad0ad615a86dd0d8607842e681e3165a440457c4b2b96560a6c57b4b2d96060a645754af98fb21f5438c889510a22d245a28b2d05362be25a2c49b09852c4e37d86f90de61b743618b51169a2d14589830b22022d1c24d84c310b221443ff8895057e17349ec4b15a02a41c47c8816307ae163c0c38b2f15b22c1e1e1901e95bf165c8594a97878a407a545c21d275a0afa543c3430289040679883d70a22145c7b48f190b1e053c0c38b2f15b20f0c0d382eb07cd01be9bb86fb0ef61be43bf86f30dba151c0378101150e2a260758f5c950f01742c180a3013a2a1c0ae809d0146506c1eb8a88950f160c14d8295053a004c5438a89a04650647624a8782be2a1c15c8ffa950f2c5458c8adf160e07e4307919482031be437d806f26ee1dec3bf86f30201185e1f892428203151c07581011eba185c54d902d15160c2c54b83d705722a3c14a829d15122a1c30781f927b2464c10e4617822639b2080c0eb02ba3d72037c6f30efe1dc43bd86fb26ee151c37c806f21fa160c08084950b4e10d421e847b0c2e42cc24886950c3a17a4871503b80aa11fc20c4c0581fe4c62601c47d2505040608086f30efe1dec9bb8c0307ae40ea601c77f0ee21b7437986f90ef61bec9bb854700de041480f8101024203046018c05282e2f845bf831503c20afc8a6c82b112a4f6280fc32107cd3c0e08384f6820b0bdc173812482031bcc3bf87710df21dec37d93770a8e14f403781210d821afc19291c7229a0bdc17d8103020a04041f3814101de48ac019915b05320a4c30d85db285250ac2fd901f220e488c05285991e0550ae20c849308f6169aa14caf11c71488e021840c9e0711ac781501fa03e2bc612b8af0a1fb498c09046178c2e471c8a690fca077188c5c2903a80df01bca14816302ba053479892231f0550a60878583205a509e1eb81c6a84b077c0f08378a41348240a2542383520afaa10c03301da00940f9541f8306497c21f8132a83b11ac9f7541b951e2c3c0648b2ca833119424541918322497a9bbc77b0ee24392616d02d0ba6403a5d6c17501d52e7e2a186f90f052e2e2b883d10f5d2bd627b937709e92bc65d68b8b15e20d3457a4b8b975a0d441ab8b9e970f30b45c58605170d2ec612d825720752eb65798b9d06c62e9a5d2d41917622e941a68baca83350645d38359173d50661a983651739505e6028c030c1e2dfa8dcc46f237150562f7841ca8271154225870f0e1a1a22a08c03d0119503e2328092960b1924582535b8dca4d6a5adc60916b530b6308860718595036387870d0cfd502e01e8064a813015c20d54078066039a614c6130e51309e89e90b0970b2e146148c270c1e30ba614c60d0c2230a25c2cb891716182c5c24f0388ce3c0aa02c477092d500e3138463088d50063228446a7ff0ddc1ba8305057d4ff60bf857ca7f705642818132a7f305ac29953f78b26448a9fac899091612cc2c18552a7e7012420653f18b06070a9f7c04908154a262819288a7db047416180e6a7d718ac12553e98086102a323c3eb097605ac223864707f14f9e40e883aa7cb18648a351578e7215b48ab473d8a3a050a101c02b23aa080c180473b8e761cf422d53e3865204929f0c3bb0f254f7e006801b03e94f76214804f24014f6e39c87e10f054f663728718a7af0efc91553d5871e0f9a9e9c72f0f254f461ce91a4a79f119424653cd8c6a19729e5c7390f5947f627e91fca76744e49d983fca7931444240845aa78f00dc92853c588c64f0e349848ca21f1e7c88744898d2a12229e0c4b126d521de34f887f10ee217c9dfc5e30d6e13a29dec44d277747142bd83d10f554ee60e681ff048d4ede0e593b5839e073443753b38086018c032840d062645ea9d8c6350cb14bde31a92f708b513fe02184fd09fd12fe1f5811302ba4b741fd8001008212fc066806707fa0c1c9d7c1e1057608749d6c81d105d4d469a8926490df087443785d8a757010c96e83eb00c6102c24581110b1a0fec98c86ed07f94ea622a865aa74f440c437c86f10314e9632583fca73b4e74718519d8e2a46741ed53a38b364a2a939c4d524e54e8605380eca73b10d4811939d2036117c931939fa71a409a9ced01b2737010c96e8f2aa733145c0a2528b89024a2a9cbc70b0c394e560e5800aa7271dd433053918c7218dc267938f89921b6a9c6c59309154e2e40288029e3b094c78e538984a6453a9c3c21704a6079a9c2c04325b94e0e3ba854aa703103430385ff03cd4df622f937d22214dfe241857ca6fb010c206860722514dee2cd854ea6f311bc0c68092a4270fc4909537788f6106a9bac31d02454dce28e81aaa6e318d434251f3833647ca9b7c0b506014cc61369330a6db043c07640d9805603640fa43b7876e454a9b5d2cd0cb54da62e983f8a6cf18ac2235365809211ac04752079132481c03144ff8a0213fc205806301f24d92903c4b3240d4d9644c83fd0816103425c85ad22494d8e21792548acb15942718418a42711f490953618c56091a9afc14525d205029aec7530b2a14e29adc30b0e294d6613b911aa6ab4d5406753578a9e153437c873b0db54d560008062a6a702ac99543cb8e8a0f2c3d55351879205129a7c4a709b54d360219266a69700f49805349807a) (q (ReplayFast.packedGroup 6 0x44c066543b8102020c754890108b2093c12b825b04a63afc77a8eb105923a640a994391bd61974089839d116d50e6010800f286f08bc0f851aba356245a545c0f5151650d621f808ea867116418d81eb04d60b4c37d8658a86305340b28faca85f0dec43c5429829a057478a514388b2289e3bb865c9203020c0409429120205347544901a852240451380df063a020c0a6816302ca3e7c7be8fad08ca450ca16c583091550a64808a2701be0204052807911f9509e4538816a83723b422c8083089e020475482770d0a3ed2480c31d1202040c05181249203506c4808a2701be0c74040814d27e223849eb85990b3a3bbc77c942712361d5c75f82cd05921c9c758891704a61f34a145427944e037c04091af11ea0cc475f82c90736509c758542991ce0e3447c4901944e037c0718900a84f094c473490188ae15342278081029a4fc448288e11dde06e42ca890127ae23e4a138ef8a837289c06f80e308ae020c227941b0a9a3eb40b2890511c216240dc859512023ebc47c8fb7284f1f8c2bf541b8102020c7548a2701be506c7be825702c62384473818d1f5e16747db829b07ae23e2a0dc083144e037ca0d8fad02ca125447e541b8106289c1648f7504a6020475480df01c6115c2cc85511f5e0e6c0c68924a82f094c7fa51bf878e459a513d1bf144d4ff6133865ca7e305340c188e0a7af060c0c38ef0a37f028c0904a278566043c9eb831d08b2115c041844f144e3c547cf846502ba0334000808f012205fc13b8fb50246041c9818faf237e16042c1879f038e123c2d48fb707ae1a6c7be8fb327df099c8c8c7810cb9450e04184570a9e1bec3c0839b0ef23ecc7db872704b646444ca4a27829a0acc08793d7144e0c748dc8f59021e008c010800f089e048c083914303064fc29ebc08301023a647548a278156054c0664901920214b42978a2692032404295891aa7730fc41f98f02a7571f7c53e5383805e0b0411981eca6ef17b410653058efe1b6a545c0af01ea04ca01fc03f15154b2e2a7854d08b61dfc3b684cb23fd4a1e2cc857e832311bc0c852838db648441fa93c8a4db164c247524382c2447291ec3d5075548ae3b286da85a30c74168521f8662092a904c04924cd464e198862f24d9456e229802a831301140c4808ea29b1bdc8d2501584ae405287ec00d243d40fe00d9163083540e62349222a04b07847ed4f318662056c09b4ec583060712603c31b05a1300616481ec97ff01549004bf982de47ca5fbc22703a207b225fc62f097d2fd62c28bf388c2123a5f8c46308c241ca5f7c45f27552fb6018840097d310f4239843897cb1d6c31386528317062c92f4be388c61a3c2474bd98106148419f9208974711ac5d14bcf884a125c2b68c02978b118c2464bc180924b2c0484baf84b20cc409b800727d52eae0b3858909fa07da5d4c41f07fd159627e85892606063401d8564974701249f7808f09c64ff25d0d3b911412e6e220825f0ca12e0608684f496fb107c2004b7382ca14d25b6c51d09de2d4605e84b0969b167424b4b498df2136a599d0ff06022cc61f0829e965b1ddc3304b198a22166c9c14b15876e092a589c421246d2be607f8890898f14ac37484c695bf0c2c38b4acb80ae4c1233cc19b028d12fe3c8867880df01bc9bb877b0df21dfc3a684bf20c24a7c8168ffb02d20ae412e8abf87ae0de225fd3770ef612fc55f8e6d090e027456f94191de92afe55f90b2897f12fc037877b216602849a48ef4897f12fc037937707ae057c0898597038d12fe03793770ef61dfc56590250b2e12fc567c69d09212b2e05093491d892afe0518e6c957701e40904a898a2211ec2bd410182ae46e2037c77b26ee01bc56f8a8902021dfc3bd9377205a0284087814907ae07047ae8ef502e2060c7d94ab58086018a545c04110692a26080877f0df21dec37d9377205a1d345448f5d154a0a64a104a8982923fec1eb825d06ea3d740b882bf86623eca15ac469081501be3bd877f205a1bcc3bf877b0df64ddc0378101056a0f5c36e82bf15160a6c14c829117c6302c6038b81179e0c245444a8b8de61dfc3bd86fb26ee01bc08082b507ae1b7415f825715152a96019923d03e92a2e5d78ba1178a2f0414a829d06122e6c5be8a8983f2183c0f08369843a0d6e8c98718857f2b2c5678abf057e2b0c3eb8acc857f0c2c14d8295053a2ad455d8aa503ba07e43078a8a856b043c15a8149284d0ad60a48f3102e23e0c0e1817f030e060c81c8ec5090602740508e392046018c248803b0d2a026c142903e820301bc9bb86fb0ef61be43b8877f0a462a242a685110a2e04049318b15056a40e47c1858f029a2c4a15ac6fb0de61afc15a82bf15f20da458c8be305364f5c5d0835b17b12c663eb8bec86d31afc1b1835706d22c645fa922b18020bdc1738b2580f2049258cc29b27ae2ea257ccbef06c60da4605829b17890afe37d86f30d7e0afc57c8b1917ca1f6c5f84b1985364f5c5d1835b17b92be61b1835706d22be414d93d717552be65fc928703662dca15fc6fb0d7e1f643df87d5057e0d5c57c8c1523162fda57cd01f27ae0f145ff42bf857e407c1e28bf2857f2fa49e583d103662db215ac6fb0de62c4c15a8b190faa2c5a15ac6f90de60ad415f87db0fb22d7a15fc6f315f21afc36e82bf16660a6c9eb8b0306aa) (ReplayFast.packedGroup 6 0x4b4c18c86a7071e0e4452589168d4f1ecc1f383c514ea1a9c359918114f229c43de8a808d67466c48946a7a33228fa285c54702f513b637e916e86731ecc9698810866f000c02242cd884a4802096c6f7110904660fd80450006001c0c18047a86a04ca022c1fb1202020c04083390f3222f445a88e7023251241c79445133225dc15283af0e660c3c02291b901ee04b40008049008e060c49281a5061e05fc099850b066e46842b7899d13021c1498684ec825b0e3c4bb9445116a240445e81fb08b2020c040800b015604b4492808d011e06948dd826d08ca11c435382c9059a3ff487c88ed1ffd1a9e0418f4902f2166419bc1bf13050116152834b03f6020c671833b1eea21041648f15008a002c054883704de4462022c045008e20da08cc79911ce240445e81fb010602040bb817b01ca25fc19b81191efa1a9c1eb81b5037e3edc49289830b360692353c08303f60acc22b83790e9a152c2c181c5031a3ebc2cc94191f3d046607b8118866f0c4c187894b053a25da08cc3370106239c0bd852302ee030445a845901021a9c08c818300ba504494d925f124a0294136843f034a46ec09a85990662260c81781bf21f225dc357c3c307cd0cde139833704891a9e4078851101a1abc35386ad106a09bc02392ec8d5f130c35b86af0d661ae40589185008e002a3ccc29b0f32099c46b81fb06721e6440f890f04ca3f22487c33111ea0d049f848d78f320ce4159839911ae207c1328fc914da0cc4a20824b0e9a27d43178fff1ffa1e7c3fa481f8106207a46bc1fb010609947ba91b91fed207e1328f748f330ce40fd890108b2113c3cc943305360a4440f8a8b0d0a235c39c86fb0f161e142a3879f11bb495c44e48d7889e11640fd8339103e2a2c34289e51202115c041898d02ee03942a591a111820afc46b89cb121e27e246bc8d111ae192446e49cba342468c0da893f0c9224f2460c9cb118206d44964a8b8106265415f936104ee40bc4f8c3311f6926569f589950495279622c844f065a20cc9f5824b0d0a265631790e2931b020c0bd490f93d6272c4f88649057d23b63d9872713e9238e18f82d4910b0c7c394481f83f6240445b88f911c6242c4768913061e07e4306821d102e207c40d8873110a211c4c6890e81ef03dc545490f923646bc47a82a50df6238c48589130c1a23b41d88901116e0c3c0fd82b304ee22a448789952882348c1ed89e50f664b024cac8e31216244c30681fb01063ec4a1f8fb4857f020c15f902c931b1f4432482770d3d1e6619c81fb28920e341cc88f912361164041844f04c60a447ba88ed122646e413b87d11fee3ff49028ffe867307ec15984590106113c0f4833928921e641c6839911f2246c4c692c904ce3ecc871829123721a1448990d70fa21e7c872498d8c92244a3ccc1fb25920acc0f281e90672239ca248999120222f41c78977288a0ebc39981fb0f3226344ca47998c1e1e624c6c2b303ca07a419c88e72892266448088bd0626511c1c78977288a0ebc45a834b03ae07ec007831f0e4e0b5c3d980c101ca10144c6884507b5263639982a50dce20fc445833b0ebe174c9b085bf1a8609bc8c247998dce0c4c3898719131a224c0c181bf2372229c49289830f3246844ce5447871e25dca2287330dce0d2c04186f7059a265430787190f9a22544458c2d82f2148c3b04339856607a40f281d703f6240422c8083001e0ce445e88e7062629b44c6944728961afc37e86fb068e101432f8973066230b2a25c1d70106003c16982d905ce03948b3840512e60cc46169295205d511e96481fa931b49f44c64a6d863e1bdc169498d81063ed44ca86e10c1e1c647d8889310e622a4a1f898c86730acc0f481e503ae07ec22c8083089e09ac14886590df60b4c18f833924fa3ed4341943f1f6218343078a6ca87f1164041844f0bd23e5ca1dc46b17810ce60eb845904d61964148829b03f646e419c5185a87600f40229185023150ee0058a8b016207ba4f2c8b711da244c48b81f90c1a1b8438c9195112600f454588348673075c37d82d3063e0b643a681fb12020acc22c800f089e007c93e9441205e40a434287a50f3e1e1c81888110a8e150c07441fb8566116404180811d5250ec4f28eb1039607ec75f833128821d349f586591de907ee04080831d522404007801f03f605240a981591d323bbc07484d10966226476641fb8102279475881cb2876020c7548901056651240f281e903f63a6419c84b301ca22dc473838d11f2226476692631dde140c0df85328673240422c800f003e0204074840507323b3432f85d31de907ee04081cb193e020c7548c9b0566003c05580d1019a12cc3768313288e101419b83391d9a0fac25b85c10016222407b81fb1005279604080831d5250fc75f82c91d32054c15980ab2876034425980cd05960b0400789e51dde12ec2028ecc93cb512404080831d52115c2a8854b07320e3c2c1897726a606d47788925236e16642cd91a11dca3be439389e5091d51261ce839b11cd511e04080831d52115c9348eef288a239c1cd8550a88b0e641c28972a87f50ec04080831d5224041598157066250fc77a9311000e51041b8813702621d6c3aa83d50a1205fc7778ef91de2510e2cd889ca87f02040418ea928760acca1f874d2883055c1988376a87f1164132865ca87b)))) (q (q (ReplayFast.packedGroup 6 0x1ecc4874735875e1ecc530873511624634480890b06a2243a480c3af0f66241451d890114ba0d4c48749138dd60af2487c29907b60c344af4901873e151c480490587aa23b42c187f7073e09ac022850a8e6b1cd414889a691db020c22c86590eee45ac4eb877511da27ac480c08302f6242c1a88f7e91db116414d865a91c3212c3af48dd8106459c1a382e70d7e1ca246bc6e50575230618c88bd8df60b4a45dc7ed064629f245ac34d008a26fa459d1bb2289207e11f898886df275c1a589bf010629741d286eb0e6630b2110c847108620b440d88a7057a088440f86e50bfa1ecc1b78a5890bf020c040922090831b9456f47358cda1f1439a93e0906f020c8df43cf879e1eba3cac72f0f291e661e386848d674b4c8a881f28d4f1bcc89a450b8042003c0fa829903e502260418fb5029a142c2c187991cde020477b88370092425c0418fb50112210485a800108b2060c9fd85970262434487383310eea4ff481740898f3239bc05190b51166438c0418fb50d6620dc31580811dee000c9b08087011249bc8688a8b10be3ff48dc90d90092425c00087991cde142c2c18457001e005c14c859721ce1a9c3bc81750a963d7c25980cf26d2043c831842300fd22ce87180831f6a1acc41b862b01023bdc0019361010e022493790d1132a0cb454587991cde142c02280a3216a165c87383e30ef20e8a42fc6b3106e000c3cc8e6f01023bdc0228021001e217c545822f04c607b242fc7991cde0114010800f045e09940f64841889e109e2138496906f1e6473780831f6a020477b8183011e119405190b48f33020c7da80811dee46e486c803d00ba142c2c18457089e1e645d19097106e210485a841f084a418c86f913d251e438c1328ffc9083119497948378102029422784968f331acc022896f01063ed40408ef72372436401e850b0b06115c010800f089e25ec5d18065212e083c0f68ffd03c2085c1fe90df0842418a359c0450042003c127825303ea3ff2285c0811dee1acc737803d01063ed40c18045001e007c28590d12696023c0e18f5f087e043c073813502ea47aa359c0a301023bdca0c90b48d57119492f450b81063ed428185330966020c7da80811dee0114007801f0306477c0e1936d1ebd0e16041838922d50d7e45387928673184c33f4337849209142228007026d0afe14d897283f7155440f411988e20242022c01f008a05240078901010650a407484b3286213440a6808311323e22023c25304b63fea022c90101060ce415f88b702323edc02281b5036e23e448287e9052a506a022c083067204647db82bf11c20114127835f04b6450c7d94045867207ec19b8045008d046615f850b02320e14355817f068223d402293fb0662409a022c00700891aae15f93f103f50e1608c82bf03f64fc41afc24f057e11641a0838512360d7c12d865d20590e1619c82bf068223d43558901116e1acc47c834f07091ace0418081034a115c22788bb0fde1f8c2bd46ab906e40c208cc901057e22dc19c81fb069604648d7839111ea23e49f88385810602040d28555061e0ebc1ed81bf1086241445391a1103e247a08cc2bf03f64fc428582bf02fe046447383850592505c28186ab074e0cb409a46ab85920ce412983e31ffd0e1615f817f0232239c355833905660e1405586b309660342359c00f08091aae08c82bf08b2239c355825b0cba4182355c2bf11ce0ce40fd8901001e007c35580e9070a02ac8db8131047e024a355c2bf116612cc1fd450b92020afc45b833903f6116404180810232239c3cc88e708ae020c040850b0a9e246c0c188e1237206948dd83410d6615bc8d088f506be1aac47c4799830623840d286a704b6464487246a788ae1de49bd438584b63d848a18f5c8233093c08c42bf857e093c19b8083073205ec19c81fb12021e64003804702fe0e1414d9443010602049eb93031f5d0e160c18fb6808f1164041808f011a011c237847104da3edc7d790f91f690afe19c89010566020c04082bf070a0e740bd850b117a260c42090310d4e06dc3f18925224e0692420c08302f6142c3a681bf06f120de04183311f6d142e12b90310eea096c8164385857e142c1c783850d4e240422c865d113a46ec19c80830102094c12d8ffb21ca0b2c3fd87f70e521e7c3d1823103460a7c17dc2fb05151a9e48088bd130606fc4bb450b88ae020c0bb817b01ca152a1c2c901071e237215fc1fb12021164041850b0cba0afc1a5838f070a1a9c41b925704b63ecc86b88c1047e4b4241bc25b0672020c87282530b363fec16481788d570ebc18783db1086229c40f8a37150203e4355481f8e6a1e52355c8451116210c453884710be1ccc3ca825b146e1d7c35584e88d4f0ce44808083010222f44cc897712e60c3c1d787330d4e24940d291a10aaa26743ca880f916246341ed46a792ee24040da88bc857f1164285865d067207ec041817b0d4e0c64a1786b3057e24940c18fb70b3620360c68fae857f20340c182be8d67020c04081a50786166c1f342bf927e2514496864d057d1a9e041817b08b2142c32e890101021a9c2cd92570d6620349eb892f127e25141b3864d2059203604182571ef91ace45e8925036a25da353c339010640c47db82570231142e041850a8673020c3d992d30d4e0ce44fa91ab0a170e7428546a78f66) (ReplayFast.packedGroup 6 0x294608181aa826f04dc0ab8d1e826f0fac15482a5054e27f40988137010e11141264a4b919a188a51fca1f1b3928ee3a3863e8ceb19d42b44a2f84ee093250fc3eb13fa00f45178a1e946f0a9c15185cd04ba07a2517c0a318d9281e0ac8a06943f21146c04a0785520a9494949fd85520a9c00549f993fa19fa4fac02f286d27ae0198c0093cb0aa4151943c93af05c48fa49cb885a49524dfc59f092d269e15382a303c9267622f92229333145c0b98550932b16244c6c4fd27f126262fd861e93070ca439349818c86111a4bfc107083125ee23d845a92ef035c01549738a7a116a4b7c4610b0a122a4afc4b31131252e230885a8ebf1d7c9074947807a4c0a4a2d2d30c4524fe5828b00927b13f429a492f82e2481a496c1cb0b9a4e1a492c45b12370fcc8ff491782964d4a487c03b240d242e21f848a9203164c25d8161239d23b608988dd82964bf246bc6f50e45234623188b58d1e1232459c42b246d22c61f684fd08ce111a455c6830d020f4431e88a78ae21eb244bc4212739221601a925090f310ac201485b8b1a122a424c143028e02dc0be484588ca4e3241bc46f011d207e27e93409037189c3458650901f1a64888468787124aca340c687089a1a020d4c8d703524d6a3b0c0b7027d1d7e1f8805924ed1cd63d7918b078a0e9a354c6e70e6619243af450b8dde0af21d0c1631efd0e2e2ae8af8870b1bf4071933e86df07fc33588a086830d9c327875e84431b8430783150e2907ee22c8021001e113c0fd822113120d0452c838512be0a7414989eb14aa196c4d387d7047e094c4eb836f106607d45308685235e19b452e864d21ed0e161108385008a45f21c2c3850442003c010820f03e226240fd84590cb60dba1c2c22108b2196c52a834114b20c540fd87d70f9218443ea87bd13d6297451d8a6122ae03741e28739279628bc49e8b9f0aaa03fc42d8a1e868308844c481fb08b2008400792d303ea295432d834114ba22ec3798a7d13d60c9c4af917d06de1f143ed8a61147620cc39c93db0f0a151c1d0436f84b6402a1a0c4590442196c52a898903f6113c326834106de257c14e82930c2a27ac4d38a510d061f4433590f686df0d042fe82211312295432681fb25a626fc375836b08b2196c010800f03ea0c1c8be82bb201620bc3e8881d13d6087414a81f9134d0d06110898914aa193422c865b0042003c0fd92d303ea45448aa895f13d645f43e8900a84430a6c4f5822114ba0e144eb88b5053627ac14889a707620a644af830d14aa07ec1b7834114b218443eb83db0716211c320881b122d0d061b7822114ba0a6c4f5829912be0c3452a8291134e07ec010800f0de64b4c39181f30bfa09ac320838b0f8a0d04530438b876202041ed8ec7109209dc440869e86df088452e829b13d60a444d383b114aa0a644af81fb08b2003c227801f07360e7c4df890b06de2964466834111a2039c5308685018a1f143368f7086df0c3430886e50fae46721a0c1fb08b2113c3798a7d0e460b9c8b986830c26281a110c29b13d60a444d383b10532257c1868a5503f611643a687d10cb208841ed8847108621144168897114e222c48f91b314b229849698833137e142c375826b057a03041b7422188b21d3432c829b13d60a644af830d14aa0a444d381fb06960d4c1b289d7137e20cc9698a6114b246cca13891683f71ecc47681fb13ae20cc5308221070a297414c829b0522257c4f589a714aa1fd418681f9076a46cc45588b110364634487834b04d623740eb85fd043908860fd89d7044221e44f58989106e269c041916b14ba0d9c1a08947106629843d9838b137e0c141ed8a551086229c8d9438b83f6275c0418221068e1afc8b382e710f22624010800f071607c41694221931207ec4eb883314c21ecc040834b07c627ac1da8221235e29741c5895f061a0f6c42188a727a6198c35483c714aa0a2c334820914a11aa611083e313120a7c1c5c1fb13ae46bc52e883314c223b422c844f0526295434287f5134e193437b88850cda08c41299008844307ec4eb883314c20f8c4f583b506961ecc4df830507b6211c421882d114e08841498a55134e46cc3368a5d27c20e2c354890b02ba0af2110c9eb106629841da87b3137e0c141ed8847105a020c4af917d05761bac52e873f06920f1c14f41fb83f627ac14d81fb13d6207c14a89a683f71cd40228761044223444df830513120d3c1d787b3036a24f440781fa844300840078735008a07d44df898911da1ecc110893d01060204129825b1eee060c75b47618ec228ea42fc6f527c91d8602289bf0e6a26243d981b9037e24f44688221860a0d3c1d780830102495c8dd855510be22cc08189a700ba01dc09181a312be03041e8888f03f2088453041fba342495c0fd8a608e6b295447688b51202211c40d873504d6075c28582990522257c4d3830d03f2245c10e8a590bfa04b239ac8ed0e6a22d44808847105a225c40d891b14ba1ccc422888b0f660a64148895f134e0c340fc8241123e29643f28a3b2226287c37a89250bfa22144df86eb0ec1249640d882d049e08743b086eb03d11d8604187610a4614bc4858399137e0af40608178923f1b7c308871492371ecc3ef8a590622245c1cd89bf26b6184414c895e922f09ac0eb82990522257c4d38611120b07e410e4901875e)) (q (ReplayFast.packedGroup 6 0xd12411c509030e04d23aec90b0a691ad615582ad07511ab615882ad02890b862318f5e85bf16342cb90ea826f04dc64d80a10132093c1538cd5140e148c09b82e105be0a9415186410496091450f844104f62094411888b0d5a122c429874d0eea29d42cb90308d5b1ad435682a50546408c0b1837706e20f5c3ae485390a6148c35c86ad113212cc24585830a96154c28b81770182130a503c0a10132093c09b8ce904ce29846728a0714b23374220938c99d3335409b8099049e29847bf83eb054e0aa4005803b054a0a8c672837719ea33a47b88d8d14b20a142428635220e1a1427e8589088205fc3c7856899eb120c0cd8291013533a644c852b0916110452c4ce5854a0a9c8118593049611042454a61849e1ad417082df0d5a0a9415382a30c82349c0b1837706e2298412283d704f61d74445882299ab099c04c4cc3896614ca63ec0b702de00cc16480ee989b148495d4bf388aa153a5eec58d17e52e9e22a865e813304dc04c8c9a973b10f420d4b29802a00a40f643458582004a16dc0b7028d026604c83eb0cb611343128d811986026a04ccc7d189a02845948bdd0132198400987751a65026663e80a116522f7404b82db012a373404c8c4d045a089414e82a50cc2196c3b487750c6e44145ce834519aa33e412b83d7174d2e761508199032a3364180841d17392ca604b8c4d0cc2344433087770f02025c16d8c7d014202546e68099189a08b4112829d23062ca41e88ce4965319843bb878105422ca466c865b083a18dc2fa4ce58332068467a8cdd19f233a42d285970f22457266cc711021a0c02594c17f05422ca45ce924498fb4ac46264c5798a21982626cec705b64a5466c80a10cc231343c08d7698ab0e8c09d83aa98a31ddc9e54c4d98fa377c4968d1897b71c3c9cb4b9d98a231546268c570d2a444216dc2db01420a845ce82310cc2004c3a68ce517b61dd4957844d0c4a34cc6c090fd0135360615282a704da0932699c097053e33ee18c86ae97b70a941518f711efe2f6c6e28d3299cb198411880130df60a142428635281a4af4342829f0e721f8c3c34b9d85b62e7466cccd902c636045308d1899b30a941538d3319f618bc129824a97bb05fc15482a51ee23dfc0988ce517b7118c9c68a611a4d2e761f5828519b218d492685e50bd617a424282850d0a503416d80a101020a8495b83d102fe0a8415282a31efe2ca40cd8195060243fc14f83d507ca0c8c18c81c523162f745ed8b9d0faa1cd612b903085b70b6c39a82310cc234460098391053d2cce2f4924c8e6b0b6c0508ec716661cd430b83eb13fa00ec04d844d08fe19746888d778eee402a688cd77008631f239ac61716660284596817f05520a9439a8131201633966cb8dc719ea066c4b78dd48e6b05247bb81650336371c6c48d111b92370439a85a504a6165c3c88bc696670b6c1f584850c6a4934a0686850bd217ac8c88b3319b3441c661c03b13f92cce05082a102fe0f44594819516652ca615482a51eee04c46728cdd19a2336216dc34b014217f41368281050a025c14a82932012075c9d4866100261e043bb9173073a0e1c66182db05c20b7c1528b2316522b8458e821d0f8a461c1ed5009a0122cb430b900ba016340a661ccc31eed402e231848d271a1a546e44d039a06094c50f4cc3829205940ae92651985402615282a71a32094c1224dcd85520a940a68131265605fc04d84831baa36349e28dcc9eff058c0b28d269eef05940a68ce49ee3408c5308d969e63160c2484ec7813a04dc64d4dc584ae0dda6c0c2a5054609741bb8d7b8e9a19826b8c2c9002535ae12b94409ab7056c8c94be584c22f925e7c473179d052e0a593009a034b948e64735a35a1cd21a0c6e7068112fe23684be99a3117c9c64c7582a64852636c25f22292a2e1328a8a83530c2c0d44c658a224a1a62ec5031e61247e3e4891e98b700b49f64a3b86324f52059c2a9016520261548808900f0aa4403480b8552202a402c2a9100916d62da8a3a86df17fc1b74bf7805e2fda616c46b27e530a623a8b4c980311f4a0a4b058dea30a256fc30b27b129e608393e294e3055493448a98c0622a2460c391118129763f588cc94ab1bec9e84a378c76496a517c7112385287e15282a7147d185e3c08660826f04dc31a8db70c4a0a941538a2e826f04dc133865a81e303c4009437387e2116a09bc3731a3e29541328a1f14ba347c09b8a710c6a29e451b8cd10c2e340253ccced1ae2185e04185170c2d287e50f8dc5146e344253ac16306ed28fe317824a86e704dc50f83eb05520a9c52e837314aa099453a8a3f001600f463a8c5b0106145c96492d71b6d28fe1f582a9054e28fc62e4a7587d60aa41538c65147f00f4005437394ba08e452a824f04ca28fc1b980a31ab629e468143739a3e04dc1f582a9054e29d40058adf085231341b94adf87d60aa4153800b1a3e29d409b861f0e1e0dcc53cd3dd14f10dce23282a1054a0a9c1518cd9048a092c93e8087088a18946db865925f21d343ba8d6b06e635ec2c585690f8a123a545c239005e004c95881f103a2074c33087751502006c5254a81885217ec969861c9497292c03f4a79a59236da53acd0127ba29c66db8a618c5e296252ec3eb05520a9c024800a94b30a9415382570495295615282a70cb64a543128a2f1b6d) (q (ReplayFast.packedGroup 6 0x529c1429193295551860ae811310a651840e054ab84622f6c1fb84350c46358ca5554b584c6004c14f94b387c64b4aa58c0a5227223442fe933726de3f8411894a7050a51a401991ff17b6464c242894b29360fdc21a86232956026c00d890f03e60524969901b2122213484793f7a7ee4e32a55c94b21324244390933aa94f17f44689337212d464e0299192a6df096c05283f708fe372402a94a704624dbc9bb9259295617a494386810c3a04341e88579227e1c8427a86d9060152ae9b7925912962344a55817f205e52b4a57c163294952b686c819b1f6952ae118826328d2004c1598f5f29530574429536f80aa37241f8889909662344040826d04fa0a1414093610006072496e8f5f00664b048ea802b058a4dbaa53c94b014a015423f88d122720fdca5392591ffa17a494386810af23fdaa53c2851ff9529619893eb000e04c2a3fd47f0135528e3f592d2a9430f8c14f549f821e461aa4ec755157d526e34d925aa933361488f54978d1642c2a4ac4fb028d0d16131834486d30c541b454938bd2300ca04867f13f213d436887aca92311bc223548fa1c239c49ee9098a91b098c14f548b959613c420e5489896a1d6ca43c62b0ca61a8c43f882d27fe0ccc43354858d324f3a8cfc16920653d8e8cf8f62a9071c34340548187fa17162e985c51ff151fe0bf8130a8fb0e1c0a252d9884a4b62a3dce0128f34a9473354779bfe4a9472e4be597ca42b2a3ac511174551c6346862728e151ce34d93cea8e31d5432951779df23b943aa869b22ed51be74c946da54a3bbaa35d1391fcd4ece23593b2a8d3098c6b854678ba63fe2a32c70b0e1a1fe241dc881107509e6238803d011e024413c8062a8c70cc493a546181920d3403180032621517e85684bb1e9151763bc87f6a87f11f42f4943f28121e8487f545b8c4e1a3c32954598c4e1a3c328545788e2515613b91bca8a731340a352a988ca4aa49b05451a2364202a27c465091a0ff432191eb012151364688e6ea897223490687f69bc34a946f05449a2723ac24c0c46513024f3aa23c2470492000c0e6833300c60194189821d103a3bbc25a8c9f1075511637d8012a887234477b544188ca4742a1fc47d0bd24804310940900b21c8418087a185061e84340427981ea0ee413c911ea86f119c9d943378662055c19b54358b3e5012a19c055083150be0b294278ea648b2a10c95f0a95506e28b81730a9d505e89e90eca30f0b248c3519982e24662999c599266549469288898a82b07246e2490f8032243aa03d3dd216950064eb8f94927b162449e53fd865a450a8b7c77922dd4fce19883369bbf14746ef53f182e247ca9f6d0dd27cb17347fd53e3841e4f861598012a7b3117c245450d8a0614329eac26d236d49a67a68a751e2502d605a926890d30efc1c0888c9013202443453d38ea6194a061c0c300c5141e2838800a7a34c8c92c53a587ea074c0155397855603b29c3c15d029a3d340cd8f12a6f718b42838446a6db183c5ab53698a2e051a995c14d26554d4ea008534a6971d348bc534185820caa99fc0ad015620e299bc45f27654c9e18c8300a1df1184877525b8b2e124253ac46d14e9055628184bb02aa14ca0adc75b02b614d2411c04300ca4fa42068ab501f2496a19ac8bd01d502c60a7932b10460cd40589320a61b044c7a45301a5ba3d2297ec3eb09fe111a976c62725cb11a422352d190c62be2892c4b9096a4492961c3c50f5d4b060318065021e083ca1052bd80661d7a41cc83910d14aee1368680a5071d943b89282a5730cbc8a95293912221845d052918e8e0d1a943c419083a17a421e5279829e49de1988822a4d302dc0d3525b91222184454514b945e03bc074831d2295495e0e985b6a4a312cca104245848a091c199863111114936288937aa49317a420e52458b36152a910c0ef004a07d2061c0c3001548562d692b90bc5483e4448875115146fe08e91bea40b1e7c2cd87f883530d940d440bb817600aa8ffc2ab055e07ca8fad38d219d2eb695290ce858704741618bac846708cc1138300a3d7000c9d28246a3a705bc0a251c382060c028dfc2c5280d46ee0ba854ca36f18ac12a9284975f140c0ad8baea36716348e951af82fe49e28d5c1a1051249623afc08102e2275c05b80ef032a06643af4dc988fe37228cec5032339468e16483a2a33b0544299519b85120684883420da646025c10651998a2e15428c9c5eb0419461e05b816f280d461628b8142a303147416d517da6ae116a8b7c1730aa5455e0b181c4966718d459951438a2e4cda88cc59522270f5c0e250f780224922875c2ab055e07d2805c22d058a004a804c03b258643f27bfc6ad1efe0512786c16302ba3c327e7c14705623dfe05e92cc9eef05f416d817a9ee3140c0ac85349d8f3fa469990bc9bbf066c6ead1071b9b00640a34dc98e1e1c4402a841c9b8f129c26b4dc5866228fa6e0c25304ae3f3a6cbcd9f097633026c6c45f08c239526c4c2670c2d2fce3c08bf327dd36062a980eb0f021dec1694d778e1e1072699c1cb264d349e73786951ce134660b292909a23196422a854a99f311a49f44ce989060a1431a920499cb095c7194cdd84a63f9a66ac46114eb14242234a6185922a94009810f041e019a503ce5f1cca242e27e862f2681214e08992dd104b00040664345845a) (ReplayFast.packedGroup 6 0x121c060803310a647fc654803d26064b04159804525364ecc84b901b1aca35848488163293a426424cc4992912423a654c0c1113212cc1fe85bd0b9e44e42438c9b1dba3afc64f862b0086058c03192c102220acc0228ca9293a3bdca1b8ef91de21264a448eee8933121c99992830e9a1264a434c5fa2723fe40e680a118bd32a61f5846925da33e46c692fd093a2d149bd931e98bf073489c9449007a01941078c5f0c3e176c6168ca79fc24a6c2f48ffc98bf342c62f4c6185564c9a62fc4251a1e3f8413c93b2928b145c118801321ee05141c3854f092a167c4a2475f88ea1664106c425092d073689e875f041a42c20c0d4af06620ee40c093eb0006073488f4c5388d24bf2429c26314c11d7e106875f227a39aa3afc20d04b6234489e8899266e520442980a52936252c6298c5f04c631840bf875f20565184653475fa27a234499b949b1296520462f82630ebe318692c90a721424074426816327ee426a3afd4810066252c468913d266e2264259817f18c2058ca5793f7195242846e88dcf1f7e1d7c8744ca982fe52bc0cd8fb098c3098c8154c5f92965204468913d266e226425990090a0a441c0bf8c6118be3cbc653cf67295e066c78b4c5f82fe00cc80590eb18be40dc8508dd1295e29d49918fbe98bf05fc0cd8ca7295e33c462f8f98994f40746968c5e98c30d145308cc919963d1c7b38c5f94ea4cea629c94b2902234489e9337113212cc852941724b2066c0bf8fc1295e40f41318a610a0a3daa53ac055044a17c492949e5a5065082487c75b0eb9214e106825b290244f4468913904da5104429828521bd214e6538ca90c5609241238003039a4b7403280631d3e083c0889469223e0cbc761481988ca4b7c92f81b7283114160ae84bf8226019c9f18852875b098c0b990f722d90ade9fe8e0a841b083472d820d014a17f412d8c61046212fc1d6850524b20adc40c92dd0076010c883908a903317f425f82310a0a2064a1b90ae903349648458f43210a441c0199469121e408c0a48bab24ee314a15bc0a504b60ff4630820d097e17f411883ad0a0a49642de85cf113244e41f586630c4e220c223849d056e057408992dd13ca214c033800300860104183824b1aba087439b93e6856f22641f586270cc6220c223849d07fa16f42e79139143e206440f937b056e32f499042b794ea207ca34902318a640e438382b698a750048414819a10a010c6c6811100c514161fe85cf113244e41f5826d050a20642828f5326c200cc380c1c90e0120660ae885305660a4400945058c4e09b49b08003039207340328063022e087440c885118a63d34236881f088e14142614c5380661c0614881f0875b0294106825b18c212fc118889907fa173c89c85fd07d61554241870124b2026c006801b0076014c02890fd23fe07cc96e8063053604445ed89fd2102363485a9301058a0c041d687a71b0a0f4c88f832d039a4faa380c0a504b6318410684bf04da0a14380902318a618ac19b936104923ea4001832d23024b747a94c53841a096c6308701204609b489c85fd0c4e37f2380c26d046251a49b08003260112fe1188899096617f40bf8c5f197612fc81187010cc62f6ca308e1f215e2eaca1b8f49006647fc840875f21591c060bf889909660ff42de85cf22720fac66f862b14b251843808d9b1b32430c7a98bab286e42f495e908a8e0312cc89c83eb215e2eac15b8d8b0e021c1c6298cbd257a40e46ae44bf846217f41f5826328d20d14a50900900260aac15994a91e9a3d5425f94371ea63d0c2f494b50c3912fe65f8f4d0c5649a43469323097e176c9294cbba2720fac1368cbb204618ac6feca5926c2092400181cd065e018c088949899bf058c3158a59294a3ea466f82b71f4532ee142827d04da098ca348345002618ac9b082ab00064b747a98cbf264649a262fc17f0462066c62f8285232647ea62fc3fd1132066c0bf85bd0b9e0fac9b78e2703361554118826328d237f48048013270e4ddc1598853197632f47898f5318be3d0a9b7c231033605fc13e91fb9bfa389e8118e1f82c6387a6c6d0390e0e363270fd4a51f3d37f62aa826328d20d14009938705560acc99d8853197d3636313846919f24bf498c4c61a27208347f34c5f80864bb496e850c856f058c236881f088e4dec28288891002206442784c302264b74429806700820adc10e420d814a4dbc10691392936252ca2684851b1a08c4115823718c2317c70f8e2b1c4e33443cf933b23f638926c6d36f041a363422f8e509b1b02949b7820d289a12141428d8d013600ec1fb8e51081a176c91d4d8d82fe529ca55843f08be36346fe819b23be3822a55d4a7289a44e412d949b1296388c245858318de0a148c98bdb295639a40bf819f03364cec78694b10f3e489e1f29226a9633864a529030a957098c1a2829f26760f8c74154a782fe44e412d8e2328d2529c22f8d8d1c5e066ca578e08a94f096c1fe894b0182173c44c88d10bfa0fac246938d0c86111c24e84c3109e21cc7288ba1081210340259318841b4dbc05283f708fe372402a9139289a0a142f49107250e1a0408683d10af244fc0d384f50db243fc30e872112960834713536f814a17f4468933726de529c1428485296252ac04d803b296f4b747a254ab814a17f4468933726de526c89c8fe10462))))) (q (q (q (ReplayFast.packedGroup 6 0x3afa287c1cd013a073405181cd0ffe4f74287825b0bfa0ff444c862b1dca1c0484047ff8a1e096c0e680a3216a028c31394571dc9173ea2b8eda8b7b10a402793088a4b0f14342450f84b607345d08cf1013a252c1fe85cf113203040eb83eb0a4a058c9fb85bd08be44443218649088e1274261884f10b21ffc9ff87370662143a2dec0c103ae32b49ee91f707fa058c9fb894b0b7a173c44c83eb091a190c3248447093a130c42788590ffe4ffc15287371002143c6cc8c96995b23440eb8cad08ca3bda656c8d11b6e0ff40b193f7129616f42e7889907d612343218649088e1274261884f10b21ffc9ff87371002143c6cc8cac8a4b0ff42e788d111320fac6fb845f2222122c32184470a4a3afa6fbd02f27ba406a602c3e5240914962929365283a15646024cdf8146408a5d0cba1013a07325d0ccdf174251aa6e8c16320450d1e2358481178109fe13f83469b0b0ac49cb4cf1839a0274678438982e605141c4899899e307346e88cf10146309a678ccf1039a08bc1318d85002644f46e8894b28e62114468812d219a435487090df07c648126e8ccf1039a096c6c280a31ba2378e44c83fd0bfa18ac3809457280e42026e8c1cd005e08bc131825b07fa07c40e4889900ba4f3ca3988d10c8617f4380936104da5284a4790e69b371e7c1f1945c9b0b07340518ee504b60734678822f04c600bc0f881c929364d8413694a11df1332e6658ea09a1f05bc9324cf1839a028c6784d0b8e1e1c2c3104cf1a90251ac66fc25b11320ff489c85fd039a234475893cf0c863ff49ee87011fc1332e13694a099770aac15781ec98cb275c5eac17f26c92f362a284d89743028c0e64ab994fa188a4a2c26d01250d1e1418300839b44f40e642cb913212cc1a341cd839a02840c082cb1cd524fe88d866b18591c062358049185a50749ac818926064a4a1b8c18323bd0d1e0198263059205d491042cb84b60604165947b197600cc12d82cb046207340c094691bd60d1c7188d9906e2187c2ed8c2d0e0224fc13b8e6f25b2394249fc03326c22c245cc800303920a6c04681f3179a037c0da8ab88e0309b4380936086e318ac52c83fd0b7a173c44c83eb084a332c13682771cde39442359365185a5074223817f0bb61c1c5d0849b09f61a0443a920d11123ddc28087611c1d0d1e0b181651c650b2e65d8231039a06041a38deb0c560dc41658e311b3224fc4a2827717aa187c2ed8c2d1ca217a47374bd597b610947378e0d08ee28dc28b8bd51ca211ac9b28c2d178205fc2ed863d028e18740088025056202f40f986f70db52f5623b832d241a4fac34086850006176c31e9303185a0d0c72a83c918c9251631583fd237a332c584845d092e2f4c2a3864917a924fe1368d0f223646f4665845d08de125c2cc8e54859707340c08cbb04620ff43158263068a004c165894504da0a7c8d4838f127d25168de8ccb08ba33221b8c14902c605340ae8df71bf2098c4a24347997608c40e6818119be226425994691a160dc46788d8504ee0d1c8a18d991c2e11dc96c8e0908d601249b2941d17824c0c0bf84e31c2216648e24d99830652921a3c033065a48349f5800303924c0c0f982b306ee1d348cc9333068e3a043a38d8d88ee1a126c2c62b04924d8419b911b237a0cb4001845d08e211bc8a1808d1c22385c704817f0b3214445e7857e99e333c413b8e3b1b0a1a0430f920d084a450c71792f51c0936162ed85e9185a38ba1b8c0331bca0dc48a18de324ee0cc46f793eb266607243a681f31abb0acc1bb43719bca0cb490693eb039207cc159949d06e20ddc6fa83d50e9a167c3fb4d0b846251a41368cf11a16446c687862b04920cdc19691431c11343e118842508e6188c4df829125a6004a685c62b04920cdc19691431bc533c66f2862b04924d841968003228602340c18e0499bf32ec118818102c60534a348e052286275c1e4888d12be4662665c4251bd6446c7284cc9937e1c9c3114cbba272388c0c0d13d0301317e53e87270dea1542497c9d722864ba48cc4181839a02840c042db83360b6a0c0c181125e3bcc01e92dd1eb524be12d8c5f0302073444c84b310a644e48158ef31b56369c0b1803d04f24c0c96090df21aa0acc096949d21c21e7c2ce87f90fe60f543a68378893302dc4974181839a028462f8231039a096c65d861f0bb612640c08cc9007a30b4a5b4181839a096c62f8cbb0462187c24c85e9030200f496e8ca9a5363d7a0c0cc5f0462096c0e68cbb0c3e17a42f384990c462f6c74c8121193a044c55882630301126662f823104b60ff40e68cbb0c3e176c3118bdb113212cc2de85cf22720304019885323fe332c654803d185a4c0c96084b3090e0114969929b203635946b090910f66425c0b184989953332c118803323fe2264259885317b632a2665c89909660ff442980c1046232ec311861f0b7a173c89c84730bd2332c01e92c1090e4b4c3d989bf253640bc6db8dbb21a2058ca444ccb846232ec30f85e90bce00cc8ff88990966214c3118bdb030311cc44c84b307fa16f42e7913907d6326c64f8ebf1dee18aca388ef90e3626fc77794471756475c0c0866d1de219bc754859d088e2db429286db0f3a309265dc4251976332401e92dd25364ecc7a24cc99d324e1476e4cbb884a0ff41188bdb113212cc2de85cf2272) (ReplayFast.packedGroup 6 0x201443a885d11224ca467c88a898a7327c32d92950c4a314c77b4b2b9d7e30a477c911907ae1d5c0bf8b2b06ea05ec19691809e0b3bbc44c84b3193a32841338853165a196c94a93a90cc23ac477c86370c723bdc3a6877d0396165436d8a3f1ee202e419691d31d513b0e44c84b31b12376475f81631d5249dc1988ef119924cca411c16d104506160b28dc5066e0cc48a9818524e93ad66688edc9cab4e342c981650882118c3ae8ef70e9a18d42f486830cc209b413292851d6137762c887570eb9208e3ab91fc8b5f444422f899d1046199497e40af82b2226425a83fd0dda0cdc62e8331000e000405792750496018c03283b90c6616bc18981f903dd37668a189d707923262696c597091534ae0c38ea69a2b189432c4cf19dca252c7784cc98e9a1dd41ba83d71df132666c48343111a18e432c4c95992a326436d4c27a56a03ac53692d3165b099c5964a618cb2279622a85508ebf3614074801f01724adc963845525e1130e3ff84c31d5a437405187ff11321d7c55c485587fa22649e7838b28311d7e3ff90b307fa1bb429180c10ffe1194a0c894b0312160c2cb9319283a425411c8bdb005a10a402786230c3e01fc11d85e70bda36c486b90e502360c0423d87a307ca1d7a403c62f28ad1d7e38d84190fee13bc91544c3804a1ffc1f5875f03ae130c6ec8ddd1e0a3a1496f803d1132502c1fe83130dda4ed4005911701e609bc4f244c38ebe00947568279046200cc0eb80c10ffe0fac96f803d021e2264259940b07fa494418986ed05924ed400580a7093e03cc07488550986148c0bd8129100e207410e81f9222d215618993b510aa21c440e85d9043a16bc0fc824693cb09cc88f475f8ffe437475689e504f203043ff83eb25be00f444c940b07fa0c4c3af811113fa083c01e83eb1ff636cc867821103b212d40058a6108d611c484a92d921c529869a3818b27151d7e96f889907fa1bb401e80c10a4604449819319283a435c3af909493cb3ab43ff8e6d0ffe206485942798ffe39b204cc7570a71009612b802514c2309c4f28ec30132028c71b40999a56093c04c83fd2816077c94a82792079279601280a3049e309c0128a6107d63afc1fd84b325324a54330865b0c7233c4019823121ee402c65d944517b62794271941d1a2a109466484970c461fac3c34d159c5e4a6c8104cf19b824a6c6fc4c279c4e298601280a3049e0fac6138d2d013229841fd83fd09664a5467888531cd533c6678940b03be345413c90069be348641d54a61984e093c1f58df107f612cc1298a611d6934b661387ff1d0a3c146968e54984f3c5c10782311e5e502c6134f2f84623cba78bcf1728d23d9c6139469049e0ff4a0581df252a4a6c7fe4f67a8d23cbe1298eb09e2f51a40234f138b3248ca76dc14d1f753ab63ff8ef49c531ffc86e49e5a7524f02012c0a513ca00948158e291d5a42c275bc18327f53ab66c48e9f908a4332714c7ff1c5239563ff94691959009612787ff004a408c422902d0cc250642cb90310eea409a5fbc0b7275219849759264804b2fdc0124cdd88ca2114a0c80930b2e060c7de4bf7847251a45fb8cdc98b7093c30b4bf7849e185c3308777108a478ca0c4ba1870e03ba012c7ff004a05d455cd0b308ca47d2012c2390ffe009412994691fdd009611c87ff004a51a442282c384a64002012c46504721ffc1f5802525ea0fec25993f5058651a43bc8e5508522ae2012c239005a093c3ff894b008e0b2465d89eb17ee00947d990d71b6a316c4eb8197174139561298fe2871724fc1c54e29845e32b2713c7ff2059279605289e51d86094c75a8e1f845e51a25d0c19d0601279675f8239049e1ffc4f294691741279611c87ff28d2279270dc2531fdd37f6330874d0eb92e866fe8617174137f6127816504a6185c7594df984a6386a6fbc2531f99378e1298eac9a5b083ca054cf184a638a2656c2532009325e1298fe8984f094c71146cb8d96135a5d0c24f13ca19843a6877704a63abc7598eb90b221d724f2c2531d6d260634a8bc490c306349b247ff839a028c287c1cd013a143c613825b0a1e073489e91391ff208bc01791ff0ffe058c9fb949b1296234444c83fd227a0fac86f898110c23bca4c0cef328320e2c8494861a8322604954858309f609b46d690e1219a190c86a47ffa936252c468889907fa44f42878cf107d634b4761903d206e40c49549419130221141368583071613ec819901d0c8711f43cf857b0d0a13bc22c89e48a1f0734051850e8b7b0ca4091450f839a027428781cd19e221842de9023192e3a5c9528ee68b7b21840e685fd0ffe16f40b1866327ba0ff444c93f70c8650641c5908e90c30734678886120462e8464bc2611bc52e86772886184b61ffc2de864307d60ff44c084fb0bfa198c44c94190716160ca4d894b039a08e45ed8ba1005e47fc0b193dd21324244a27928b109a1e7c6cc826d021a3e5c340819d0bd6489c66c464384b616f44a583fd039a4f743ff83eb22ee3b7422f91110916190c2c184471de213ec3cf928b09c6102c20491eb0bb64aea1c5cc2d283a4d9488d81ff114221841c545bd9742096c28781cd04720ff4468894b28864f3c32188990bfa436438090970852013c2de847b0c460ca420c84f102451ffe12d81cd0bfa33c41fe889911a237dc88886430e02)) (q (ReplayFast.packedGroup 6 0x94c7498e91165a1df411880131d420e741c38f7f0b2a3dc47474c539b12093c33092950ef62a04613c2571bc52fde0618be983ca000402f80cc81731bb405c4bcb84ae37e239ac9810e692a06118801323522a0416a4b119b12173a540c29f14c30ba4782487584ae3cb2352c01321ee4ea4a3e44c38986028c01284c31d5a1ffc05990b304721ffc232848b10aa160c5ed85970b1a36c484a90d721ca10a4027847b0c46187c20c871b0bce17b427884ef0db60f943ce87f70eca2eb22e7c257204516ae3ff853c8ac30574059453d84ae40b2261c7ff1cda00947568185807a4b7405940b9a5be00f4a058313276e030a059c7ff1eb9009601284c3030a02cc05c80a30a7a3a7c858453d9b1237640d690231f4a0cd60b18d14835b226425984650916160c68887750b2e4382079c3311ca902e605981850986009406080b91cd600f407983f1219a16ac0b2929b21be18d494a912d04ce3ec4815818328c502e605980250986061405c8dd91b1204dc44c84b30b9e099414d8291066a14f42b093330cb218d40d68633807a16ae98190d48ac30fdc3bd87750cae15042a3872321c2125c40883728a7b2264239847708ea158496f82e30d490dce5f4837308710cd644c84b30c66298444c84b30eea195c29e84770d0a125c2cc93cb05ce041419a453d8ef622641fe86ed026e06b496f803d021e0b8c79785ab07e211cc29e845b003e003c903463391320ff437684b3026e0fdc5f484951a2215343bd87750cae14442d5810f020a4b7c9188685035916ae259854d0a22148c06080eb1b020aac17685150b5636ac8158fb1016243522e7c0250166130c0c29295035a4a6c86f41ad900e3a1a05cd0b1103239aa059c0b3014602cc2618185004a02e40d685cf047200b444c84b3100a420488d8c2d04da176c30f861d00f2309c0bd80b701da29b413286330cc1201642a875f908a423a0d6c5cf0472099c5968661035a420488d8c2d04da176c14f88bb0c3906b642a81ac8b9f08e401683f127ba10a4027861f0c4601fc2f385ed0b9e1d7c402880721691d7e041875e900b0ff41d0817b15c62bdc1328a6d162207844228ff48ebf08e401680b700560754132801301be2fda2e7c267165a233433041ada83203562cb90988173009426180b301aa37646c48a8b047200b40c287ff113212cc05c829b052206b408e80790c3e188c2ed92d5185a196431a85ce835b22641fe86ed09662f6c1f588050cc618d432c8775035a1d7c024911b185a07fc2ed92150c3a4e5453693a08ebf1d7ca0c894b0b2e436a3afd0231f2a49e484241ad8c6a19643b4877b1b0a1444240868325ee1a142f2801f00461d7c36d8547096206b444e4805913212cc1f585cf0092215461685db0c3a29b407680a700164d640e58ff08b9f173c32c8775210219ce84b89812131173e44c84b30c4a195c68885832832173c84540b99b122a2c11c86612532196c94a845908a618dc05c861f0c462e5c319c8bb053d02e63ba877b17b600b403c8d85258e02e407688bd05d22a0206aca8b047200b41f88429009e187c311807f0476179c2f6889903aa12cc96a8d110cb22f2c22c80d48167130c0c28025014a02cc3198e51223630b413685db0ce618d48954673a6b239ba319c63304ca0a6471192d9259239ba319c65b252a1894a2b8e6e8ac30fac44c83fd0dda20142358c2d283a4d9488d87070b5a07fc24d8beb0ac2111c33988a110ea18cc44445618ac239a25f5c4750b3251d2402c8051c5e34547044bcb984e29745304b2b82ae3832402ce2f02ae3822059c4c3014a061401280c125be22641fe8c53016603ca352c03d26064a6c85140f3826e4b7c44c82e307fa502c352826504ce03ca171d40b062600f4235941d24464d9488d870901f207f41dc82e326064b42079c313007a04dc1f5901b1e5e3f8431a821103c2076432c800b0e9a127c0798d65222e09cc6b5938a8d4b0ff437681370cb64a547b386251e5e11aca0e870925f902ce261818507fa4b7ca058313041e2264259810f007a121c09b80c10ffe0fac2038473084a4b6424b86230c3e309c2f68f1704ca099c1488a6d02f604a4653821103c207645958beb1796002c1d8849f01e602cc402887b10061a941eb8d229e2f19843f588bb14fa0a7c782c2e70515314e06081370dda148c7828dd91b12502c78b8f6704ca314a782d40b062611aca0e870901f22d14782884e98a73cbc31a86590e9a406c7cb8c531fc13d9e1f5865b252a1894797846b283a4d9422380f90ac24c62797d29b212d3c5ea05820f007a11cc21292d9092e1664981929b21b13c1601e91d1011e07e41dc88349d87383c19b8e329d6b39c42c88e669a2b0cc40c18e55241604c20c2c4c3004a061468a8ef29cab10fc22092249a2b028c68a8ee51dde395422e938c9cab3bbc72a8eb49a2b2a2c6c48dd919933afc7588ea902c6072c198824b19923452629c1e11ad52f860e5921e96ff072c6e2487f84ce19843be936a830b061477948679bba1d44433887f0d3d06162618025030a0292595c29b05322dfc31181e114da2f820c2cec31bd63bbc59581851de12cae0b283eb127a242c3a693b11ded061644c8f051d7e3bbc0b283fd096a327c09b80c107d6155459584251dba010c89480630626044462982651d62072c9ca8211030a) (q (ReplayFast.packedGroup 6 0x2b46c4902304a2072c02183ed026e4e546e283fd07f64e1424f85d50b8232f46458cf9066603f440440ada5ba3d42025c09d1cc637fc6c4809d02ba31a4635846907da408c12e82b90c5e072c6e28c8b1a66111c0f481e51c160cb4197833304e213ec2ea85c1015a4e540af80d1009604548e540ad814e02b405481471112200c0bf830d062607026f0c19b2301370604e8e229b6b02dc8e94d31814234c26cdce3316fe383a6c0c50302a2509a698d46b1a61357633592229a6302848274d15813a3902678c26d1a65337e18a821c99bb1d6c29c4cd58df60b62664d3851e6d199e1f7803123a90026284818708da4cac0048cd50ad2199c5ee4cbb8b2e123a5abc60d03c92c5e5ab8ae903c22c5a654c97103c2262a0afc15f05720332645c1cb147d314e130825f1f8930be12b82531f892a361988a8c83d30ae40f44bf384b252925e0c02f19751b2636481d4975b059476d43ab875631540bc49258ed21dec32b8924971317346864b878d2a4392588c25304ae3f2a55cc14d02ba3c62540c17517e525160a681651f41214e45e86608c8714442cd8642900b040c0d3476d83c23fe239ac7812835190e3ba94208b9315bc27a45b98ef2506a2b0c76d260914f612d8e1a85bf164c16f44b782ba0534788449984b614f2171c16502c63b02121cb87185e30ac3048b88835b05240ae8165029a37fc72e8e0b05921e044eb8df1230d03de07b80a3016506160988135000e02e6222824a816703dc75680b3096e00943ff80b910a6009425b8ead01ee1ffc4038561005e08bc8ff83fd21c642cc23293cf28321a744a58db50bfe160c87290d7185a144442681ad212902e63ff8ab90ffe0ff40c285fd07ee090c21980b902e2425497a8fb284871ffc40390e3005a158411791ff216636d423293cf28321a744a5858321ca435c4268511035b05fc4a28642830b05246e8882508ca201207bcead016612dc01280f70ffe061207bc7ff0e6a03dc73687ff040e00cc44c84b307d600f496f92c113fa0b8c16781ad1f664c0c04182ab1b6a435c84a880716da147490990e2835b00f4094817b240e029ca0f40f78e6a00cc44c84b30ffe03dc71c81ad1a2a38540b880b722864664077832d0e9a357207bc03301820ff42e485b911321ffc1f5803d25be502c24c8219042620944fe80f71f664d1c0c191dc81ef3e0c07b941f093e090a412c14d02c63e0a402d14313ae4ba49fa40b995ee0a6459f860d15c502ce01288251d5a02e4051822f28d2098c3ff80b3150220140b28f649503098c0ae80b2900b1ffc4028f5081733ab441287ff0172061243ad373028921561cc80ec90a72eb47ae4825804a1cd63ff8561a51e3fea29ec2571bed12de25b824f004a1ffc39a8ead0ac214f4059c7ff01664a9486788250ffe028c859482587fa1ffc9f2822f00260acc1a285fd08ca4f3ca0c860d0c16214c1c7829f04da024c04881b71049214e9fa8aeb0ef22912402c7ff279e50649e2894b0d3a160c7b68f691b363dba39ac4b70ffe3ab40c2c1851cd916ae1168225060112de02384b7045e51a42d544b7896e011a380c18324164fea25bc0b90b55090e6988f830306143496d8134840f058c0b29034835b058c71c40b98ffe0fac1fd84b310a639b2012c0b9040e00947ad92a5219902e605c84c30486081c01281ad100a362442a873504ca1c0431a86590e9a1dd40518dd120463fb425b90c690ab028c7a748059b12095c66f41ad840e090c0d684c28e6b4a54380c80721bd02e6012820709861ffc7ad80b91cd512fe13284be8987081c77942439c52081e54080a31502130c012820704861c0439a92a5215a4a9462988048e6b3d244228f568e031c0495290ad254a50648f18b2d04ae409a380cf49049e08e43808661002643dc9d491a9053e09b439a884510e91cd6596839d070e051466e4701908a094c7914243840e2a042618bc115161cd46c48855204637441fe88991fce201c15c90b50c6a4f7432c908128a21d34121870090ab226425994190b0634443ba941910aa01742cb948f100e439a39acb111516093c6c492950cc237043ba87349783130c5408a8b040e00946458ca9100e3d4c31a93dd1e8611ac0248bc1260612047a64ca9913212cca0c85831a221dd42cb8f609917316c6454c53a7ba201c868424384860dda103ca81004a081ca368e971d36164c24582e108be4f7474a48398b2605946fe42079502130c0128a8b04722f6c6c482071d3112de15c8abe840f309c44c84b707fa1bb4291813707d63b9475f8c9d193e3ac4664894b039617040948cf125f23bdc231862f147e111c19988388407080c10383009503314c5408ca9269251e205cc3eb113202e41fe4a8198a6130c3ff83eb19522a0444c83fd0172201c6c082651b1239bc7118e310c6a0ae40e581690cb207943a68775284a0f5c7384d81a52a39ba540cca918a6130c0129349049e3624330929517961dec5404ca998a6130c0528137004a380444c92df28160b8c1078ca925b23d12645c2571e39314e012946f004a130c6298e991bd622642618d89004a0fac6c082651915360644c8d8907d6198494a877b1502322e7588ebf0572072c0b48bf698a7314c6458de11bd9322e1278c8b254a094c7598231194f004c15994a89917093c330874d0cb64ea46458e9b04ae) (ReplayFast.packedGroup 6 0x17747318265065e18bc5db8b3d04ae408c0b78e0b0a06111a0f7c1ad009611a404e82b70912025c02581ad056e07bc234809d19a2143c7128253013a39dc245858d1d6a39cc5968d9b191647cc28e819b065a3dda0f7c469013a07bc244d38d1c8507be1188033080e198c04e8cd10a1e122473b41ad813a07bc0d6804b08d217549e28e468bab122c24685970b1a1a4c6648e890c8639f20f7c09d0cc6101c04b804b035a07bc42785d518b62f2a2eac09d0cc6101c04b804b035a07bc42784690baa22d46c48e2c916b122c2c185970b1a2a0481886431c691756234809d091626042c185d5113212cc6888dd90eea38345bf8e2a909f00cc118848984ca4abc31b81f103a217ec91d41ef89120274724852308d222d20d6c04b012e101c331809d19ca38fc01981ef086e398428785dd1cc609941978bb704ae408c0ba81ad16790cbe8a48275a2c607c20f7c033013a08c43ff8e631b1209948118dd903e2095ca0a8e0a809711a4025938d012e07bc01a80c1080e02741979263080a100c6ce8d9f1b42133413a887f27390cbe234804b271a0cbc46890ce89472f6c966432f83de498c04b41ef83de0cbc9a6905e865f025c0f7804b094611a49c6832f04ce141c6c48fd70086094c88880650d2a083c8368cf129410cbe02581ef094607bc04b809d018218bc1978c2f2222287c4ce82750cd64a147e2432f880e198c0eb803304ca08c4957832f109d14f60a68f8a89472344830404b83de025c04e80810a7a296402584a304ce0fbc02184690cc6362494c865b165a19849d4873b0b5234141298d3319f21034271866b0cee4eec8d68bc89a0b34246828d028947030425190229a0700d420284cd10fd296620381d7065e408c2838885269a415229ec1ef012e2964681804b0a7a18bc021846907da111c27d92631a2a140c02183ed1fce322c9ca832d014e474c7cf4d1589f63fa40e58c8b00160cb4053812f23a63e82681d34d0a0e42c252cc0972046296406084a39a0609d612b804308d20fb41978cf9081a44a403181cb1a66322c38485e1042a044400582750662128c9c54a59a046075c197c62f008611a412b8a59269a488c03187070bc2044488f8275065e09225a2c89909664b02283c23128d107be2838b45066618bc021846907da27f422392230e0e13fc0f78fe8968b075c3178043012e030423483ed013a06044fe83fb07fa1bb49a6922319f21c1c2ef92fd1a2926262918bee909f07c49ce863703a22622283c5230c5e010c04b80c108d20fb44fe83fb07fa1bb4223922319f2127403187070bbe2d14088884f0a0e4c6268ad31b1689012e0258fd299cb02740258e20848f066c04d4097812e0adc02180972601073628e819b26fd025e04e8097039a091c7354c6999a211a49e18e74848f1a4c88841cda69a4e147ad409798d2091c199866308d2334404e81cd091a1a547368231013a099433093a9002643dc8d4829f04da025c67287751a4d339673d8b2d02fa33940a08ec298d709943304c69848e31a46354cc98d1e1a4c7424c998e9a14e2635c469013a04542ea88d11cd9175604e862d0baa3902634d385269a3d6c2349385271a31a44688f5c98d308c4132866100262f6ca2282ab23520a7c140809718d24a7c9b584c91ead31a6118826500260acc33094450e9a4ea45ed8f391b1232649578f271f9e35ac7874247813a091c6358c69197b3c7c9c28e20916b198c45a4c6b848e0fdc635804a992f1dd46884c6b848e31a62348663013a07346688333116b12342458e6d1cce349c2c686431cd10cce6688bee848f091c04e8e23270a3c82123c247116a0cca503c20f294122d61298469091a267442cc66b1a65202e05593949013144492248038526026a35dc74d13310cce19982468ce314542cd854b0fee13243ce86da848f0adc1238469013a18b69c68e66893f4c7c2604247848e0adc316849e80131634004462d88d204542eac3ef013a0204245894b0b0639a46398c6f1ce2120c2888775258a152c31b84cf09924b1a24fc09d1cda122623488b485b70cb40a342b7813a396a138c1cb236e4fac136832d1b9a026a123ccc91a29076631781cb1aba091a08ac597091102c61288b7e8097413c698804b0162045406082b7026e010c060846907da09c41fe83fb0baa170425a922319f2018c032870703b109c609b81ef9b16010c23483ed0cc6325c31781cb1132111c0058ec71916488c67c849d01fa018c1fe827504e21cdc2ef81170baa07ba15bc04308d20fb46c98d9521760ff41fd85d50b8212d49118cf900c601940ecd2fd09fe19c408881d90c5a449400586bb0b12202c0c38568822b027472e811508d20fb43178253088e322c27d8503065a36d47054115813a3974811825d08d20fb43318a070c5e2dfc64584471c160cb427d82da8163012c8278d31022a02c46c4804308d20fb429e862f0396002c2238c8b025e0cb48a18fa68163148c06082b72046148c060804308d20fb409b83fb07fa17542e0922319f2018c032870701610ade811804307da364c6ca83fb07fa17542e08cf900c60194058c49b168a04440ec88592632002c058880a822b012c698809d1cc604546c49022822b027412e8b7f056e322a025d04f00960454199d3851e91045604e9476815b14740cd81408097413c698804b0086)))) (q (q (ReplayFast.packedGroup 6 0x5fc0d583fb193a2aa6232809304ee36e2261c257100d0fee15882ad0a2e051c0bf80830c6a4b5c240912d258a0fa455483fb1556130c1fe85cd2562323a555c63528750fee36b86d30d8a1b6464a846507f6122c2598c66955332449b28d34823f099408f4aa7855a2a9c554914319c12aa615682b1191232cc23280830a2e051c0bf9365012632e413b92d7199d2a9e5538aa9108a367a554c6d70da61b1436c8c5919123234651802d0106334462e8c94954f121c4c4c05d0149185e15682b102fe060c0c68cd7166a352a150c2ad0562339c59a8dc2823f08bc5e040af813a252c0578c6f07de020415782b10542015401580371a1a185c291809d05e60b941f78081055e0ac41508055005600d408f86c50db22a3426d8679131236a233cc42107fd185e04e82f305ca0fbc04082af05620a8402a802b006a047c01b8679151a343430b8989806e1b1417882e50bfa1ca411e821713112a360898cc093132aac553860b155119e61f78081055e0ac41508055005600dc01a8487198e370c689811325ba00040af80671a52085c6e7886b1b12375c0d68dd28c2f0fbc04082af05620a8402a802b006a121c6cf8da90a2221ac6dc8463035a04546d88dbf1b12166c3ba86610a9e141667a81768543027463783ef01020a8401a91d50076358c22f803505560ac49c6850501da043c031450589a2367a150cd6318d24e1466040af9296027405782a10a0a185c4c48c770ffe313c63d4617855a0ac465c8d6d254a35a428886790c2d26269c28cd113123312282cc63196a4e1469a42a1813a0fc404082af0562015401580390542350404e83f101020abc1588055005600e42438bef0a1e027417982e5023e0ab463d8ccd02ba1414089826319ea05dc6978a8d19e52fbe04e826518de141466046b58f021ad2150cc771a96331c3ff850504ca374a057c94b1a820ab405791430542148c04e861718ee2fbc6b64617813a148c66e861707d61444627898919b605341fd84b318ce122c2318d791b124a5468e824f01e5319e2c185970a961dd46be4c4f813a121c63f8c6719d2117c6968c828c2f35d45f78c7a85430ab40579143013a020424382ef055e0bcc15883f108fe0154015803319ba31a4150828524b2069c28892d71a2e24b46ed85e9250e15e434042a19b720fc404082af056201540158033055a450c17782f30542069c6e98d1319d6496414886170396094c6e28d28854336c42318643091a1a546df40af9a82339404e8c6f07d60a841568d9f0b260594668938d07f610fc23184b30a6a1d346788d6d189e35d46f0866119b6093c13380af1a3933c63a68081055e0aac15883f100aa00ac0198db9050a49640bf81c3038a043c1ea80eb19e2374c6898b33251e373a678c2ad055637840bd83a304ce36c2672c487035a33943ff8d4699cb027436282e5055a164c66e8c631a9635546f08165050a335c2818f71284e1d343ad8d591a360f8c3cf86810fea176c394899d0bd234d266ec4870a1d31fe04e8c7f0096319a664c285090a18d43414c69813a31ba62ec2af05620fc49404c5b87e20abc158802d25012cd628e8146963b2cd41ac8b1c80e705cc62d406b80d601cc8ea4c5b8a2e1ab25f2c2571b8a001c62e4bcb81d20c740774bb784ce08c4330839d00252cf69b5877b0cc12c06131861695030ba417a83e6835b23440d64a41842e019a517c14d1ef506b60d6804b210108b602a847f1b9208941168a2e928b12cc2004907816e0cfc8e947b182ce33720d6c1810c4e2cf401a9263035a07bc3d8949717ca408c483894504b6098c1f8808100aa475423f8dc916020364a34834503a228be99d8802920f42c46368fe68f6301541f88081016e066c8c0802b065a072498842b7852249620f7c03503ab108420141ad83022cf493180350c4e168442781ad03aa25145db868b18da0adc4278627148207bc131825b17850ade0bd8b4e83ab027402a847f0cc60fc404080b70056458c20e862721621a2c63681d502ca42b20eac84f0b42189c5f2902302de452c4839169230e07ba0d6c181167a498c42785a1006a015423f83f101021084a19841b145e17b42f3802b035a25140ea82b6835b015423f8421083617b42f383f1006a020401581d52046198c52c81ad1501075628381d4856f168401a809d204605ec130914b15f6133414882b6835b0fc402a8035010200ac23f84210836179c2f6943323aa37240d682f7021a496414a81d50f62141c38d944b28a52ede7d290c116ff1424995846d24d52cf63ff904e8e431fec3fb87210f460c02559c26323452a0685f8bab218929661309470830323440c04a1f94b202fa15bcb8124b106067a48181056d213e42790ae8beb16c42fa41818302287c089815d26aa12cc31390b10d1631b494f8fe6943f027472d8a1f1e912966368863e943f012c840815d02264d540c08421116b12cc1ff484f8b1242b20d6c05508fe37241f281ad0e421ec63d887f9050217561e89258830323440c04489856648f20f7cfe9103e3faa0c0c09d0302396a0e0c4d915650606827809d030106b699183010502026a04bc17f069a0702025c1ad0096025c0f78469013a498c31641ef80960ada0d6c1ef035a012c04e8c69080e02740f78437035a012c04b846907da198c72e8ce51c7e39840b280330a1e) (ReplayFast.packedGroup 6 0x50742ae848a83d707ac18d4d6d8dc2182c38a4d698e821ea26aec3eb1215356625d93f89a97107c7284d47810212148984d398d862cf23d1c7a3079a15fa406d3d7101a3aa2084d18b07a206940d592310212051269ac32318bd34c62a383970f1134be2e985c720d134b61f883ef087134a61988f8e987b3f141988f729727476c82f46d58daa1b0426b4b91820615c40d34b8f8c0e2e425c6c3f11a5118265c68609171e18045c946098c1e182461e4b8d8c2218143058b8c9a5311cc22d450b905a142a693c615234d1a8e33486a2915b19b4351c7930d46220644088ac871722641fe848d07164f6268ec2172815346e31a84812589345e342867f041217da68ac0350805344e0a691b8900b04144024bd797461154a1d4bbf8b322ef623a8496909712cc46e438b99720e2a144c289220d1aa63e8835307b6212c35441a98c1e07840d4431b863622f25b4c36b06ba2f5a5b3cb67177a2da42b18bc696cf2efc5b3855b16d52efe2ae855f177d2f7e1a7836706c22f7a624cc5922b2312460a4d098c0e4442682d467202531663c78c5885bf00dc16f4d01844a494a114c229232533e605b935099ef14649974cf38dea371a48fc315123d042e085933899e311ac9234ceb82ea4b2a673c0832669036601980d899cb11549ab4cdd8e82116a66dc0b726a208ca669c79b0cfd333e024879f090219fc2ed840c999b11bc22380052605331e1f692ec998b0564238818324dd32e661685ff07f932ce2f781388a4f149c5f14caf90d600340ea4cab904e4a32226c44d0cb1329636a86c109b5328e12f8c958d1a189c9e94c8f88565012646c4d1191300d45be4c83884a501263fc25b28a931ee20b8c77a8124a5a634c16b0a69319e96980e698c717149f64c5d84b6418262dcc4922b2312e6248c4a98b3316c8ac8c4918b1316e3de87c50f6e305a625c7d1189531263eb87c1189131663de87b5182531263e68c4898a3434c83284bb1ec1313e17986d909e9241e28b81710a9919ee33d82090be914862908906987702dc6804a8f951e26625f4cf770e7925ee28e808307e225ea5e0d39125892e862cc91ba96ef00342014b75927e4f3a5b2c3e30fed2d860cd857e8c8f486c3234b358b3a5012561c5990a221e040ba854e954f07141a9893c8b6708142d985f6951f05d405b8ba122852a1e04e80248d971bd49a741a98f9a06a235ec7070b5a483a119c4d9016e46fc35e8a8f005e1b2c071811b060208cc0e881f28d97136405b8827259e461c26b84a9150d1af635e86ca951f1b6436284d69273055c0b48e8e92632d845af87bf169d24a6494893118161f1461d49318f861f6c60c49298fae1f543de8c0e924f00cc16481f48b0f161c8698585216d161e2c3858b215912ae86d90af0b22432a09cc6370b6d036e084813901b612aa41bc25b100d199e288928b236a2132323c3ef279112be3ba93cc817f12bc08580be8c2f00f441b45658dea1c9a287c06b1a71113e1e283bf0e95108e34c8c6d08821232157c05508fe106a150c265036708c4009413d8c6a4f2201fc03f108504c69c0911080eb000c5f4406d80ea01b401540af806e09a48754087810e06dc0d78b2e810f2b0c0d98a8e80d702bc0358087193902ce34c848c810f0bbc17980870252068c0c1848726ca04f40598d410262358a09ec08703061aac6374087810e0124232808f010e01241f6817f031a0abc6708465055a0ac409e8149011e4c0c0bf850f028e108c1504087810e2064637442389f6164c9a9926c810f11940438423089e023c0bf8564889f113c2b2cce10a1f0ab41589368889f013c17782f3055a068c041813d228631743338173005e35046908db104c2000c6608d211a1a174c0f44423810e119415682b119b6020c28b814702fe023c01d866701ee34d2043c465055a0ac4043808f260605fc493817f055e0a842328ce1009e05fc15682b10106051c3338c5b09f6147430b8647198d0abe15682b119e62cd46e940878a1e36c401d800308ca0bbc17982af0cce108c227808308b210640d18ce704b64d8413b85930aca09b40438cf7127233ac2b68684855f11941578d4724da1a643478d4d27ba3552157c2af055624a42e98931001e020c669822f03e524c662e802f1a1924a60fd8c5b1b2e0fe2287c03b090e336c6ba80830cce143c69a492799b62cd46b64071839607a2035c0af00e201ac64e4131809e199c211893080d7053417782f30252068c232818307f601ac133808f000204c41988d2080d7060c232814d055a024c047826d000224a4098823f124e01ac5b246b582ea1ad21fdc48701490b7e13290ea80e302bc55383fb00e233840ae817f01820ab4158813d028e05f428e826716ea328c65282df12792dd627d815d031a370c2c98aa98a6a0b7e3a68ba680e32a9c0388ce1027b0bbc17982ad056204fc9b986ac80e30574060848705e20bbc15782ad056205e40be808304ce04f40a3845109f6147416f828b17821194047803b0056099c5d38397053e01c405242df84ce121c17793cd0e9a1ddc62882df0b4a071429a8b7516ee1f146e5413d84ce020c0ae82ef05e606ac09e8aa90c6a12049628d9f254a35025f7c7d103892aa65548bc1855a0aac6518cab0b26118c08a81c5195e0f543bb83a287f702bc17782f3055a0ac46708517028e)) (q (ReplayFast.packedGroup 6 0x174291848702f64e342c9883908c614d4148902f0e9a479c5ae843d01c516be4b785ae983f1f9c3d54c1d87260f9a60dc17327312eee22a92f126792ed620f923680b301642f8841a976310bc91b4b9d8c6a4fba5c7c68b18d92e2624a863508ee0fbc43c865b0cb2003c133829105320ffc311873b12e61a143ef928c959f16445674b63887a40ea192c32522892d7631a85a121f216a25adc2a3076644844314b4b877e1fbc1c083e696770c8c392498386461fc42b2414387ce1abc1df8142915f0f348e148638dd60d9415d40f1863e1bdc0788a6c8f2b1bd44c143bd871e33ea103c563077a081c3ca8863115d238e37b88e2951b1bdc18f82d6941721c441749e59ad246b432e495f81d203b4164817a884f11cc21346d98e9a14d236bc4bf00b6350225fc6c701421b5c660823d02ba1b6401283fd18de12fc5c446d98ffe36c236bc6d700661b1c05086d8913b17f401246d9804a4a3c68646d7847a0b94179895f024a3612366c54309ad136e31792e488af0a6c3fd42f18c4e11c422342df84ee094c8de405b80b608f605186c680b731bc11e86c7014236a402d8da3128e327202dc42b05e20bcc23a84970b3a115c02d86c505ca1c9c1f78c9d1ac60b7c97a8a8d19c200d404191d488af1b141728727193a0b7c0f78a8c85bf00f4030820f0c450ac627e85850a69090e3cf9202847b2cec0358d830bfa1b5c36282f105de0b9436c82f3055a0aac1588125048617dc3668473083e125c2c1823d002e003c041845708b210645be81a3189e12cc5df856d09b61a140738291052a05247bb83a30e9a14e46cf423d8dae17f417882430bee107c36282e50e520fbc16f91d5006e08f45c242df8dae17f417882430bee107c5bb42438d8a0b942fe872907de1b5c36982f1113a11cc20f8243082e106c24b8293047a313c00b856b05be15b422d86810c7d227636282e50bfa1ca44f282f3024a0fbc17882ef00b6475404181a316960a7450584951139282e5078a130c0a282a5a5c6c505ca17f4394860893cb17f417882e5006e279411e82429683072c12991169677028436349e5885a10ac17882e5006e08f44f24af998b2316c60d49e58bfa1b5c36282f105ca107c39485f70c1125de215861e90eb015423f8b9c8d8f01ac6c1452f877203d441a452d82ba3cfa1efc51d1b690c764f2919085870f143d64227805e089a0a8c15102c23c3a071c97701c614c42968c2281c7307c2978c1c80d30c74034812281af05940ae8f3880d30c7457c8b4b00d2035c1618b5b01c60e341c7837b063a0aac1ee8b41170a0f7c5928af687bf0f7c43a42c396b62d2c59d8069063a0b0c9ba82c9053a096c1c786c705560f745a08cac8587059412d80e3167601a40ae8f6505920b0a5add4b300d12d0e22c915a9683188c886861a8aa70f0c04e81a281c701a41c8855301c60e3c97080a30aa214441f185a6844f089c0e8455380d20e3c1c8855301c70c740718122967701a41c683910cc12c967dc81511f612c2648681fb005523f647e88ff0055220632488810d3d2be603b812495c707e466f4ad78a2e152a363cb411675161e0e986da895712640b3814f1f15126680881511ef50e1670781571c650cde12b833686b7161c2554315804a3b62169c09d150e3b4a0e8c1d103e101a65a5804500d10b460fc836881c307e466f83150dc60d6a06fc16b1e4d01a659286c7063a01a437b82d305a2037c0709143070a0a6c14e862315c63fe21c2cad70c4608e409242078ac62be2070c069070a0b4c16880e10802037c37b86fb164a0a7414d86230cc23fe457184991762081c5dd8d050eb634ba24cc49917692b8e5718b3b03be2bda477d0ff0c450b4e03482cf26e901a618e812505362c9418e82d50d8e01a48a191a505a60e145848ad711dd2c2618e8b09045e188a584c72711761fc42a94ad7829a058c7c049318e161c343f948ef852a2c7c584823f15ed01a618e82d5234a0b4c59286c700d22c1c80f8761078a0f0447792e1013a4b4c61f893104ca028c2d486230cc24ea494c87870afe1b4431c91010d0a2b5c8768f011f7e43a43178cc492631e2436391a5203e0c7416a8c3f25a623bc1e28b25168624c45a9c0a30b512d0e969862321c12cde59b901920592cde3ab875520d524c64988b370f9e1edc5aa4b3796c61f545a94977966e2d0c2958b3891df0c745c782d280d30c741698069045e0492034cb2500d2342c6d643df813a0492034c3df063a0b4c15583e503a20b548d286c725c201a414d829512ee23ac47b823f11dd0f7e18e83df05aa035c8d286c7024a02745ad4b258bfa04b45924b5b90ea0e82592c29d063a2c945c24ae796ba2d6c573860515d12d6e3088b5a96bb2bac5af860716b930fe1e1876107412e5694f8438971f08bc9704b4b80f2310a5a3cb4b168d2d06571860f168121d643a813e9697183c3058964968f259c537860d14b51b1e18e83bf0d8e365416946098c122e546208b8f187d1e36298852f14391b1e18e83bf06861afc363878d063a0aac2d5829b01e12b5e56b8b4b168e158c5aa4b4b8abe15745a54ad795b22b5c2ad8ada9b2b1afc1a1478d83a21e326c9ce27201d25de07089769b17167490e4d7d8ea647f2667c46b283a333c27184552515199633292229af31c8c37986589aeb05940e3431ba6ca) (q (ReplayFast.packedGroup 6 0xe2410d809f188212cc42a83ef18a121562288015004e36d40b7838301dd027e6408da911ba321c44c809f0966215470c4c8791ba36fc6408da91f560ccc04e8e1890ab23746df821b002a009c9c28ab51e36043c42a4c41913236a246ec14d1902237462090b691bb0284640415582aa23740db9288990336a410d826701ed0c5622884492772160210dcc870146321c050821b190236fc1f783151afe3b6449f907e9aff00942fe8d2c996332c44b1860d14a50c5664380a119020a646d480251b96255a10dc3ef20ca321c18a82910142114c224868307ea0fc48d385f705d20bd41f38d210146255c4ef821b134534860518d2c862b34846df8c8707de17f40508c2d0629348622984490bb60a443414cb18c0e17fc4b04c8588a611243418a67051a18444b14c81990e028414d82990522028c4f98965135a36a410dcdbf03f20ec41868cb1190a32046fa846b031220d46908817251e086a658c02501ee370c94782651d71080610085fa990f0fbc1f890b700d6321c658904d1dc621143ff8d7e9bb70a6c4f94cb1a16e321c1f7906500d6114c1fa80230892334407b838b1dfe32c495b4c87a16e40c40b18c4188a60fbc22483f1013a31048268e4d0096267483f85db249531063ff845307e231042c98cd10eba4a848554c4180d635fc1998c87188135fe22983f5004611241f88d7f21564adc84f4c4188a60fd401184491d164adc73d436d88a2009c47d836d188227ea6ecca571baf25843088a5a9b9f114c32d4dcd9b9a25e41aa89b69b9b0d3c1a689709b9718341fe4dc3a81630b430183fc871711ac1c54dbf87e24262621c45304ce310a6d6c3f107de10ca6d4c3ef20c9368e2fe8438909f46cc4274b2784ee503a58ecb1d069a0d945934da18106145c96b4d8d8c6a363204cc5910131367e2a580e50a9d054e0a991b11e71284ea2f904e91170bd42fb89f88bf317dc2fc85b10f4e120434247fd81da215453641fb83f6283c3058a128d631084601407780ee471a1a0c7390de61f7c3c2430981920c2205dc1df0c9e1b9c307822111362254438888b0bb21ac41a0404d8106013405d4719862e1ff438c4d9d8142012a5b0c51d09062d826cdcef3013a39aa6cbcef51b2b02747364d938952135a38cc6e30e31241637581dd05764eb44824a0b8576282c8814d858fa20f6a2e4c10d0b9107ae1cd81ea9b070ec41ed4d2f8a22153a45fd32501350c261848912818f032c06388be9a4b239447981e11219082633f82090d09348e2d985f707ea00aa690c3b103f20c3498a4d1f8c6a19fa686c5970d3a123a5ddc4cb09a648a23b5d06b1a5e3f5a18ec78123222eec18e45878ed61df494f84cd0b0e30fa682c465091d33ee6198c350f9a302246bc8d70809338628a917c99bf1c443878416841b11cc106444b87fe133c22584550a2a179c2db801b083533062f79256995b145426492112589054e0a9816b1f5931fe17582e70355316e06582bc90ab21540744a8f806a134454746678a22166c333854a9887228432e4c41a6be45aa61fc269124d308e37c84d697031d8c3b7891a91431dac3be891a85ab1bec16a45758aea2e020ffc1ff0cee22825ffc3c303552e3e31a8d78912f13f4a4844af8a3a050208ac4af2046038c718809d022a40ac44b9363201d2e26313846518fd225e257902301c638c404e8115150d12be44b900f095e262605080f6895f225c80780a1095e40bc012928f25623f22257c0a1095e3afa44bc897205e028475f92c91f9222cc81580a31c6248dc20f934d2035225e44b8989246e3f2244bc8972056028c718841f2036010c5c4902d0c56096c0508ebf08d6103403286070c0619425c4c41f2036225c81580a31c624ac49738fc89313225c81580a31c62085c050940b1d7d240610b825f0b8e453a44bc0a31c6210aca0280a117123afc816803d260640a459a8bbf2062409c0b28839916a4d72355c627171d12be94d80a31c6106062b4826d0f1e1a1203fc04f085201fa08acebf022a406c0249267205e252c814880f205a04a631a8346822b3afc08a900f227a40b44229027251e3f241328181279d045607192a71c61038e071900f00ba121c0948115095e406c21d91cd273512be08a902b02524f1481784af0d3a1a64818902d0b5f1dd49d844af822a40ac9e2902f08fa04a4071900f07de3494690848d09224f3c23085831d7e40a40408511027a485c9a5902c83031a7434c8693206240b4257902e822b038c80781290b5e498421084871a4a34844c48bff205e118c0c08115205a40c433c9391255516be071900f02520174243901b270a3cac44b91cc82534e7c22f901b08c640bc2328ebf08c240a421f902701c6403c142925902ca164c0bf819b1efa05ec8e7813323be070c25980a71e56043c8ec40e39c4e04a475f808100ba20e40718f2b02422404089815d1172409c44c85af09661aaa41cc1291d7e020444c84b30666252c80d902907e20154355902702f633d441c46ab963204f48188981205d038e0948ebf0102349469080e3204e16bc241851125e2226425983330aa2406c4928cf726d516be4a5902881c704a475f80e3271a3df423091f3205104a601e92dd02523df40c186aa82533cac422902713ae05fc35540e387ee364c68f8d23201e05641fe88990b5e406c25985030252) (ReplayFast.packedGroup 6 0x39c296832b2852247447988b90f9e24244c185511206032479c87531e7d0cae191811d08a20fbc0148015003a009c0a2814306fa34d406b891d11d60cac584452d823a027c1f78d7f0a5a0a6c4728cb18c96193452f48e59336222e4cb87c913250e262b8918a865700a400a81f507de193c1298fda85d30a6c14e88e5023a027c1fa83ef07e20a546588dbf014224444a6896d05d217cc1c4832a85d3114c1fa844907e2222c34182e907cd36fe6df86970d3641526dfd0750d3a415a658c3ef1326244612d901491cb047404f891111ca0e4c1cb837f071e32c2694c3ef20c132c61f7829d052a2ca46588fdb187a25344a9823f129d32c634b89931953295c3278a72968f2ca41f78fdb148b30f4129894c91cb244422883ef002a009c47283e1053a24344438b3b148a1bd4077855101ad24365a38dd891cb244414e891511ca18344864c8781ce1372174c2e90bed321637c84de85bb017421a422382563dea10fc22305ba087a61ecca903ba077c4e0497192e229ec3ec8a488d9b1be43664bd594fe1eec53d4a6787a245ca4fcc32714f926be3e589e892e31f343e98a4692230fbc82f48f787ea0fc44f791a712a923362b684f29183299c3058a529117114c1fa844907e2222a431c5ff0c06259242cc70d0d4f1ce448d4499860a218a1f4c23f13b504764668dbf023a1b5c1f883f50be6027c22980230892126432d92b70cb209941f486a710b2295c300860314de460c4b248598bfe32c4302918314b51a9e127809f09321b5c1f7901320ee3fe442c88c087d3114c4668dbf023a1b5c32d8265049e196404f8499004611241fa92b707e217cc1f783e9003a299452986a7202641dc7fc906902da242c488906f02f649f467a8ed28d4f32c4305918314cd12661f883f50be60fbc69b8d4f11ee355a195d07704ee3b4a146c9ad135e1f244d8411d823a23341f78ddb190a35341f890471b7e404c2248453281a027c22883f500460074013865b256e4ac432c824f20d222f47fc874d118212644b891fd057241bc79e828d0bee0bd444686a706ea34a467a814717aa3b4a146c24f013e114c22489f90d0619fc446828f187a1a9c3ea89f6823b23341f78ddb190a35346df90130892114ca06809f07ea008c1f882e90bee1a0c925867f04da3b4c6f88df524721bec32d92b1049e0a3c1468ff9065623040e58c870572445c79e811d1c8d37d6229865d051e31026f8c45312361ce432c4ddb88a635e2642cc851bb6378e30285ff14b5376e6428a6f1baf180452b4c85919a0fd41f88c8514ca469c5a38a56990b23341fa83f1190a469c5a38dd6990b321494a4dc3942a18444ab4dbf919a027c22983ef089236fc6a78dc31b9750346ab4dc387de0fc469b870f11ef17743488a64919b027c22992af119a23dc6dfc6d7188523de13383ef0e161c3467f825318a1233604f845307de112446688f705da0be4385870d1a7a50346ab869514ee29bc3e083e713e530f62288015004e1ce4906928d0d4e03bc61e89e8990f027c64389b69183093c04f8a57118227cc6df8a6f0f8229dc39c920d231e1a9c4e14dbf94da1bcc4e1891b0e7e1a9a460c297118236d64b281e1138523de4668453013e23dc32d902307de0fc4806845f08a64abc7e286d708a20fd4011801d0892009c12781cb11ba1d3491c8499202216448fe85351ee240a42228f7b049633d41968ebb028e012498548f787de233436b8453255e027c47b8fd30cb2114c95783ef07e23f4422f83f50046112491c8fd70b22122a47bc3ef013e233422486d707ea114c01188dd247236a412e92af1b9e0f5c3a6849906f20dd48ab82b3065a05fc47b4da98b2a165c828444f88a61144191844f07cd31066208a7314de1f344f94d259a4a291c52487c9148535fe48e89150f922462692cd2514e61f5453d4d258f9e1f2c5374c93940a285c3e78a108d4f027c1a6897513b21f143eb89dd0d4e276a4b8c74d013e25c41bc89c3190f1f143eb89c90d4e2712640c9bd0f8e2722466cc810dae2332640c453255e0fbc2248cff281a355c96480a1192531464cf89930f7a265a540cc510f8a1f5c53f48cd813e0fd41f88dcf119a483454086870e7e22346c6891b05ea1bcc2fd8b0785321872540c9251bb6249454087b7053627fa540c925053627ea492c9250f8a1f44541492594ee1eec53948cd88a619644668453255e00540518dcf013e11441f780230892009c3a68925093224545408f7702fa27cc4608b07195603b2540c45107de0fc41eb8f771c5a4034808817f0086165429a80a1087e023c75d48cd9b9e027c2288023089223744928499119a2a043ed87c50fae24645238a7f187b03747bb4a8188a64abc04f8a81226a1bec47b80dd053627dc3ea89e891ef11441f78027028e3ddc47b88fb187a0a5c6924a81813e0fd41f88c51051e0a5c6c6861d150217ea628c9ff0f7a27da466c499002a114c957809f07de0fcc0138a6d0de644d462888bb09ae233447d80ed02f931461f787c507ae27245318fc503c20a644b54c41988227ec3e489f698831f5c3e88a7a91bb114c32c48558fae291a24cc45107de009c0a4885526be126242ac45107de009c0a4816d02ae4d7c7c543898c0e263a04fc38921ca027c6e7438987de1ffc832421b8662061204fc21b08a2009c04f8c410966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c1e08547147a1f6c52b43c194be1f4452b4399828627b41cc82970722050c08e809f07de27cc26f89fb188219247ed852d12aa07840ef89b7078225e2296c1430c9e454226fc3f507de0fcc2a389e90f861f544ff89f70e1a0d042b0839f1aa2096c4bc4399872200a400a839909be0e741cf81f487330e6426fc143013e310429692d309bd14b601480150d650e6614b83910286047404f854713d227cc3e187d513fe0d044fb439393fe1f0c4f9429787220a5c0a1839313f604743c4839f051e25e21c9c143023a027c1f785bd072627b43b5875320c10e4e1f7809f023a16f42968b3702860e4c4f6864f12aa07840ef83988c9f18644ef439992f20e644db45bd813e1d340a18c41013e04741f78b3725a600a400a826303e9137e014801513be18640f942978722047404f83ef052e2cdc26f83990726098c1f7809f023a14b43e88a5713860784292c52512c914b67ed87531fad14963958a108a1f0fcc1f888cc89bf027c3e8811d1326295c3278d288727027c3a68392852f0e4414b84df023a1e241cf809f07de31744cb87d71325137e14b83a5813e0e4e0a18c40852f0e4414b839307020e941e0c39914d90e961c083a50e56285a1d2c9c714be0fbc4b481e11fa90e5e439868d11510e5637a84d687030fbc0148015004e4b4c4e381f3064e1594514839511be03b41c04395846245021c9c2971336047414742978722047404f878907261f141cf829687270e4408e8789073a0e7c01480150de607d43c1873907de267c4e4839314c6192c29643938de604743c1873914ed0e460a1811d013e23ec1c8839312320e543e987c7123a248437987390f050e561c98919072a4b4c479439592120e4c48c8391023a114c1f7801507e6112401382b3072a22e40738397123a1e2437984df0f06240c5ec80c91e723c3c2818534872f0acc1c989190722050c47d811d013e0fd41f783f30e9a1eec59b8921074a41848bf87530dea3ce40648902872b0e4c48c814311f6027c52e891d0fa224521c9c14311f60e4c04f4391828623ec04f839112320e4e3eb89148723050c47d809f072224243ed89148723050c47d837d14ba22e42a18903004e005407483ef25a623cc1c0c0c91e6d0df604f845107de00541f98027123a15443e689190f2a4b4c37a8c86865729bc53b87b514e50c563df8a6e85d31be426e42bd996a15820a1c11d02860a6c14bc993051f0fbc62e414382860a3c14b8315053604743c482bd013e314417483c50b324f2a18ac2970286047404f845107de0054013839507020e5c1c8814518ba314417488eb0e7250a45cf80ee852f22ec0a1428f8286047404f845307de11242878315281a0a3c379891b0e720a5a147c143013e04741f783150892114ca06850f08a20fd41f98027051e0e041cb8561028a36a42d483ef1212059429e428f8536027c08e83ef062a08e480f814303da0a3c698891105d3261c3ea8996851f11441f78015004e4d7c0738911285223aa0f6c3912275050e08e809f08a20fbc0138143063207b418a823907ce0e341bd838f028a0a3c4728d7f04b605347c8428fa5a6050a0f6c14325a60ba404f8d25053a12543114143823a027c0a181ed051e0a6c47282bd87de2442147c3ef07263174472423988a611241e0852483db050c0a483d5023a027c1f7832304720cac18a828f03da415c2cb82bd05060a141f38ed502e63b147c842bd85d2047422984490d0618545a341ed813e1a6c0f6428f88a6112460e828f0a4907b61f78029002a0a740f682bc865708e419187270aca1afc99982c3023a027c14d829d168e096c4cd87b7133d0a5e14a8684847308e40a182e9052e0cac1918453002a1124013856501da0df43098553852a1a0a1bec45308a2112401384970b460a540be81790d0a0dfc2b881468657047404f83ef20c20fbc3469062852f0c8c04f83ef1b5216a414b4315862a1a6c3469058862b415c34a907a852f027c52487b7149e0f141f38c1d06fe261c4ea823f052a269211cc2970646050c174811d013e0fbc01480150b7a048417b80a3047230740f68b470d360af612d8fd3187a253214bc7950646050c22882970a9605d41f386af020a0f1405183150b4d0a5e228814306460a5c15e81030aa6049215ec14306460af41ee83930646050c0a482e907aa047404f845308a20fbc224832b014629e41be84970afa0a5414e8613168e1c9c341868d04b61afc3d58b6720e50df6174810f07aa04741f7858303660df44e3899b14be096c296c1e31fb50df61f7837d04b60e86324898a86fb35d4835432b821e027c1f78da9038d0af6228817b052f05bc0b883e70d5e0efc7bb4143802a009c1be829702860cac3ca80ee8287114c224829706fa0c84228814317b2009c0a086ad05d2027c00a8d250a5a03bc90c80a3047216a42698bdb12350a5e1be82e90bfa047404f83f507de00541f980271306030407787950742134c15e87c90f6e271453f83c522fe407c1d4829704c6259c52d864920490af604f83f507e6271c53d830b0f7a1b9454183c522fe407c1d4834b052e0a3c15e8969051a20bc52f881d03c22b8a1d0c09f06fa0054013898301de1e546bf83ef0742209c1ee834905360ea24c1c09f08a214b4a148795123a15443e7890916a604821bec11d013e11441f78015004e) (ReplayFast.packedGroup 6 0x2004438874f0bb103fe0a1809f01fe0d04492809f0fa22e2c50884490256184c455434182a2027a07fc09f01fe054215ec3ef07e61bd4111837d09ad0a5e2d6886e81ff050c04f87d1124a26b44a0850f14661c2407f8a57013e1f44508872b12ca4b4c18681f9138607845ad422387de0fcc2a28394823b027c3e6811d052e088c0dd88da8447052404f829712e20db40a087cd044606c44a142978292005401382970f2a4b4c0774297829200540138c6684470f445c8414587a2229a08ec11d028504ae1f783f1092a10ca08ec12b0292088c08e809f0fa205142988a22828b05241118f56825704ac9698143813e0f54620412b8292027c1ea812b04463102095c09f0fa2047409540c7818e26ec06288ca8257288c06589c2823b0fbc26c40dd813e0af40a28925052e052406e81450682088c0958143023a027c1f789fb136e41843a98f39018a032c462879513c1054e1c08392828b054c06e870b07ea0fcc1e080dd0de60d0414b8149023a11441f780270f0a1cfc0a2815d1e4e055c7874351870227a20a9c0dd0de60d0414b8149023a114c1f784490f121e0c5ec8152868304ac06e82970292005401380ef0f2a039a15ec2bd01ba0a5c0a4811d08a21bcc39c88590f060b9462f42bd81ba0a5c0a48451002a009c09582bd0f2a15440778398857b0a5c0a480dd0256005401380e70732088e22883ef07e6154437a84dc82a3054453987db149105463e887d3148504ae96980dd8286027c62082bd052e0e2411189db06a20d5c013814908a2051404f83ef0a5a0e6c06e89430256335c42c83910df60542111c2bd06ae0e941a0822305561bec42c42bd8286027c620814313ee0d5c1b186d710b21bec4f682bd0c1e180447b434186ae0a5c0a483ef002a009c1a080ef0df2350442c43578286027c54089f3013e050c5408357013e050c5408a6e82a30fbc1f98c2302a10e4614b814907ea0fbc00a83f3004e0e442a18561138a03bc51280cb196d0e6e14b8149023a0fbc00a80270f120e442a189c501de28940658f2687130a5c0a48143023a027c00a802707122a041cd84df06da1cfc1c38b9f01de088c53744df813e050c1c48a8113e50e6e26f92348713050c04f83f507e645fc1c4839b12e227dc4d789fa87370a5c0a4811d08a20fbc00a8027070e1be4077854d01ad0e2614b81490282442a1b1c09f02860d8c620414188a2009c0a2838902810db65ea87cd0f822a0a1b1c5fd06c60d0415e43578f8229da1a0c11d070e0a5c0a1809f004e0524228814507de0d041ab839b18ba25e21abc16307de28ba1a0c2ab0df62164013814908a205141f787c113ba0d4451782ab0df621641f7839b18ba267a15ec2970292050c04f8015004e0af407786f906ae150c1a083ef13d21efc6a08d450d4e27fa1abc2970292005401380ef05d31be41f783f309ad0af614b8143023a0fbc1f98223136e0c2c37282bd0f120d2c56f88951056316c64289e0857b027c0a182970dae05241f782e913fe1efc4f4854313c2032c15e8f2706ae0db44e642e98e721c340a4845107ea0fbc1f980270ac2246c37c89e10a9a032c06e8f2702820d5c88489cc8447027c1f783f30f821f5c174822307330fbc06b829684470a5c0a4809f08a20fbc2a6852504460f5c7934223829211441f78027073203740a091090b7a088c4da80cb13a1088e1a882228b7b24ac06589348a4b11440a4854d07ea0fbc1f980270efe0af41cc870d01ba45fc2b0814119ae250409589d8873328ac06589c8857b0fd41f783f3196e0af21b1c2970292050c04f83f507de00541f9802713ee14b41cc8543144a0e444e280ef06c6032c65b8cb50a490e4614b814313ee04741c383908a4b158479343878df61cfc1c387848723052422883ef004e05144ed8351145e0fbc1c8439987de0fcc611811d013e0a5c0a189f70a5a052422883ef002a009c5378a8127b6037437d814101de054a1c8c39b0d2905465128149002a009c4e280ef01960fbc79c814908a2009c0a2815086831f643eb8a42852f0d041cc82970722050c04f852518821f5c3ec8547148514961a08399052e0e4404f85250a8e14b62de8a468a4b0d041d244c19882027a1c0c52d0fb61f14527434187020d04014801525a607ca1c0d2d3013e0e641078525124a0d040eb82970a460e441c087d10fa6270c5218a570dde12642a2850f1062288c5198857093613021cec029002a07d21a0c29707220d041ce8a6d02ea2a321cec34107320a5c1c88143023a027c620809f0a8e0e7437d919709bd1a5662e89968683050c04f834118820d041cc82970722027c2a3864f8b7a215452145bd8fb61f6453744df89be293c3e08a4689bf1f643e38a7e8683137c1a0852587220a5c2a38399013e27e4292452d94ee1f1c521452592ca1f6c4ae43c18ac20b9453e434189be1bcc1c882970a8e0f041cc811d013e0fbc1a086d319fa1e141cf8c3c86831bcc38583f507de0fcc2b0891b06821cfc64081e11f8a0d344ea87c713b9137e1e084df138e285c292872b12d114961cc8305023a027c1f781e11fb614947fc861314e629a4346917a8a4b027c34b8a7289bf0f041cc82970722027c26f86e70fa61f4429189251386290c28781e10a8a28cc24c8a23093620c442b84c089bf0e6404f87d10a490f061cc82970722)) (q (ReplayFast.packedGroup 6 0x181c35193d9214907b650881a9142e02ec50a80c50fe2277c3f28a190e5e0ed42fe87b30b06114c22483f111ba282430f864907021a144d1866d06f64f6485441a98176285450887eb013e14c450c87c513be0c8c14a8b4b1346273c11f829b12f902ee4ab8a110052005438986110c46282405d8a170352027c3eb87bd13be28641e281ed071326e4110c1f30ed906a650887b30fc2088450c844f11260fa450640bb9412284430884530e9a03143e4891f0c92196444f918d0aea1fa44ef81a901760e244dc897d139e0e0c9064575942228642278209141a19a487945538e2a1b8c26d8a00874b17f41fa83f1074a2432298c6f310b20b9617293aa8a5b0aac37d86da8a4b0d844ba44ff8e721bcc94e44df8ab628ca1afc34d111e408c81688430d1e0d7a1a8c64f13d227dc3ea89f282a7054c1a84315862a1f0c3de8a46862b0c5452144db87de0fcc36644c18fc62a5a256c6f910b112663de87d5149d113e1fa83f1041217ca1c7c44f071e29da227c66d0cee29921f4c8730cd222a21f3c3ef07e61bf426b43c189ae286a1cdc6e507350ef61dd81e1138619244e343bb92d219244b2420988a60054011801d0892009c1f882091a4619fa1d2d1a707490ede385870d0fe90e861d08a6f074b0e846eb8a648743378c460420187ea0fc4100439d88a20fcc22483f109e613dc086857e87370c2ca11884081ff03fc06289fa80fb01f46964399872e266c1d08992872f32c465443958cd643ca1c9c3af0d51087e9d3821e8723157451c438f8cd629aa1c6c66913550e2618683af06a636121c0c5fd018a1ecc1fa83f1172e198c50488810f250dfe1d7835307b50df652b860714a50dee1dd88ac86db11549de414585e605120a9c58302a50dae1338a2686c70fb426d4357885a352a195c36716d10c663e28c4a861314445d042ef88ea362a143c0531a0108a61438228857b10b45f642a9895a15d202cc47d00b103163a680c4852f10fc27f428da8ca1c82138c25504e107a612c8d9883c711f4a4941af85524cfa0a8c25d03d10516175948a8287096ca57414188aa3f3a095c1672231047612b8dc481d30fd41f88d26818b027c07480c51a49042603c8434818b03a414b8143013e04741e2850f028a1c0c3e48a33018a270c0a88a3b13b235fc0a082a50256236418b80f9035e25045c585710cc604240428285053a0a344b281f9076d04ae22882230aa250c2062c12b07de0fc406284950869031604f81450f92031446c8079025503160a2830b0256027c0a180e9023a1f2414b83c503c60f9c1a580c51056225456f85fd0473114c22883ef00460fc41b980a3086503161f78913061203040628a23179a35fa0f1c145013e03a43e4829706320f844e1811506d60a6c4724145813e03a40f1828d14de050c08e829708a605120f1c295052d04ae074812b14de027c0a1811d052e114c14a828d028b0a6c445865d0c9a05141f483c50e8a0d241bf8140828b4834816835d13b504ae04f87c91421047653f87c914ed03a614b83230e16050c1fa83f101d2113c1f382ef05ea0f141df823912364b4c4e489dd0bf61b741ac8a190e560512074c0e9052e0c8c0a1845308920d2c08e812b0e56184c96987270dba1afc0a283c50aa6307a0a2ca7712d629ac53189c90c920c1c0f08a0a823b050c50c870b01ba12fc621811d014203dc06e411d852e0d2c38580dd097e310c14e82bd052e03a408e8451003a112414a80a50536026c2b881450b4a1afc2a88b3b077a17f44be89a312ae078c4dc42bd81ba0a8e04e80f683c70c1c48240e9813e324c06e82970646027c0a182a3097e0f14385845308a20fcc22483f101d2455478187270c261afc16187ab0afa1a0c081827e81d30a5c1918565013e050c15183c507ce00a400a802703c60af4443838f071a186407481f115190af64de87cf1385078e15982970646027c0a182a30e160f141f380dd097e310c2288015004e152c076832b143a233c52180c906ae1e343a98909183a0af41ce8f2503c628f21abcf650683192451e432b8566005401380ed0f9e288c19588d8852f03fc04f829713d21f3c4f94297898203fc1a089b70dd627cc4ef812b0e5617f4309895513da27bc18381e103fa192414b4341a5a61302195c52b01923d5a15ec9870f9e264a151ca770f9e293a0a8c319077e0dec1f341438286027c3c781510655088e1f783f3114505463de87b714f5050e04f8029002a050c0a8811d05464b4c15e89c70de245542fe8223142d0af604f8151023a0a8c37487b7028600a400a91550bfa2844111c72b0c2607cc11142a394521edc51142238f1e1124229867f013e088c52f8a73138e25a453481e10cd23ff2111c7050f6e1cbc4e18a5712ca2994151830703c216b411193b91466126c400882910da0aec3aa85d88447270c2598015004e03b446c80c91e4105460a887b70f72290a0a8ca730f8629220a1c0ff013e27ec3db89f281ff0f5404f8c4101fe027c52f815114e6047451486ed142e04ac39585fd0c2625a49698a69061a07f44e385ad03c208744378397102d04761f7801507e6009c3ca86f50aca088c18f8c8681ff027c0a880ff023a050c15e809f0fa20fd41f889251446295c287867d0dd228445198a650e561c2424d88630b5a259496989c30546078424c8829105e) (q (ReplayFast.packedGroup 6 0x3bd2062c09f003a008c3ff84530cb20fc418b809d018a4252111c01d07e2114c04f86590ffe42540118495062e0274062d3651de9008e3ff837b013e081c07f805f0e36114c32c83b708a20fd41f783f3004611241f8817f018a0c443fb917f05e613cc1b4837312d2254c111895906a6374c26b84dd19d640b21b4c36905e60c443ff809f040e114c32c89e90aba435a1b9c30d07ea027c10380ff06f6017c38d83f306221fdc8bf87ff076e1ecc25f891b0e5a0dcc1be835307120dfc37388e0871306e451e437d813e06e45244373837227521b4c37b013e081c07f805f07e60fc417984f307ea1c6c18887f722fe28cc4f18a3512b628c44e983b3061a1aa2179c207013e03fc18887f702fe0dec02f871b076e11441f9844907e215f43ce84f705e6246a188c09f040e03fc02f87e5018a05fc3ff837b0e36114c32c845107de0fcc224831109c6160486b85631456135c2cf836900390c462c1837b013e081c07f805f0e360fbc1f983f106e616742cf84f3078103161888583018a0dce1f88453013e19643ff909527b242ca188c3110966027c228854b040e03fc3fb87ff06f6017c38d84530cb20edc1f983f1219e36c448d879d09e628d42958a2c862305fc3ff837b013e081c07f805f0e36114c32c845107ea0fcc224802709c60c443fb857d22fe435c0a381871f650c46188852309c605fc3ff809f040e03fc02f84530cb2114422487e50b02435c2b18a19092a1682188c4e3096605fc3ff809f040e03fc02f84530cb2114422483110fca160400e849506d30c5c04e90d7031a3bd2188c7ff013e114c32c84510a96433a16ec3f507e60ed41d78a7722fe2762168c2911351017e1bd85fd013e081c07f83f507e21fd430e867d00be297c52d896113521b7c0fc82dd2329017e1f883f5013e081c07f87f506f6187433e85fd00be1b9c18883bb0ba619244d682d114dd0c4604f820701fe1fec2c1831127b2027c1be84530cb242ca188c09f08a619641f8909485bb0fc400e837d07de0b7202fc3f107ea027c10380ff0fea0dec30e867d0bb600743fd850f021217f422986590f6627ec4b48a7b14e6237c51a89b1061a1c0c6b686e101f20ec40fc889306d246548ba88350ba6017c35c93291ae50ab6156886314ca18344b141538622008c229845107de00741b98079092a027c32c8c63040e054c469437d813e081c07f801d092a1fea1bdc01d1a420c421b7c1e107350d9e48180c711720324479435191b219244694109892a0422100cb2904010b9624a8316840f00741038317013e114c14d809d0cba03da156c37d12c1081e04f8453053619744c441bd82263d720a9ca3d037e27b204fc2ad13120ab404f80c5892a007204fc1530e72027c172835e813f06f404f81530e1a114c1fa802308920d4425f9239114203120dec1530e1a081a0a9c1530ec606f425f835e837b0ab4224815308a2077c1ce857b097e2e0417f8da5037a02845ff42ad803a0fbc1f884330bfa0074543831683ff0ab439f835e82a7027c0ff88bb02a50d861f783f1086610d403d861c86bf1c2c379891a869f37344e6852513690c5e1f883ef086904261f783f102110c566da8a56862336b400e423f88a211243ce857a844725744ad855d1245081e25f8b80840329147fc41ff862a29fc24c8a7683bf0d443fc809e837b06f45278391129106f60de893b0ab624da0dec55f0ac628b20d4c45108920e742bd410387ea0fcc29640c588a60a6c32d8788803b02ec50280c513be28443ed809f02061fdc3fc86f314320ed4a328449092e0fd41f984bf17021d9c36d872d0e7e273c1af89b90052005400e8027037a06fc47e914d1191040e22981030cb2040c06280bb140a277c50887db013e1fec50b83f5005200541f983f11412192437381a912ae0c3430681df141a19f44d183b10d52273c8bf86f70e360e220efca091422255c30684530892176c2d681fd0c3e21bc0ef897d0522268c34183948353040c50b8a110c92031405d8a0513be1f6c04f87fb01d228342ff829313460dbc335887310f61a7a081c4bf018a277c05d8a0514221f6c04f87df142a51941fa83f310b21d9c37d83a5137206a49ad889f231a223a062c0c5052a0a6c4d1897d10d208fc4e740c5942e040c14a89a3018a0a6c1f1897d047e06a690689ce820f1634858410381762864502839d1406156c22884490af6285c2298a111412196432490d68177284405d81a9142a0d9c50c87bd013e07b418883170616277c46489b90fde088c0348a171402041c0818a03040e24ca0f6c1ed142a284450c87bd013e0e041fa83f307aa1fd42a98893113e21cc8c6837b06960d3c4e782ad0e7e07fc4dc86fb0db60be444641ff869e273c50c845308920d844be86870d0a268c504820103fe28321a7c34d069e26e40f5897c86f70ed43de83da86cf284405d81a9142a0e041bd87b30fc21fa450b89df0dbe0c4438a889f231a0d9a19dc733075e0cea1b3c299052625f44d183671b050e061fa83f10bfa18148d38a0c86f7027c3eb81ed853a277a0d4c1a914321f940628531142d06a605d83270352285c3f58a7c8353112422980bb01d21e3c33f8a11141a19a43a68a090cb2192487140bb9422160c1f88957017628540d48a17018a1ecc3f887e513be286439783b503da113c1048a0d0cd2) (ReplayFast.packedGroup 6 0x1c2c00e845308a20fbc22486e70dd61d6452b8a6313820aac18f891b160a1d2c33f8a53070619a480b409f802a1b74013801d01ba11441f783f30fca1f7c03d84dd09ae367c03e86e70dd6270203dc01500f6297c3768a2880f70054374807a80fb005452f86ef138d01ee3738a208053009c011801d01ba114c224802900f61f7c19c82088053009c00e80dd07ea0fbc1f8807b0fda031407885f30052042203dc01d08a60fbc32c90608053009c01183ef07e201ec30c8438802b009c00e80dd07de005401487df0fda03144ff89f313da03c4227820913de19a42ff907680530054013870b0046007406e845307de031c38d86130cb23504830891b07320384831809f13e61fc43f381df03520e7453b84df20b900560138023003a114c1f783d5002a0c0c186830f060a00a408180ff017603a403e865d0732236446988d50bfe41d205dc0bb004d040e0138023003a114c1f786190cb225841dd906081ff009c14c80bb825a2542014c0270de603140788728802b0f54013801d01ba0fbc07f87df018a03c42278209002a353405d8d54802b03fc1f980270e16007406e83f50ece2e041ea80c501e21bcc0148015025a451c0f9826a81e3007406e80270fbe008c22983ef0892184c33f81eb20c5031601381ff003a0374385802307ea0fbc01483f3051e1d9c062861901e20d3c80740c5803a037401384530cb61f7c1f7844f0412031483a907b01770ab414980ba818b009c00e80dd0fbe082422783ef0052005408181f1052602ec06290771326263c2ff898a8207009c00e80dd0fbe0824229865b03fe0fbc5368223069e264c80b868b202503fe08182ab004e1c2c37b891b0046007406e845307de0fc40a986130cb2410c69f8d4320c203841cc9063013e03fc82e879d03d70a4405d40ff87e60fc42aa84f303d5027e07f8291013d07ae15580270e161bdc48d872d14ca0b7451985e10bbe139427340ff8c9203fc52941df94860d045244153825a009a081c103018d0426156905e8207009c3858023003a037422983ef0052005430c871b0c2619640f98d4120c23f5448d8399062a0ef40708a5320c603fe33582d081c3007406e84530892334a063c2390045031622984490cfe00741f780bb01fd009e0628027014200741f783f1208630b476640c5803a0fbc827802307de0fc421a801d07de0fc4821802708be103400e83ef0092032a013c0e111ba009c15585db003a03741f780e103da2e046a78dcf03d61872013c0e1018e040c01385db003a037422983ef08921dbc1478b8110b250346ab80c528c9009e0118015004e136c08480ec8207237407040c781c2114c32c80c701c2007406e87770eea05f2070c01d07de038483040c781c2031c011801d07de005401380ef01ce0424830801d01ba11441f783f302a6135c3ba854e818f038400e80dd08a60fbc0638cb5196e3cfc5c08658818f0fbc070801d20c20fbc1f98103018e13740a9c4530df21962063c0c706cd040e55d802281c303842ed8399003a0374103845681c30fbc0f6801d040208846a68d4f02a6176c5378993040e0a4414d8299135a077c4b28739095a040c511831501c108860a985db160e264a100c2590d1e19a433581ed0bb600a400a820105220a6c14c89a9136608fc30e894f0e72040c11089a0840307b40a985db133e25b438687390526040c30e820084b307b42ed801d01ba114c1f7844904b20b9483b82090f361a0c081829305220802172c5db0c3a007422983ef0892418c1498682851f00741f78d4084b3007422983ef0892372a11fc023003a03741f78d3d092a5192103c023092a0d820a9c24f1b9e054c1cb8206844700741474207803a34a20a9c1ed049e373c2ed801d01ba0fd41f783f302a618741038d511aa61d9c816825104623f6a103c23104b2095400e80dd07ea0fbc1f98cfd1f8a33fc3b341ed8bb60e820a9c01d01ba0fd41f783f31a9e353483a876704c2404a07fc259202d032e04e8ecc818b0a5405dc38f135a0e3c1c689b28047008c06280cb01761b5c48d8a051402007422883ef01fe1ce450b854b0a56416a07fca05003a03741f78a19073a280c11f855b20b9032e36286bf01960d7c0a940cb942a032c18589b90df6054a065c0c50046280400e83ef01fe3cdc0658153942e284400e845307de1964504864920c103fe00e80dd0f66285436e871707de284407f905f112a214444d8871018a008c50083f307e2030426286b70936054c5018a1709e6131c502856d03da188a0a9c0c101fe285435f86dd003a03743d98103141226e42eb836f0c96255c14c897c81ff28541c08dc281971afc362801d01ba0fd41f987710ece040c4dc80cb02fa23fa02fc35111bd008e01180c5003a037422983ef2556017c83040c59422007422983ef08921c3c386940d141a28643348d5680bf007406e8a091422192450b86f90eca1b5c48d4023803a114c1f783f305d2135c1f386590dea418401182990731008e2298659003a0fbc014801503e62e143118ff920ea0ef4504401d8046017c03d801c80bf0074172805e813f29a433589b080bf008c04f820701fe0fc400e87fb10be01ec30c8b9502a5008e062837b04460074218809f040e03fc02f871b0fee008c3ff84530cb20edc1f890951b6239b448d80430f3a435c233808f0142)))) (q (q (ReplayFast.packedGroup 6 0xa9e31d927308010a9615382a4863f17ac887415b8a06056a178c4c9253d04c631c838880f701ec69140e982624df4074413185e204c41b042f186820bc431a8347063d0bc6074831f24120bc21a0c13101d2117c0598ffa8637117c18d431f82620d9a178cffd026303a49be8cd101d20bc4098822b84563bba178c2f101d2117c1a08131091a1a742d7831e868304c48888693067339bc04e8ef6863f3be404e8e7085e303a409880e90846365a174ce7b19d239ca098c049026107ae2408bd681eb07ac9b240e981d20ccc24380e9004a012c66887ff150e4f644a5859701ea39cc73b8e7919d239ea07ac04b01ea3a1474385af1d1103d604284bf1b2e040c19c40e981d203d417481db8086117c91193e900c60194246894b091603e408b81fd0b2e087443b881703b645d425084e885d303d402180e908be0d842aa922327d2018c03288d101f2045c0fe821d071e205a07ac0e91ff203d47ea420982ca0ba207ad3631c4503a666880e901ea43320ecc74d056103d607480f503b2211440c93631ccd077e2c8869b1a09076607480f5108a416a07ac0e901ea08241788cd1063e433c0ef825308be12340ec90d0863f117c4ce88d1091a122c2ed90d106231a6c14290d30d021e7c8d942f199a23bba104c369045608246ca82f10c6a0ab432c84fb0e9a05942c9853485e302746ce8e6e8413027422f83ed04be0824737828502ca0ef41748e711cd243e4312844703964fac281832d1bbe3832115c09d1ccd06be241822b046e06c207ac0e90193334482d40998b2602643ab83d702561f740e3837901ea032438c40e981d20bcc0748407090e417c6cd805d270a0dba074c25300d603a432081af10324bd443082f1076a4d8c6398e6925f23832178c2f126c649f473742f1a4fa418a0d7c06b035e040c766834124c637ac9c28e98835f121c18f926326c60ce49c2834e81d3117c07481af103221849b2817f05e24d8c7348e6d109a0ef473842f1a6ca05fc97a8819009203a41f693631cde31c47368e0d17c6275c2c182f11c0106be203845f07da06bc331936312960e54021806524464fa4031848d0916085410887070222165c1888876872b37ac6cb8e6901020ef412a8e710c4a2134333819b0ef2072c12583e71c1906be243936306724e140d7804b24c63d7a0d7d4431de903a6291845f07da418469f8d43077a4194074804925ea21849b28f8920ba05fc4eb884d1e6e418c0ae81ae81d3117c83083bd20ca252c1f480e920ba0e549f442f388be122ca0e93650aba2dd486f82f321a905a615c816901a50bc64fe852305e2516c5f184fb0e9a15642a78149035d0fbe19b8ea287d34184468906287cf0cc408a41db87da076a1e5c557088d076e3328446835f500ca2c945b0e6216fc2e883cb035e076a1e5c49d093d0f162c58e708783326432c4107820e43521dec69b19750eee3e881c6876b417483082ab075f4bd47c443a58bb649ec2c043a1865a029ca4a439d8c6a43e21cdc48508060e5c21d43998a8619621cbd1e9146e32b4202439589c6054a1c8c6470809090e1be8242871f21cc8ba93be86fb12041be438d890216021c4c51b0415091e241824687072fe46f0851d03364c5a1c0c2691ae10dfe04280a486fb146c31e820a85f30bfc17c81a323dd0dee040813c86e7044c74c436f887647347ad4369a6c637aa1b3cdc11d610d864a58ff686bf165c87343518b1a43621a7cf5f00963a621a0cecd26c63bca19cce6f009637aa18fcecd0096418a18bc5970b1a43c218ac5970b1a400a188c9fd029d0c3e383870908110c360cd8e44861702dc67c823e854b0a9412541398bca04e20ffc25f03fd03fe018822f04ca4a7c26493910cbe1da407f430784c65282098c45f0396094c09842f38902117c245858317ad0ba615888b10c8a2fd2172c69b0b22123a026c2690b0e197a00ac01500990b7600a8ce085a300544b94203802a080a036c01500d90ab600a8d4685570054977413d802a04f2147c015258d096600a873a84ab00549e4423f802a339a06cc01501b108e600a912e844700549894221802a44b2105c01508b500ae00a802a8413189c347825f0ca6149c66342078f3e1682102c45f1132122c25985831a2108061328c6b21ee4ea49af41ff8d3244520fbcb5700e107b63879482820718d42428cc9281a179408141eb8aba4fa20f4d30f0b01077e66485db133906d62c180e083634cec45f41a98a2613245a841538a224e8a0a7c1cb04aa18ac58a91b6823705b40fb41098d361d4c2c891f1091d040e31a848501024ada034c11b00d103fe0f8801303a61bf436d40f1802a02dc01a802a81d3032c72040e18eea508422a92aa81bb1a7492d40c781c638c2043c087037206d40d88a94818b053c0f440bb925e1e048cc409f860e18349d7407d802a0f2c09e918a80f70054102820b0055017e00a923119ba1eb2014c6031859009e6848c2c804711cc20f8b770831007634c91c8802b009c00e80dd07de027c01187ed018a03c42278209002a295c5318a530cd241dc14c82ac802b027c0118027003a03743f680c501e208242278029002a0fbc2e181eb20ed008e00a86dd004e00a400e80dd08a20fbc1f9807b09ba135c011807d114603946cf805f123a1fc40dd89fa8047005436e8023004e00a403d8399013e) (ReplayFast.packedGroup 6 0xab4127937109f619643a684ff0a6e12cc202800d013605f414c83d10aee0324918876f05b232f49738b171bfe183403841eb804e027477240fd84ce4a5203dc641004e101c0f5807b1dd64154242809d1992398421b85db008603f4811825711320ff489484b92446103c55a844108ce138c18990c107064edc90f8fa481fb009c7758407199216cc04e8e610086176c1428d911b1e198c1f68267187e3fe40e582532446103c8948b99272a1104108821501fa2c5203dc1eb0cc6009c2038205204601ec09f8485013a0a14664843726e2176c906821f004e04dc1fe928f1a0e3884021912924fe2ad4207821904262f4c5fe80f9257104fe013813e80f7009c81186d7080e0994104843700f63b2c6f483fd04ae2ee4306912880f700cc1328635090a0a14664940d26e216cc0fa866103e20b3c39c878721f601ec02885aa8413099431a8407045e4a6433089f50b6619fc27f8608840b07ac1028209004e087410fcfd325ce38fa10ed28f026e099c0138d071c4205945968661052e3fcc3a6922c8413009c04e813f9d963abc2e6813e840b009c20382c91c3e08146648ecb1bd2010c5a242058b6630fa0f5c0271e92009c9528ecb013a4e1471f41b3a4e6101205ac50b03c901ee87d848501021a0c87c809b016a01ea09fc3fd1d9503a604180b7005503265748ae50c162baa03cc2ab0f5a06641448019027d009e03c81b301d2009c93180c919a207ac46890d083d701e40648cd108be2674246848b1dde176c18840e980f206cc10e81eb004e03a410480c91d320814888868f1ebd0816040848504090826104821da70a01e2104c07926fa3d6a0f5ccd100f2076e9c28f568193032403c40e5a4e64afa03cc1db01ca01e4104911083b7117c245858301ca01e40f581da841324fc73741db863639a2072c1db01ca234419c41db80f237ac01381db01ca016c0748079080e0204242880f040a31e42438360840b016c01b823117b60e5a0edc45f271a08aa065c08301950396013807901d2121c20380e503b639b20fec94b1cfd076e8f4805b278e0bc413282310946196a072cd9708be122c03c8cd101ca37b2065c0b700b600dc13182c9072a4f7c9d240659c1a05641c24027804e032c02180e903ae117c1f693e92446019403188d1101e122c18981fd01f2087440b887322ea178c35b8629079613a20d9c04301d2075c22f83ed13fa0c3c9118065091a181c67840cb804e032622f848d2446010c032860701d2075c0ed40278196009c03c8278804f009c03c848706820324012804b1cdd03261a082050eea01e488886930d3a3a32013c0c90366334482d8085004a009c89441b38192021403c8cd11c86009465c9110819303241998cd100f237b403c87ff1cee4f64072c487009616342cb82e91cf1032e7208079843e01e45d880e880f3039403c87ff0366032c97a8c651f1106ce03c87ff08be032c02481b3047a4bd493682090d1e446c9b2826d02fe419482e90631f12147488784810f3e0e9211ec0790ffe416a0d9c1b300f21ffc32084870f661a6c2cb8b370b521e2461a41b38736039610f80e9176208f402480790ffe117c981808f02fe0ef4072905d20ca2134085cb8920c5039622f8079047a0124047817f25ea4c0c07287ff080e05f482e8f890a3a12bc39e9359021648341c6906281cb087c0748bb100f21ffc07281b2847b03a410f8bb1019506ce074822f043e0b14217826321fa1dcc08781b3056600bc0f881c9287243dc9d28bed0dfa12cc685828b047a01e422f825b26224bd4196936126ca034c1de826d02fe5284a298f1a858b0a2c074826300f21ffc117845f22360ef413694a120c90a2e0748263043e02741178079005e117c065842f17da43f40f881b309661dcc0e482b3021e096c9b080d3077a332a065c0790ffe032a10fc21f05e6203c03c421f80f201744078d9a81cb057479b407981d203945d8809d00f20e2c86e92091de903961da807987ce01e40748a8b24c60b4a03cc0e904ca027411783e70716198c035840701ca17f49b182a118d6141c94c8a8713ea402c87b822717b64ea416781d30bf6187c30e807929461c9c45d829f05160f341e387a328a63ddc8d984ab010e2b62072c0e904ca027411783e70716198c017805d080e0cbc1f4931d253e0b2416782c501ca1ca410f82e302c605949049032843f03a40eb845f278a0fc412b8afd15fe123456e8b030dc2087a1f8d38d20650fa61c583e907e10b4e1c593c516ea0b4a1f8d3c519a241a21f4d3c5150d0f9e1c5866301d2101c9e2809d07ce444449f8ef287cf099404e822f005e0a8463581f1044e51148d481d3053e17ec145861d05ce238c596872687170e2c1f390e2876b02741da43e78716017422f8d970916160c0f5831b21ad0ed607b9060871703a4132822f071600bc958840726c60cbc98e812d0c12437a1cdce1f01d10e2e074809d06820e6c545838b07690c760ba831c876b3b5c7839111040a1a743ba8f0a87370d041cd838b8716418a1cdc09d19a23bf21cac52124e631f21c7cf6302d6467a026d29f09aa1334966804c8713134c99e436f850a12041148231291a0f841ee81ed0361088e28880830446191c5a8436989a22a3c4974361810200dc1cd434f8f66169a1a3c4810a22054c2cd87790e22485a1a0d2b101d1)) (q (ReplayFast.packedGroup 6 0x49649b890e90af22d8a128c3371c5904de09b82458132029209bc96f026d08ae230848a826f04dc11580c2847b15e420e422b8b2611f4142937124b20f440bf8cc90be22ccc6e4808100d618d486a8ce9036215dc2b8819b06064b14592848b092210fc29a822b17de41e2115c49107fa37f4133829b241a05ec5858b2f16420ec435441378186026409b808108fa18d411e8593045508f6142925908fa4dc4040863519d215dc962928f159e3932115c165251e094472241378b2604da0acc1590a06479209bc0c3010211f431a828526e249641e88137258a13ec2bb923106d640a40b692a10a6904de23e828526e249641e88cc90be2085c2fe806b013210f45ae903b170615e489f8cd9053a0a6419387fb17661ddc12e90288187030c008908e8187026411e86410022198c4b7822b048a04dc2c9816523924e348e783fd088212e425a85c10eba37f4127826704aa33a4061827b1bba045213dd03117c23e7212acd6f10ce40a2122c635090a0a1434281ed199202040358011048a17ac2c9816504a2411467487a7209a06bc0d88255201a030c3ab8f711f0909561338b3084a34b1432c84fb0db109161428011208e09142c88250845725bc11580110bfa09ec496825484f7164c1284255a08a33a406e904c84a3121404080110c6a4b1494a84fb04ce221432c874d18d214d40b68f28848b42841ce90a6847b00448478011108a3b72115c0111ca1087e1078060840b00f497d4099813a081404c93dd216208147f3928f01324a9c82782058132087c102822b27ba3bcc1fe85af0b9a037475c422b847a081604c821f1b424f74102822b048a2e74588902b066a3ec2122c643251e03747ff422b840a087c543928f0b5e0c54a0c42058132087c6d08205173a30bc80783351f11087e04c93dd043e08ac758928f1de508f61028ecc8457026410f92a71d99087e04c93dd043e2114866928f1fe9087e4228099254e416a102d2a7013302640fb415198fe1aba04cc0111fc2004431a809927de1d7c76e40998022054476e8011043a406c04c85af043e0aac102421f81aa424484c818d07ae455a04cc011043a4d8c80d85fd0c6a423c2c98167013208ac2d4821f15f608840bd422b82ce164c23286410cc61ecc115826d208635846b281cb237a49b4222869f0a6621f425c84b504890266008821d26c60174008901b211e059c2fe82910456087c24093710f1e026484c422b82ce119432086630f660e748218d611aca4244158930324da3464374875122c21a7c25a86311075087e8488823213107ae25d807082a300440a8821f173a420476e81eb211d087e008821d02a23b7480d8205866a3e5a0f5c4650e023e5a0a8c151002242045ce80110c6a07aa0a8c01102a20814840421d84a6095c7e3420580223f8400882050c6a498c0f5c22103d608668d9848a82a3004484080111fc218d411080111e8a406c848909302a22f72104c96f20b90816849928f208507de008908083d711842328ede830b3aac0e580b882a3072c12882b903ed04a60ae89391d2503d62e681cb02a102e619880b918e901f628086bc80234ac4008407b8bfa01e6042802480e335ec29c401181fa0044038807b01061b5c013863500fa03d432c8ee5050a121466482ad03da4dc412c85e50a3e483436d876f0df201e4938817c81eb0044013807d00e217f403d82051992027406185db215e119c9118e5a81870a140cd80c280fb004403e807a8187120428e9371241a212203ec027204601f4061816d2159030e03886350cb21d341559363004e42bc23580271cb642b427e80f50a6901f60388027010a227482740298b1e444a008c07b010618d428b82ad04aa009c81180110b9e3b94024802726ca05fc4eb812900fa2184014407da6064302008c07b0a2e0ab40138ee5009201ec04186350a2e082c22e80c30cb216bc9b2911b02fe09b420685db0d0201f48c281470a920044202413f8a2e100c1ff80110a924d7a061c0490bfa01ec28b82ad0c6a020c12a8027004a030a094d3031e9901ee03d813f090204a4013817b00e217f497a85cf204648fc3208663066e09b40c2413f825205ec0139023247e01c42fe86410cc6173c97a8219050a12149b89109004e04fa0c2d371221204fe19893f3030a2c8c57983b90d420a6443d8ae1104207e413d4129841207ac094863504aa02042409263004e50ec09f8eea825307ac10492630bfa18d412a8081004e04a410241eb8c6a082412a85110902009c81181570b9e05dc0f588e711e20a4414d937111f220cc1a688f48413009c8118163043a101c01390230c6a4bd410c8285090a0274156821326e2442410485410cb1087636b8103004e408c97a8219a4f23ba2109c285090a4dc415680810c6a16bc32c805f0a7e0f44202800d220d0826811843706622c7a102c0251d9507ae16c86fd0ef61542061d30320a501ee0138f9e80e301c401390ac80e301c4061807a80e30aac03d804908d64bec038402980523faa061c02725ea3e7a038c027215d00a615c81cb00e200a40f2407b8c6a009c1f6840700f607ac77592b1252a02741568ff904ce398427d88850cb2010c1c78f4f0e9a072c061853683d701ec20392b103d6082444282048413009c75792e71bd108160f5807b2562009c07e902302da18d42429295050a) (q (ReplayFast.packedGroup 6 0x5460088d8920460cbc02583d70b1e03d48ab817f030e0adc7ca40f59b120044811832f0f22163c3d9834f00220d04811402980220cac1a483111b12408c197879107ae163c3d980250d220c64014829704ca0c540a8817f031a275c75780f51d2d0a5e811801104ae0c72014c0111b12408c19787910f66374414b81a5069a09940148ea701623aba1a6c9e516d62b6c2a3865d16f64a441ae8b6e865f0f5c2c7816300523bb404e8e6522ae071c0bf818702263ea44eb8f5286231ecc2d3832b0f66163c1a4801120b21e44188902307ae0cbc040804b208211fc19c8c0f05360d0612b8340865f00a476543119a7a099c1888f35122e0cbc7c3434986920cac1a69023215a35742c78011217a13f4169434986560d3481183d70f6616942c7801120b21e441a48318869b1ecc2d2858f06560044133834d06aa1e4485e905909fa1e442c78165169e356429a8f530f7605bc0e281871f510d563d989e5186d0d361a687b30b4a0cac008835506d60e0c02586910b1e1ecc0088d5d2172420c1c287af079e17521c2c267178e094c7f48507176e3d2c0ae8b5487070dec6ae8ee686f711b40c6827701250dae00882670b1e42f427e81651ab214d47a9874d0fa22e9c0e2817f030e343c7d443558b1e1e443db90bd06a713f45b9434d86560d2600890510f6616940b284fd20b211b43c8858f0f6618bc29a87d1088e293496189e6868327945e343399ad21ea43a1820a82a32de40a88c14866721941ec883c865f169c39a432b88c2162c2454327887e14d218ec9e517910c6e0088ef6863330dc9618c08862b35a48d6865885a71d5c16941859252061418a87d90f8e311a18ac185125230543df8c10813302648b3808304150c4e3d787a905ce1afc39242519b924f4208fd29104a103fe08f80fe813f1bbc04f43118d6a0c72057c555109d0136057804c828b11ec0a2430f8a324cb2078c08301e10bd61db867085e700cc4af42e98e12449216dc2f50bf10b66210844a85ab17145c942d382da14d2162c349074e2acc0bc42ad8a96367c2764297831a34aa145c28b1da2060c7c6428b831a061c751427b8f9e09ea103c7fb040e1fd2061c05901850a2605f802a84f71f543ed8c1684a348343cc9166848b33ec1228c390fae3032122c7d10f9e1f24605421d963a2c3458d8353161d084e0cc828884231c446bb41f787a20f3434241e78df2371a0c2c92922ba30cc3e08c08819303240c2861126d906165af860d16b104e608a80f981f22e941958be706aa2fea09bcc5915f2312418c87c9183103e61ea8bdf1749037605b803319b603ba061ccd91596497205cc2d50cc10046958801081331d241a1405f87a24f2a008c0b91fce004405c81f68023017c00880b90132479c1368caf0bfa037471f8b411d95017e599801180222e7402f80b9204600446d080990dae0ab406180f9042e37a470581011cbd030e05c80110186408c12e90230396079415c92631e9103e67308eeb1f4a064486040c38dae004402f80b92046368407c80991f0e3b2c0ab91b9055a414a02fc0110dae04da008c0b90132396c12980b901f242c412280b908fa0a149b8925907a205fc66485ef010209ec10b89a72266000c0f385cb0b7600441338c5680231e3c31a940d0dae0044811816301864b1402f92950cb21dbc14c87df189a05ec06440c3a0a234ec82985891a32030c27e849b0acd03e605c80f882071d5c09583d702fe0b6c1ba40f9a51e42c2061c4fd0b1224f42b381c30e9a03e4275866110ba099c4448751204502e600880b902723f82014c18d02c600a205cc099002202e472880b90186026408191e704da32bc2fe8da1173a037410841038206030c05c806b01320ab40c28b9d1b4238346f591b902ae0452108c2511c0d06166f78e7d08ca123434e85af1d0504e61228103818601ac09b40b992960044061818501720844035810300d618d48488481027a50340078021042619643bd8769080a04e49c7421390323b22108c06b0206227205cc94b042206140618099002218d45ce821d04260a2c1108297042e44cca0580031d923af4752888501723a5214bc011208e40747cc8885039602e47a3428b9dbe34748504213810204f41099044842306140618011251e42841bd8024830b030c6d0806b173a04dc14581850422479c657826d28820fbc75d42119b42198c108821728161184246869d0b5e3be2108c4610c821234245858b0d3e21ec77994410322502c96f861719da33bc10a82110a5d061604c806b026e061409e801700420a5c156c13d0042005c00f847d0c6a503432c877b0ed232cc28886db09de497425884c908790a5e23e8635281a479c2f482831a3e051420e87a521fe09fc277861d027247820c2c28b173a40a412e8da1052e085ca058ed1030a498c74e429790323b446578f00851724b4012413788fa18d4a068081199217bc95b40c381863fd406180111fc2030c09b88451d6104de4b7827b1fed030e04c81370186399a13dc47d0515037659980248187252c09b80c301ba00f48998079219a32bc82d4255a1d247e483340dd8132030c09b8255125a432c777847d0c6a02041428ce924b24dc42bb92c501ba41b212ac47d04aa09ec6578efb21d20a2e14282ad24b215dc9b8427b9d9e2ccc834425588fa0fdc01282851666) (ReplayFast.packedGroup 6 0x1a64248430d890e004415842e587f601541429107033625bc7344151a68a054420e42e1803a0b7e0ec8e6e858b118c24542b192de39fa14bc48704e3004473640c7a05a38ec34c8caf1c6d013602682c9018d08f631782de843b060c944401d83b20072108caf10cae0872104c4870359056e210903b021a0abc2f68dc90cf205642538237267613d20acc4210cf21b2c311409986861d1c04c4151806a452c26684f4818f4f7c10840b5899a33da04dcb891db9007605583fb013602d40a8801d21be05444b78b130b263ff40638f5f248605fc9ea9258818f00d4210859321b2056410480c682b3108401a8bf91f6a25148ce415182a205942c990df271a473c259929f1ffa2904089927105c105464b78523084240ec87190d90cf207bc27786cb052e188c08bc2990cc102d61b5809b81560fec0ac809b050a49640bf91f91b92021436b859302ca25bc11e81c3038a490c00e8da71eb6044408b8dab21c2435487c819b0c7a18ec7d89273028602d40a8409b81560fec013859302b21b5c0b2823d003a25bc138809b21223e5c849836f02b6031a04dc285090a424484c819b0a3a1e7c04d858100a2229494f4271803a0a142c98165047a009c13890911f2e4264849815b233a3dc4887879f01c612cc3a683e30fea184c1ff4271890a42447f0819b0a3a09c20acc285056249644b78159058a164c24380110a462eb4142925902fe07fc8e7850323be4fec25980a70002018c08782f31eb9056692c817f23f20b94243801103fe056486e82171ff50b9692c82c5890e00440cd90d685831e7c5b242b1804e077e24381de848325bc86c423d8b221d4c19382e4841325143d841ff890e00447d941df802242520a8d29f1ff1053e0bf9242821313f466640df8bd208f434040ab8156037c0848e2d1c3a053c0ec8e4a829f05b424380111c921d6c1588e450482379c0ef80271c9a38f431591b703fe09b472385e9221d04260ec80df0156121c16082331faa053c8319061004e314c82181091d9a0544a20414f829e0824059905e8583037c055848704660b048318285058a418414281650b26009c186890f20190c3624281650b26015492c85e90d0210749c6894b0af2448c81442c5804e0b14824907524b2085c0bf894b02b20c32160c027090e3f747e88fc500220a140b68fdb24b21d6c2c983550a6a3f64281819b1ee5037e06f8e408483009c71e847f00aa121c00882851c9249641208e470bd21a0420e896f0af23912120c6990b8e2e6c93640df81be0fea0a8c26d02a10826220846503fe3b4a0a8d0650bd2443c104414f9daa347483a40df815607641cb906320c20e1414281650b2602141a5815124b203040bf81c50386045c0888fd51a8634fca4d80b584be072c8db814f1b0607e442380b5271102ae05580df090e02940ec81650066121c12082c100220a84635901705661d3412b83771ad624f41968f931bc241ca160c1650b26009c160900d121e4122160c59300aa11fc16082850bd2441c20e8681129615e482e42c180aa405c83d8bab069241cc0748de10b6a25ea120c027090e0904825904700220074824424182ca00cc24380550482004480b938d04ae21d48b180e901e63e4a120c16504820a14883817f05820b1407a894b061b3e440cd9070858b007482f42c1a05a0074809424182ca164c80b890f20f5037e24380a50156076401384870b26037c6fd8e2d1c7a392c02a8011050a441c724817f17560c3412040df81be009c8318285208605462c9925902fe0d3c0e140ab890e029436b80ab03b2141c0b28027069a164c0a89077208e0a1453a925902fe070ca4f85230102164c1318f8f12963dc4837874d03424cec1be83e1058905460138263090e00749c6894b159e05440088285209241c483e822d29410546131848720962fc4116815110e902ae36b80ab03b3118c9c640ab87f6009c1a680ab03b23ccc7a0805514ea0a148838213264606542d5825187c252320ecc0ab0a46035c0138263090e418c0088485050a0e6c71e8a7524b209440cd83e1058239140ec83aa8737164c0139243022605fc92c809b209200ec12d810900c2281c82640cd976e0e6a055c52301ae164c0138263090e05e40558f410022252c79f8f3b06de007479e40ab819a00442428285048205fc0554241a512490c70340aba4b2026c8248f850076096c0558a7111d22bbc120800a819b392c7c9811301563dc46ba80cd0e9a12221d2d29b1d990e6e1318c6b04621a921cbc4870467004483140dd859209a463e816f01ba08cc36a8c4d067a1df41d440dd859203721c7c51d17d10e3623090d8871710fc22291bc870b009c8214289883240fc1444383804e423a1b5c027212d037e0b680de86bb49fc32a435589fa161408d434f82263cda1a6cdc91a6d08d611a807e86933e4c0ad9016868311f4924432f9876275a195d30d1cb50c769088cc0863310842f4847d18ee1ac218ad16508090c4e02d826523d20bc49b5431185b219e423f8bc0852f07bc5a4867884371ecc61b92c3235a0c4c12241eb8022437a07ac257043500a601480f5215d061e0b281ea81eb00a400880f482a3458c4f540f593024362014c32b0692362481183d70b1e004419780290096054407a809d02c6455c0e3817f13ae0adc7a181131c9d03d61a4832b01e9))))) (q (q (q (ReplayFast.packedGroup 6 0x740668133026d056e19882571ca904ce9528027090e07647af81330b2605949c6843f0882220c29a874d18d619847f2824f04ce072c1259021065a0cc46f08f9a8267076412092a503b23d7c0ad8bf90265056ea188fb50b264e3428185350e9a198412782671caa0cc40714137819a076487140cda19e43441c1834b08c6086409b815b019a04ca0adcc6b0e9a0a84159815b1f5a35ac81341378c5e04dc0cd925904da3fd41299284826f04dc0adc463165a478c24541379fea3eb40589026826701540cd8cf5071e4964959866081b71ffc00e405990d61ac4210800d002e1c4420086470631007600e80591c81031e43a843d22c6036c81d401d80b2031c02c801d090e1b5c7338133002204dc042815b1b2e32bc1429259006e498c73584030d3212442c685971cd239c413e815282b7121c04280111b2e02146578e6b08460d9a09bcdeb195e121c0088e6d290a39aa099c6d7003a0164733813302b637ac7378dc901020c44231813701023724188847f0a220a2409892c5272218dc58c8139285a0db209bc46309164f1409b8e7c82b739b46f582091cdd04ce36b8059003a399c0998e6d1cde506418e8143930239c209bc31d078904ce02c8b891cdd041e0b8832e81f34d2479b40b5890e004486740ab86fa02d405540c395920d6456040b3928e432a02cc0b3004e410c05980f9090e004483080b300b2252c82e4059803a03e41fd80b320b60a1492c8055004e0d342428081090e1b5c8d5819f01be10f402c903b018613bc08385110b2e484c832871d1809041e1429259090a015406f86d7207613bc2e485790aaa02143318c2517a2041c1168b8303f2526c3cb410785aa3082059c0f907f6009c2438011003a1b5c0599095050a041c013894b2121041e0138107033604dc8474107820e10fc0408027070604dc0a1817f004e359c7cb864723be2fcc0998f452036029c01a817525c504de2888081090a441c8f7800d0721041e01381370336041c847413787060204013810702fe04dc0a1d263096d04de0138f9701ea0ef480d83472131041e013884d01aa122a059c4870dae007407c83fb002202cc083813708c2435a09bc48700220abc083cdc923f20204243801121ba433c3238107253e3fea083ca4124c606f2059c0f907f60a1492c8dc923f2015436b801d090a020408381370166118486a8699084611847fb91e902860aa46008514816747e4059894b21a904de8d98327236608ac12a41079b92121404081070a2204dc34c80b30287096c8f8874d1e62485a09bc081050a49640cd817f23f2526c7d890e102860d1c08a4107850a49640cd817f23f2041c21f90cd084650c47d68ff523be08b47ab8bf328d2409a083c0b3219903e600e86d701f204dc08340db88fe0154040851109de082c31b867b259a441492c877b033615bc09c82ad0472036c1c48177168600e41338012826f0e14831905b026e056c231885b20b9056e23f8055004e0d340408511041636244c090650eea2c6492693930712141209bc20920c1041e07c83a520c503e600e86d707f603e41c18107004e425c01384631302426418e848a820f0dac0138487035a425207cc3fb003a1b5c0ad813701f20a3414a8107071a122c18e8316820f121c231848b091a1a4c0834295852a0abe172848a852b118c877428d81f2372423f80810aaa1444962828d026218dc9c8828924e22c640bf81a102721eac5448583091610fc2318f5f23be52b2146d0e3278a437209cc51102710a2623f80810a224b146e4805524b20a4433d841d050f13bc59e413989de15bc147877b0a9503e66e4847f01021084589926105b20c44157903b258a179c09c863f0da21afc12c874709ea0bac08682d724b20a5414883a301f240b209cc47f0102372416c92c508420abc2f385ed20760c44278863f04b204e4871898121c904e62cd83e5051904de0ad86d7027204dc468894b21b104de320847f00aa020428892c5069e00dc09b819f03360d54144827d083a458c2d88a1f005509f60cd91e9006e372423f8055010213bc2b78413017e0a1c9d2933b05ba0d140bb4137869e2344116847f0102144496286411b92015492c827d05020a54148867b028a10741808355024204dc1d6809921ee051a09bd1e9006e144496280bf274a18fc12c874105ea1c8c9a0813702ee3c3457390f486ab134494f434f8412437c2118ffc82731b5c1a78421055e179c23f80811b920b64962903b24c22c4c320863f0da21afc12c874709ea0bac08682d724b20a5414883a302710d3e36b864108fe02046e482d9258a108415785e72076498458985550c7e09641048ffd1ebe044c8db826d24b215bca56884b0a950bd61f282f482b71b5c0ad90d10697118c9e190cc82b711fc02a842103de40ec0ac815b100507560ea8679001e2f021a4cb8721c50c762c18775255624c49c88c96861b1b2c20c42e58b1a435a055d29f09aa0c74939401d803a02ac06342e19ab63842063c0271ca102ae055801d07f6015424382e100220a148fc910702fe0b940638e6d23921a6470992891c05031e17283fb00aa0a1488391f9090e00443318dc90a461b5c18680b5033e164c14b91c90d321a6c7098e890a06443c87c811b0be217bc90880c726760f943b3871d040d0c361fd91f90b260c344b78e7d064f) (ReplayFast.packedGroup 6 0x8bc5ed90fd044e4a641508c6b005e0214035809b004e141c80580f3085208d40168623149629540348a5d04020a7c45787a300520a2c56c4027803a002408580dd045e09941508c6b004e00bc04284870022026c8d4829f01c6298409180b9130208d4596904c81bb03fc0428025021600741328009045e121c00889f50026458c096860881af042c035809b001205940b1853d01ae352406e901081ff026c82f8693279d013e24381eb02150076422813508ca013c00e813701fe122a00ec135090e00740854137826a121c08580110c860d7ca0c4135a79e1a4c0428025026903fe243810b00220d4203fc487002203fa027c135026d00b60048429009e01ac016823b260e01fa09bc09b090e08cc085413588ca08f409b410b82160a8c004410b8216026c830410b8ffe042c004809d0239042e3ff8009026a026c085809b290a417a014c09b005104de04d8fd482174f7408541358ffe03ca099c28305b61e8208ec09b1d9903fe04d906281e7009c04d904281c70bdc17d40db890a066c0f481cc81370024953809a81ab05cc8c2409b804e026c0ef80db004e002404e8edd0012521492a8027001210bc849409b804e026c00492a7212d026e01380090136036c07980d51ace03fa06ac09b01e6036c004809d26c6118c06a869301c63b8206ac49100d60c7406a409b81b6425406d8009013a026a079c0db0706076406d836a81c708f47fc40dba54e0022063c09d001102d628e820a80cb1e7c87c868108aa104c94540298b1a417200ec01121a100260048029003a01946c4827880cb007401480650ffe0a5a032ce6f08c618b2004c0270052007424380650022031c03280090052007405a8487002203da05ac055050a091c24380110ffe07f2032c027005239440148065129639a2032c00900ca00a400e86d71c62036c05a40df8a2e05c418540db84f201541238281033633d46e4847b12f6026469c814080eb0cc497980030495019e288848105f2166c0a9884d0f3e13c427781a32506019a004c075001200a408a84871c1a09c413083351bd501d600e8029001201d47028de51c76060c59340759c1a027c12b83351be50026014801d0012121c008802700ea031e3ff8e5680eb0a14243801124b205fc7138b2b0ffe03d470a4009804e0194014801d0012031c728827900aa002403a81431cdd002606d8e051c76002481440db81b6038c70b40db9cd2002470640c7804e0194014801d0dae39441fb848704f201546e484830a220204063820b0c6e0e2467b8b3d051e0adc32b81392076107430985ed0dfe0b1c99d40658052399c0328029003a121c06f801101ee009c14280db1c5e01544b782472051036e0b38593050a121c00880db090e0044013819b24b2243c72b40df80520b7a032c029003a019406f8e331c1e49e473940df81be121c00880da81bf037c1f58e111216385a06fc0df1c76038e93c8e8081bf118c00482e12051019624380a50052007424380df002201943ff8e7680cb007401480df090e004403280e30ffe3852071c7ff271a056c81640df8906019401380df1c66383c7298e7900aa0cc408e8337000e09b4a3f40df81be076470b40df8b260b1471d833104ae39549c640db8ffe0ac473b40b59cde130c6f5409fa78a0092033c3c30fed010624084ef0bd24902014c3fb016a007436b804100ce027c1fb84870052252c86d409f813e118c24380110719027ea1680e080cf190c0338027090e004433940679b12038c243801100ce37246c480db0c86015404084830a22082c3128163113212cc12b80df06be027c67a8b6d1679037e4c08fff1ec204cc96e40db9b92121c00880810906144410586370c4a04c49f8838919ee2cf436d824f0cae4bc468881490b06038c04fc48b08c6027c0798f78813f072c4f8824a80eb1dd49c985052499019e6e4808109061444105813104ca08b46359393167a43dc277830f0a860db2020c01d00821ffc4a590d680830074013815f00ea0fec00e86d701b604dc02083f7090e037c1168121037a10f45518067033649641428ac721e61834562406781be121c1fb843d037a04846e48ab921c62a4409a817680831b5c1168055008233d46538f5c808306f455c83fd00ce018c5e28003000201047ae8fb3287a047404f413781b60fec03a80b5003a04dc00e80b507f64fc4871828524b205fc7d9814d01ea0b2c81640df81be438a09bd3f108c603041f5862f1f6636cc6d7889907fa111c376850d0596073c08e902c80eb007409b80db037a3d747fd92dd02ba094c1fe807503c2019a09bc027003a04dc0afc7ff212904de05a83fb090600741fb84870dae372409b817501b6057c871828501be496443a85ef16c615bc2bc84ef19ca1a120afc17508c6198c24693f50ef20d2209bd3f10ffe40b4412825707fa04dc0af80df18c5057e7e193f3235e03d209bcffb01623eca09ac05509060a1453a919b068a06c2099c0010226057a066c22503a102d600e80cd0ffe02d40998487002225bc86b4133890e033400e8011004e1ffc84a84870dae007406680b5002203dc09982850ffe0fdc6e4925910ea05fc0cd85f1175a4cec1fe83030b2647249c681c50eba10fc1c9813503fd04ce243801101ee009c3ff80df212902d63ff80b481bf1214142805501be4962066c3fb01b6)) (q (ReplayFast.packedGroup 6 0x4a2c2bf810d09ee067436186d10f16480c3f9832319b21ca413f831e8373358c6b3851d07be343c19683c9032e4c440e481cb1fc2098c2d589ea82e3021407c818b00e606dc28e828920b606e4807875b04c2403c04280f9031601cc82d8165036e147405b82ab01064d940bf9181065a040c1ba906507aa05c2144c2ab056106de0428289036e062c23b80f9010a01cc16a90432122060484742d584660abe024846b25f6435a039c08308ee01cc28b8635041506de04281b7051320349b282e0836f03e40c58641010a01cc0db8115051206345d59365211d0a2604280f720b906de07c818b0c8202140398477036e0a24821818121210a261f6846b037213ec9b341b9809211ac9858d0e836f432c430908e8317056c00882b08313059401e82610eb6090c220844524be062c0c4811b0a6e06e40db837900c21bc48c4418187d6060213ec89909660a2475b4233802211dc5554181912e18940c0415587d6457a07cc15501f2055416f8e4082ab055416a82af04660aac78a80110c6a50a40f9818304fa3d8492f8f570b2a10fc29a82d30e9a0a3c79542d5a6920552119c23302aa251c7ac423382aa0b5411942dd84ca4ea216ac155007a0abc00884770c6a037c0ae8085101a4c0c97f8fae8467251c16e41f7928e42420aac155055e07dc7004155855e004431a8233055609f415581f71cce0554706427da7de22640bb827c84670abc16a82ed0356004431a815d0466432c84884bb084e160c1e04233802211dc31a82330302109c84741ab9cd2399c0c6858909fa06aa176c2af002211dc31a80df05be39a4172cd131c190b868488d131f2d0b7e0fb82ae85ab0abc16a804926060b7695290ca85ab0124235801108ee18d404280df101a023a119c583002211dc31a818d26f206ac13684fb0466082c04191a111850abe16a82af1e6d0b661ae917885af16549ae81c70666224216ac7ff1eba0abe9a482ae85970a0c7b042c782ba18ac12d924f0caa1f3c1dd42c580924c0c73442b78146056a0c0c46f031a162427e818126f10ac604280f6855f0abc051808501ee3902157c08501ee056a156c6cf0e72345a100c5e904010396235862b04b646f4136943b03da18f407242a98c56096c11f42a3850205d214ac74d051f099c9e642838b3a333a072d43b283a1154072425988ee17a421284170cfe50242b94041884a50fc64180410b45090e3ad835d23ad08fe34b93d2844b449c27040df8106145c105407380e6037a102c17b0c6a4a541cf865883ef028c00841bb895206ea0bac01108ee18d42159295243a196414c86230fd60892043c087150a05d456a41f3873a0a4494a41eb802211dc31a81f9073248720f1c42503c5074e23782051cb106fe8518d19213902ee28b808304160e2405d41bb969219620d5c46f012615a4136878f0465068e25982bc82eb043c0df817482e3167412140df88ee037a099c4b3191101ce23b851700e604cc0b8825880db02dc0418035072a0b248c381d300da07ca077c0ef179622f20bacaa116e206ec56c41718b3247b20a9c4770a2216648f68175061207ac26984cb0ac2484c90885ef004216da099c4770106145c0b880b713ae450c67c823f03560cfc52882ff17760a3c07591990b3e0e1a033c48102a6213408681a303ee04cc22c806684b3166423b80830529055e12c8156836718f431d81b2840718ec8d34041a402005c0068019180613c42f48bcf00821a04141829304061c7c31042978a3a461c687832528d10a561be828f8a2e020c5dd8906851b107c68a428b8f3e16745b24289814e0bca072c63b2422138c0724097812e051a143ca8f01bd0a0601a8878816b11d405a427d89663c4a013c287004d09e61188265054231ac31192992946125a13acbbf04e3028c21c4269883e11cc66f83ff08064e4429d800f171909562fe8ca50d9644145c24241883e100a11ed40b041e08d62fe8275046908ee065918705fe0bb409242398a3a48bc8c042358c1204b4009415983de05620abc03706290136134804c81eb055c07a4201883e0802104c2091a3d051617b8144846736340084167a80a0042081c167020508ae2678cac8363120c0d84155897605520fac4d5253d07c60f892a303e9089e26a9270844b07e432d8659024e099c9464219916a05a2104c47700210806239841b18f600345be41ff892a30c20fec59f0b7107e621583fe83d716646974027804e15f2004c009142507a6004832a83c300246e841df80123e7a0ecc0091e9d07460048d86839f002484441cd801243220dec0091ea106d600490b2833f002485d415f801242ba0adc009209d050e0048f4c827300247a9413780123d2a09ac0091ea9048e0048cbe823b00247a4410b801242d207fc009216d03ce00490b081c7002486340dd80123d0a06bc0091fbd031e004908681730024841409f8012420204dc0091abd01fe004908c80f700247f3406b8012396a034c0091fe5013e0048f1e805f0024772402d8f22086a013ca670af500768568009818e121c004801d0636042a004c009013a027c013402983a60a3a013c009013a047400ec02700f60074243810b00222114868802700520074232848702160044686848b036a439a014c01d009d009e085807f003b021406e85fd004a0074004810b01ba2a2c06b82652752) (q (ReplayFast.packedGroup 6 0x74039808b17ca00cc0ef819b230203a419681c9147d0236085808d014b06b40da408d803a042c025809f00aa094c6458d3304da49640bf808d022a099c052815b0156077c123815f0b42213c4c2890a81571b1c0e892891a060472052c04b013e015400e8253191634cc136925902fe023408a82670c5e059436381d1251e3574079815f033606840ef81af24de528433780ff0b5216545e1408d803a059405881df048e057c4278aa6811704840f48009038101ce0af815b1aba0072036c00b0356082202cc00b0316028c23b808500b218d45ce80df022a2034036894701ea3eba036ce690202383202cc00b04110086005818b01464ac410440159fee251c711400b8c560054320804700b2010423b806d0042002c046803d025602949428901219a05940399093083e0a3424b8b351eb6160c87092430296509c0bf808b01f63ec2039c3ed08d64d9497a817f00e63ec2052c62b0c82011c7fc8ff50172090c154874d022a0a2c7ff408d8c5602ac052400b802a01b432080470c5601640108041191e32bc2c1808d007a032c942828101ca1554177800b211e3d1484c81652486052ca13817f01163e5c07dc44300e5002e315928504de09cc0e5824b007a0a9433183ed08d64d94005936702fe03ec252812f0e6e01cc6718f1528623eb47db811326ba018416382d7097a1af420840e5807a04340fb40cb808201642158015004203947fa816505de20e47ff408d8c82011c7118e51011a0fb4235804926ca05fc039405980da010400a825b00f601ac31581cb007a240412580f3195e027c1f6846b26ca002c9b3817f025e01cc0ef402180da010402d801500420164065803d023e04ac5df841f2816424c10b8fe0825700f407289010c65047e00a8641008e2fac08680e48197010402d806d0042016423b862b002a388c73585c718da4e2434b86071ce230b41ab89be80b3008400a8641008e01042158059177e032c01e80e5021a4c0c848410d810a0fb4235936502fe01cc40640e5a6063fda065c2c51ca1008600a8641008e010403d806b120203cc02c802080db010400a80a3254e096c03d8021813e012423583ed25ea077c9858072802b0054010862b04b60104051805b116611dc03680ab007a0a94065828d03ea043405c874d01ca423c154824321320a2c08a40e581ca0102065c041014622cc03680ab176a00f4065811f05524b741658f44823f18ac12d82a5021b010445981d71b5633c484940cb83b6423a055c62b04b6399c735823f01f101b6315825b0082028c45980a5007a4c0c86590d51b4a090c08a806d051a032c84892f51f5d029673381091cd1008600a8041014611dc0108599177e144420f9263014a00f496e8beb1e8902965d18e50804301048f480a300b611dc0108c8d06d2023407281f6811b394497a8e0c8043008401e930300db4b747ac40218082028c734818d26ca0d5c91b4015810a029431586c703a2010401b810d003a04240af8015004204545d781df03660882010c22f0d8e0744020826300da27ac0ef802125ea02ac04f40158c56007412d810902be12040b2822f0c82010408e8bb101e60aa407f8015060e43e408a817d08b2475c3ad81570caa183457640158c56007412d810902be1b1c0e88041006e09b41c5936104920dc400181c9065a077c046801502fe09fc1489383071d043636381d1008247a4953809f08d6012497a81df021a088c271840a821b4c0c0af40f9808239c459a828306ad031606e92e703b102e631582d880e7072c9b3800b07424faa032c07f01720aa406340418082032408680f903020aac7c48183029a07cc832806520b6140c2ca812b201e099c36c93cc80cb056c0db8b8f20ca0aac7c4847d0b322b0c09e811f201e20441988257057d0106064906102b604340c081711c8201047c4818324be10fca08826d00e6416ca17806520c901ce06480f9021a056c6a0818120c201047c480c502a6403a020c0c920c206040b88e411a8a350c6a0815b021a03e4060808500e6416c020905f0312403c1ef832d2622072c14b8fd48303032482e846f031a05c492f8e4082e3032415b410f9cd643540c88fb0819305c40c5810d021e06040dc82b103e606dc31a8d79055650c40f182610466502c1078205019108ce70682331ce109867d890e10467140c0c185950a6a04ac3a6828f0229078e866928f25623fd20dbc5e9036d06060878171031603e4042807305622b0c0128115251e4a54958824f066a3dd2087c1710372078c104810d01f202140c0803d0466203492f846f1f5e432ca08826d23ce43549478ff700c6043c13e4233821a18d40b8818b01064b5c12c894721aa4a3c16e8ff68303043423e8e690302399a104ce6d128e435a0f1c10d02e2062c04280f900e6082431a81e3037208cc68990d5251e4ac47fb42339f5e251c70641e3884a50d40f14209a1ae344c7d941b982e2028c0c541b7979e08220c5c011036901962ce8065166904360c580f9036e04340dc8233212a3e5c0f98183029a4264130908f0a0616540958535052a406a130cac301ea406a119d2f504663eca0dcc10d010a19040dc80f7208506e61d781718c820ac2086c1b7055604341589060821b021407c818b00e606dc28e80b7055611dc0b88d67211e358c0dc901b04c2040c84c859d0f3e) (ReplayFast.packedGroup 6 0xf45f5909322663f82026c0ab00920104010804d00b20a347ab405980920104055804d083e059c2c1808d002a0a8c0f982ab28620084038805904c101c67008e0d1912140c661405980920104055804d083e059c2c1808d002a0aac95880211a3a3c847ba81332339013605580490082023400a82a325620aac02680591ca234747f040598092023400a82ab0156010415192f5011a012400580e51c19013684992f51f610126024909700423d7c0468015015611d4042807921be10945a68bbf21ce43440b2804d21c64d742598c8901110136039808d002a02ac03c90df0092425c2128bbf21a211d45a690e7177a160c6de80211ebe36e401e81ef04f2418c7fe83eb04a64e540538059205e099c026800d083213bc43f4059811a0054055807921be012484b8425177e4344039803d04f23ff40108f5f03de418c1f59395014e094c23a8b4d21ce2ef42c1833505a601647da404d82ca013403e84b300e101f667b866110fe0454077810302f501e6024909700423d7c03980ab00f20a34831928f1ffa00cc132823c80f302140468049212e00847af8015015611d487180f700f2323420f90d1169a0aa4873404980921904042807d011303dc831407d811a0054039804925ea3ed428e80211ebe11ac01e80ab08ea01f425984d121a20594047817f26ba343c048823880fb02ac0108f5f006a01cc02492f51f6a100421590df00fa4b9c7fe407d8156023400a8dbb00423d7c0398475047604540c4828721a10126010807d1ebe01e493880211ebe01f403c90e3044e36f46dc84cd259a012203ec07325ea02ac046801517d611ac1f68db7011243447da80b507fa2264616940b0c4a111c25a84b900f901ce0468e6e809301242358089015603a497a807281231674873408d811a028c055408d811a028c068815a811b023401080a3023a4b24261807b0a0e0452046c0a300420474079928f00f608bc41b84c3036a0e0408a40798082418a039c0b51f6901b67af800b1eb9005603680151cd201cc03c8e6680e7022c0358c7318de0084700847100e60124728847301760b92039c08f255a05fc4eb8e0c80db4a6c00ac06d002a4364237803d01d1016627d8102802b002c1048635014a010423b80730106082c27d8059054600f401092b101fa005408a86590e9a02cc0b68537096649c48998f5a80e70214052804100b20a8c087880d034a4ac400a821701fa50c408a817b04ba2b4414c8ad280db39bc02c806c80430084237818d24be008403980d906f639ba010c07301b24d24737808b01b24d240398e6f08e239a46398c6f004209dc31784c301260244718817f0306000c706824d12f60cb40a086c310fd008e01184ef083e090400684f115ea09545d4407381b20084039800b0082107c064808d016239b473382ab043a3832058c041004201cc20f80b10016347406092371ff5030604680730042010420f80c9246e0aac7fa821d1ee902c604680730042010420f80c90182032c05882ab219a08747d840cb8082002c65790dc811b01cc06c80210082107c064800b018208041049237002a01b401e808d2266043a064cbbf00b102c60f58174811720dc736402180424d64039808b007a028c728408b8116008203cc4710195008603c80d5016203242358049004203a697d90d8804301cc00580a3004201b41578015128e0a8c68e90d4819302c406a807900e6032405181f700d902c606a80b1212e002c84a908f055608747cb40b180e64bd4058800b01464e1407440e59f663ec49588d1d1ee902c603993850161035603c815d01b2035407292f501f64d2473740fb80164d24074ce6d05563832072c0c10242144472890970226002c84a8d1b173a0aac0bb88b681ab036402c80d503a6428a06ac05900924c0c86c407980f2010406a906281b3028c03940d5a6b201e482140c9a14606fc0d181d280f303541fb80c900e60364024930300f2499c5f590d881b303541fb80c900e6425c03c85fd01b20dec84840d987ee09d206ac0d526b24a9484740d587ee032403980b107ee03249c290968163028c73740738162056c052810b08e2057406a801d253609dc964880700d6024403d824f000208bc03940d5814a042c23884c304ee18bc08a80910126000c0bf8183049a077c19680d4816302c403580d1a6c603cc052810b254e482404f40cb8b1213f40c681090cea4de2058c0a52536042a055c10b014b002c0c5408d810611dc0208635041606ec1ff408b84ee0462039c4bb27c20342026c4fb155100a6017810b014a0026004810b009a020404e804b013e015423f8b0104ca1b1c0e8811504ae058c039808b006e4a7c178926323d200a2045c43d15ee40fc06c812103d22ac2039c265054231ac15993930e9a2afc07f404d9b1201ec025809f022a0274035847f0d8e074412e804d02b6072c05881df0a2e498c0ea811d01e60ae410b81e4809b097403581630d8e07441f581cb0162077c05d811d03d20ae45fb8168805300a40f8400982160294046807b04ca042c025809f08fe007404e816500e601340ad8009087a4a9481f8927023900262838bb709b2002409081e915250136035929f009a12cc08e81e926a901ce04e801d011a01ec132810b0096027c02a86c7022a01cc01b929f162612cc0798d1902be08b411a407384ae)))) (q (q (ReplayFast.packedGroup 6 0xe401e92b1014900b62cf802d092d009e010806b004e01c4055807d06260212013c01b03f23624140842b0242009c2499299089a0a6c09f8549034a0324043402783f21324267805b092e26fc07285430cb21c3c96640218042016c134810280430084009c5fd00250086048801b008201f4239808d01c2008c2c787910d22086c0108495141e0ce200dc05700f200f4035801b005e1664288847523da009c03683130156021697380a480db00bc5df801b1b46009e017801b00f211d42cc851123da01ac5df841f007a02340368643125a0294132802701f501e6017801b012201ac3558075014a01e45da80aa80f34e141aa809280eb1ffc046401b805e001400f859908ea125c012801a80af007c002c02900161ffc046809100d6015c002934d0156107c91b80a4800b00a4005800500ea010404480790b3a1ffc0424089800a01d402080a5001622cc3ff808b0b3a021600d8bbc80eb002c12d8091192a002a02bc0910016328c00580910d56002c02b809104be174c1f5862707f2194432a8529088e19bc8db405780ae00a4002807500ef00fc0204075977a010202bc01b005100fe2ce8022803703d403e40038006006c10a830503c9006e01f83da800b0244005806b0052006c02b80a504be001403a807d0b8e206a03ac02909fa01dc66380aa800b189c345807d1a3212cc40f8075000a4b74049407788e610ac313852304be207c4c8829907fe21e4311800d006a0c3202bc02911662ed403e802ba69a02aa00dc08d08da189c0aa400b803601ac0488029005601f49a6800b0097107c055400b80d602440058d5d1216023468a81210196231a01cd28f011900ae014800b003610ac14081f90966024c4c6858301de125a00dc00b012235740464013804a0232005c041007a002c0098091005201ac00d84690086019c05288b3011a2ad4911889906c60ad4088804a803711d42fe802504a6010c1f69395014e0d8c64584fb0a060cb404680bb243a0a040a38583029e024a005c013008202ac048802908f6148c2128279010a002c08480770072006c20c803b00ae00aa01cc42518520834006803880ef1094614820d003200e600d942a8057109413c80850016042429184251852022419680b304f208342c1847b0036105c20c85e7002e04c429180c1005612cc26c8cab0a66198427d82990c461e5496980e71eee05fc0e2802307ae023a015c06b0a46030423d8cdf061e1b6c015862325a61bcc38f86610cb2037414d87fd02fa032c1088b3f1aea2a743e890308057083c14c823700ee018442980ed0195006e19684251852022405980c108f6337c13c820d00d613bc278856d0ade15ac00d80e9071e3ddc01c92d314f200ac075803b082a032c10f861e8073188c4778293053a0f4a015c06b25a629e407580cb007202fc45b802a8213322c05240e983ce045c0744089841a10940f788790cf20034093942b251a045c0ac4085884a30a423d8cdf041a021402d88790cf221fc00684a72855021623d842519be09e410685830166023413380a5030e094c0498c8b065a0f7c05d919d096633dc43f4013812201ac0848013269a01f2009c08900260212084c40700d601f40098040820b26640b98561035202f49a1916c80eb10ac01a840080431e440ff802080d701ac0508074820711cc20f849681c3167c0704033814200a2009c013097e004c01980cd925a0292019c01300664a94049403380660994009805d0bfa196c80580cd0bea02ac0388899028a12cc0928cf7154a0b3c9664013811a148c05580130051040607f8753031503eea1084550cb102ce05084bf016503e60898d7481eb10ac04640ef81ea11e40778589008103d60148485005d03be2418475005d03a6679862281cb10ac0fc89770c3608dc2b240dd820a0494565897e81b308ac31d80de81ab0bf436440d1803a34640af40cf850a08a4118948d07c20f740d840098022002204dcdc90135025e19680968017002c61340cb80160dca064c00b0251030600582e28177002c75440b58016064a059c00b192102c60058eaa8157002c76e40a580163ac2049c00b1d3102460058ef6811f002c75f408d80163b32045c00b1db102260058ede810b002c770407d80163bca03cc00b1e1101d60058dea80e7002c64f407180163282036c00b1939019e0058c9a80b30cdc99880f48053002c014404d8ef2266440481a6805f002c017404b8bbe14041744049837a0374008804b0271011600580110051006e00d934515e901060058ef0807b002c77a402d8eea1132011c00b1df1008633185550b1e00b200fc00b1ddd005608980ce80270a34011400b811a0dfc00f808d002a00f47338c7318de0084700800b08e209dc31791bd2592331412782571c463834718851d1a1e06740cb82c90b56004a01ec03d011a005423a800b08e20084288859923da007c7008c6f158602ec3178e311c1a095c03a403d811a002c045801fa536002e0468015004202ac024800b0082007c736806d007a0a3484a846b25ea023c8e88fb302fe09b4041851d2302343c140837d241a0d0c16d8680803f023402480150156010402d8021010a18d4155804d027a16649f781eb00ce007c007804511ae016470080f909a220441129333098203b202cc04900824ac40468015015601345df841f03d6) (q (ReplayFast.packedGroup 6 0x762015c58f02bd009654a815d037a1a5c5664017800a498c011400b800a00a40008015050a002c02a85e924b20d0489f8680801700040028027013a01ac0059143013e4e1408e400b800200ac1428015004e145c0058017004a001443485a7030a03fa015c001050a121400a80270a2e002c00b80250d0a18f434081ed000a004436b86f30c2a48443c280bd02e6306c69a91c1053d00968c5805f0059005e00082850056005c012800b03da12140138015005e2b5c2b282e728364b4c04c8031022900ae002801501fd005e000800b050a07b42428027002a1b5c01580df0c7a0b0c34085eb00660efc1a183e1002d00ce0008285002a002c0158027090a037c31e82c30d0217ac28b80050dae07b400d802d03324c8c63083e1064204542d380318002000c8a184850a2e001436b809d242e07a421a80c3157900be00280150b4d00ae00280150b4e00aa016cdd5000100ae122827b00561f4c3e58c10805709ec60987d91889009e005800502be001400a835b005200740808352804b000404e8329000a074436b848500360492010c165033d00560008005002a00a414280110016027403581b502be007405784fd02ca1ffc08d815b0a6a04543a683e3040e18ac458809f23f2496409680f318aa2404131807a802b001401480030002121428b8025258a18ec04e800524c6048436b828503da036400d80110042160c00581e9004e13e41b08105035209ac08a81e1002a48443b88ab7038e0f541b2829f180e2ab2013c00100aa4964109817f009a07840e14025800a008a010c0050042008e0ad87ff002500860018001000a1b5c007828503da121400d80110a2e002c04e926301b2485c962812122de15343b89211029206a405e84f924b204ec0f48115002a4a7c66a826b155e025c556401f8ffe06f200dc00105d60bdc0ca88be8033490c0de401780024c8c45f4013831600a2007c0330001002e000851d0026003c006805500a2001401480db114a005c202800a802f0004009800f00a20154002851d0052036c452800d0802001401482ab02b61ffc0da401584ae0452009c001000a004c12382850051004e000800527e214740cd8019001a00ec02a80ad028e004c0008173241a2d842a284048027000404e806b02b61ffc96e8048801f000412382850065002e000809d00aa028421a400581420002001c081000300bc00180010502004a001c00300fa003c002802f0c82007c1fe85cd014a4ac4005400f805e000c00a800f080e0fdc1384015801e101c002802f005a01f400a8091004617743488c2b229217cc36087231709005603e802f000a00b423b8635171e059c0fd80268007000c00092630119000e018808d003e001400180fd000a07cc0028635005e11dc0078407000249c432c82ad2519000e0028635005e11dc0008003002a099c938865909661d340608536802b4a54002400f801e01f40558005002a18d40178259059a005c96b400f801e024400d808d005e0084066803880434ac4002401b805e012c68a8000802b0244007c00f003e00bc331802a8017028c005400f8cc6001401080aa800b0004007800524c6007a007c0750079001602d800f007a0004017806b000a03dc0468015051a02aa00ac02f0086096c31582a9017222c412180230e9a01dc02082c1011d003e03e8001005e0094140808c800713ec27e85030416020c0584001801e007c0178039000201f4049801500064a94089802f08ea023401f8063092d00560498015055200f200ac05d000604840b081130036003c155801502f22a6200ac05d000604840b081130b2a1ecc00d8001001e0aac5c7817915361f5c07c400180b6024c00092a5011900060238583000601ac0498555000212cc036400181f2490c1d9811302d64fe447680d30a7200542228365060a1bac00380010152018405a8815102620b441f82bb067607741254047800600bc00d8c8f0025000e03c8003011a010404984bb132900c600f802f0057028c00240038082003c00f802f0006272c002400380ae000c03580ab005e00c41204003805e13f40078085083e0804049806700e601c403e8113010e029410b802b1aea08642d1808f0f6603f40309243008e063c0014087805e00dc5be84b327f1021602b80aa80f3003c00f405780ae024c007801f09662652038c02f0b06501202bc093005e0af402b406d83f200ba01cc0a300d5003e049800f015600bc01c89cb00af4e14035402785a21962007c039005e107c02b802708ee01b45bb8071001e100a038ccdf0832106c62785ef045501b60178ba9007100aea02802e804f00e4017802b139602440368bb5004e0294355803c8057016c0358091005601b603e805b00da024c03c802f00d600e421588b30196015c02080a5007a0864038808e80f300e4013802e80e300bc01c842b0122189c5bf80bb02e607f4011868d167d01b60ae8092804300bc05180208073024c046805700b6048401c809100d6044c017804102ba4e140558473122e02ec041806d007a44f403e8425137e008c19c8a590f22023c0b98a9e80db0084017403980b6023403581130071015e02b802f00da10b403580cb00c7107c0318043015501b65df802e80af023402b806b00b7028c017405780ba006c065803980c600ec55a83f7005e02ac166807d227a) (ReplayFast.packedGroup 4 0xc02a800f050a091c013847f01be18f400286d71b9203640838517001a005404e85a70242485c3c2929f00de07a4015826b22e1003600680170002000c0068019001e00140088485013a002c00a86d7003600940918135037a007c34b815b22f2036435d4025802200860359385039e44f4480815b278e035a00dc001013a01ac0058005005a031a006c0010032003c0028011013a01ac0058015001a006c0108025005b010c96e81d8804b4e1409b82a90379008603281ce803701fc9c28134801b000400c800f050a001400580150dae027400d800d00a6014404a800102de2fe405b84851a1e1d8422a941323160cf434483010bee2f2c36088851b25006e000801517f2148400782130f5a00141ad85a502de00641428011090a002c36b809d08762ce400d815b047603c401a80d50b660a9c344401b800a1ffc01040198002003c14280050022002c00a809d00d6015492c824702fe00b42d2835b0032009400d815b087a1ffc0108b388037000436b8285090a372400d8055048e027411d815101e100960008005002a169404e802480330d6c0a4816f005e00640cf402f86b6447409a81431afa04da016c00f02e600041428055048e00140088015013a169c00b80258242005400280ff0002027400281e9001600ac54a802502ba))) (q (ReplayFast.packedGroup 3 0x43e2003c00b001a142400383ed08ce4d9a003c007000a027a003c0050052000402a800d0aaa0014005809d00060a143ff910702b620148fc80f32656001c007807b04be0022007c001000a0034284828500aa441c0bf91df023a00d499580a70aaa49e408a82c924c603b425980d0801b001400181de8017000405080128013000404e913700d5000e002802300020274001800b000a009c0049263278e0004002800b013a01ac00680c5009d0036000800500160274010801a8013000400280088007001402280030002009c23f8dc9000a002c00a86d7013a01ac00780d9001a038c0e68901080a00dc034400d8002) (q (ReplayFast.packedGroup 2 0x3cc08a890100f629d411682512675000e002800303be0004002800b0ffe056c20380070dae0274014815f03a20a14004807b06c200746c08baf01fe045488790f907c6033c101948c801300040058005013a01ac0e8800702be00a402183ed0dae202c08e800901fe3604931801c8013000401a82850366) (ReplayFast.packedGroup 1 0x500520004005809d00d6003400280030136001c36b8485050a1ffc0ad809f02be01548fc925900b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35749 : (runProg 6 (evenMask 217) (s35749,get4 s35749 0) p35749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h102 h108 h114 h120 h134
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s35749 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,Z7554,(R u1 Z9 1)⟩,⟨(R u91 Z971 91),(R Z4556 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1760 u102 102),(R Z5710 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2649,(R (R Z6757 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3829,(R (R Z7769 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1182 88),Z4730,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u101 Z1998 101),Z6025,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2854 u120 120),Z6876,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4154,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1393 91),(R Z5098 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2284 37),Z6365,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2999,Z7163,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z725 16),Z4338,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1530,Z5366,Z1530,Z1530⟩,⟨Z2434,(R (R Z6601 u44 44) u108 108),Z2434,Z2434⟩,⟨Z3204,Z7349,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,Z7703,(R u65 Z29 65)⟩,⟨(R Z1014 u24 24),(R Z4600 u114 114),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1847,(R (R Z5768 u36 36) u114 114),Z1847,Z1847⟩,⟨(R Z2698 u120 120),Z6798,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3874,Z7787,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1254,Z4930,Z1254,Z1254⟩,⟨(R u57 Z2076 57),(R (R Z6144 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2882 u24 24),Z7052,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4188,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1426 91),Z5131,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),(R (R Z6506 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3096,(R (R Z7208 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z770,Z4372,Z770,Z770⟩,⟨Z1547,Z5436,Z1547,Z1547⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6632 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3246,Z7371,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,Z7733,(R u1 Z91 1)⟩,⟨(R u21 Z1053 21),(R Z4659 u120 120),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1880 37),(R (R Z5857 u114 114) u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R Z6841 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z459,Z4074,Z7808,Z459⟩,⟨Z1344,(R Z4992 u36 36),Z1344,Z1344⟩,⟨(R Z2138 u44 44),(R (R Z6206 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2932 121),Z7122,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,(R Z4240 u120 120),Z666,Z666⟩,⟨(R Z1494 u85 85),(R Z5154 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2365,(R (R Z6542 u44 44) u108 108),Z2365,Z2365⟩,⟨(R u121 Z3142 121),Z7255,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u144 144),(R Z4448 u114 114),(R (R u16 (R Z798 u8 8) 16) u144 144),(R (R u16 (R Z798 u8 8) 16) u144 144)⟩,⟨(R u91 Z1584 91),(R Z5488 u114 114),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2551,Z6653,Z2551,Z2551⟩,⟨Z3271,Z7393,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3721,(R (R Z7751 u44 44) u108 108),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u6 Z1115 6),(R Z4690 u114 114),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u37 Z1960 37),Z5976,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),Z6859,(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z499,Z4122,(R (R Z7829 u44 44) u108 108),Z499⟩,⟨(R u27 Z1368 27),Z5076,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2169 u108 108),(R (R Z6266 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2948 57),Z7141,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z684 16),(R Z4292 u114 114),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1511,(R Z5189 u120 120),Z1511,Z1511⟩,⟨Z2395,(R (R Z6573 u44 44) u108 108),Z2395,Z2395⟩,⟨Z3181,(R (R Z7277 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z898,Z4520,Z898,Z898⟩,⟨(R u88 Z1643 88),(R Z5598 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2613,Z6731,Z2613,Z2613⟩,⟨Z3293,(R (R Z7532 u44 44) u108 108),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3408,Z7564,(R u1 Z16 1)⟩,⟨(R u91 Z980 91),(R (R Z4568 u36 36) u114 114),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1786 u36 36) u163 163),(R Z5734 u120 120),(R (R Z1786 u36 36) u163 163),(R (R Z1786 u36 36) u163 163)⟩,⟨Z2656,Z6770,Z2656,Z2656⟩⟩,⟨⟨Z319,Z3835,Z7773,Z319⟩,⟨Z1194,Z4907,Z1194,Z1194⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6102,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨Z2858,Z6880,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z550 91),Z4164,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),(R Z5105 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),Z6372,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7169,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4346 u114 114),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1535,(R (R Z5378 u36 36) u120 120),Z1535,Z1535⟩,⟨(R u16 Z2439 16),Z6605,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3208,(R (R Z7355 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R (R Z7713 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z1019,Z4616,Z1019,Z1019⟩,⟨Z1854,(R (R Z5776 u36 36) u114 114),Z1854,Z1854⟩,⟨(R u37 Z2706 37),Z6802,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u1 Z408 1),Z3881,Z7794,(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4948 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2096 121),Z6155,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),(R (R Z7061 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z618,Z4198,Z618,Z618⟩,⟨(R u91 Z1430 91),Z5137,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2335,Z6514,Z2335,Z2335⟩,⟨(R Z3102 u108 108),Z7239,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4400 u114 114),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1551,Z5447,Z1551,Z1551⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6638 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3258,Z7375,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,Z7738,(R u1 Z101 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),Z4668,(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R u101 Z1894 101),(R Z5871 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2764,Z6845,Z2764,Z2764⟩⟩,⟨⟨Z475,(R Z4084 u36 36),Z7816,Z475⟩,⟨Z1350,(R Z5019 u36 36),Z1350,Z1350⟩,⟨Z2148,Z6218,Z2148,Z2148⟩,⟨(R u121 Z2936 121),Z7128,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R Z1499 u85 85),(R Z5168 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2374,Z6548,Z2374,Z2374⟩,⟨(R u121 Z3150 121),(R (R Z7265 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z830,Z4468,Z830,Z830⟩,⟨(R u91 Z1591 91),(R Z5505 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2555,Z6669,Z2555,Z2555⟩,⟨Z3275,(R (R Z7515 u44 44) u108 108),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3739,Z7755,(R u72 Z172 72)⟩,⟨Z1139,Z4704,Z1139,Z1139⟩,⟨(R u37 Z1970 37),Z5997,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2811,(R (R Z6864 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨Z507,Z4131,Z7833,Z507⟩,⟨(R u91 Z1380 91),(R Z5084 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),Z6273,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2952 57),Z7147,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u6 Z688 6),Z4308,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1517,Z5215,Z1517,Z1517⟩,⟨(R Z2406 u175 175),Z6578,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3192,Z7284,Z3192,Z3192⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z4528,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨Z1659,Z5607,Z1659,Z1659⟩,⟨Z2626,Z6740,Z2626,Z2626⟩,⟨Z3300,Z7540,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z7691,(R u65 Z21 65)⟩,⟨Z992,(R (R Z4576 u36 36) u120 120),Z992,Z992⟩,⟨(R Z1791 u163 163),(R Z5747 u120 120),(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨Z2665,Z6774,Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z3841,(R (R Z7777 u44 44) u108 108),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z4911 u36 36),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6130,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2864,Z7039,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z570 16),Z4172,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1401 27),(R Z5117 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z6377,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7179,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z739,(R Z4355 u120 120),Z739,Z739⟩,⟨Z1539,(R Z5405 u114 114),Z1539,Z1539⟩,⟨Z2449,Z6615,Z2449,Z2449⟩,⟨Z3219,Z7359,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3569,(R (R Z7717 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u88 Z1028 88),(R Z4628 u114 114),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1863,(R (R Z5785 u36 36) u120 120),Z1863,Z1863⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6832 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3886,(R (R Z7799 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4956 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2112,Z6168,Z2112,Z2112⟩,⟨(R u57 Z2923 57),(R (R Z7088 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R Z4214 u36 36),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u21 Z1455 21),(R Z5144 u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2348,Z6523,Z2348,Z2348⟩,⟨(R u57 Z3111 57),Z7245,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z780 16),Z4416,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1558 27),Z5462,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),(R (R Z6642 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3263,(R (R Z7379 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,Z7742,(R u65 Z125 65)⟩,⟨(R u21 Z1100 21),(R Z4674 u114 114),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1898 101),Z5922,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2776 u38 38) u182 182),(R (R Z6849 u44 44) u108 108),(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩⟩,⟨⟨(R (R Z484 u2 2) u138 138),(R Z4098 u114 114),(R (R Z7821 u44 44) u108 108),(R (R Z484 u2 2) u138 138)⟩,⟨Z1354,Z5057,Z1354,Z1354⟩,⟨Z2161,Z6237,Z2161,Z2161⟩,⟨(R u121 Z2940 121),Z7132,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4264,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1503,Z5175,Z1503,Z1503⟩,⟨(R Z2380 u102 102),Z6558,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3168,Z7269,Z3168,Z3168⟩⟩,⟨⟨(R u65 Z859 65),Z4480,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),(R Z5544 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2559,Z6676,Z2559,Z2559⟩,⟨Z3279,Z7522,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3780,Z7760,(R u72 Z179 72)⟩,⟨(R u21 Z1161 21),(R Z4714 u120 120),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1974 37),(R (R Z6003 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2817,(R (R Z6868 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z511,Z4138,Z7848,Z511⟩,⟨(R u91 Z1384 91),Z5089,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2214,Z6280,Z2214,Z2214⟩,⟨(R u57 Z2956 57),(R (R Z7153 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z704,Z4320,Z704,Z704⟩,⟨(R Z1521 u158 158),Z5261,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨Z2418,Z6585,Z2418,Z2418⟩,⟨Z3196,Z7292,Z3196,Z3196⟩⟩,⟨⟨(R Z932 u114 114),(R Z4538 u120 120),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5647 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2639,Z6744,Z2639,Z2639⟩,⟨Z3309,Z7544,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,Z7696,(R u65 Z25 65)⟩,⟨Z1009,(R Z4588 u36 36),Z1009,Z1009⟩,⟨Z1813,Z5751,Z1813,Z1813⟩,⟨Z2693,Z6778,Z2693,Z2693⟩⟩,⟨⟨(R u72 Z335 72),Z3861,(R (R Z7781 u44 44) u108 108),(R u72 Z335 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z4917 u120 120),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2064,Z6136,Z2064,Z2064⟩,⟨Z2871,(R (R Z7046 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R Z589 u44 44),Z4180,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1421 91),Z5124,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z6393,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3076 u44 44),Z7185,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z764,Z4362,Z764,Z764⟩,⟨Z1543,(R Z5421 u36 36),Z1543,Z1543⟩,⟨Z2463,Z6622,Z2463,Z2463⟩,⟨Z3237,Z7366,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3575,Z7724,(R Z87 u70 70)⟩,⟨(R u88 Z1034 88),Z4648,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1868 u108 108),Z5850,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u101 Z2734 101),Z6836,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z441 65),Z4052,Z7804,(R u65 Z441 65)⟩,⟨Z1324,(R Z4969 u36 36),Z1324,Z1324⟩,⟨Z2134,Z6198,Z2134,Z2134⟩,⟨(R u57 Z2928 57),Z7094,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z645,Z4226,Z645,Z645⟩,⟨(R u21 Z1467 21),(R Z5150 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2355 u38 38) u174 174),Z6538,(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,⟨(R u121 Z3132 121),Z7251,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4432 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1570 27),(R (R Z5469 u36 36) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2544,(R (R Z6646 u44 44) u108 108),Z2544,Z2544⟩,⟨Z3267,Z7384,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,Z7746,(R u65 Z130 65)⟩,⟨(R u21 Z1104 21),(R Z4682 u114 114),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1903 101),Z5958,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z6854,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z491,(R Z4108 u120 120),(R (R Z7825 u44 44) u108 108),Z491⟩,⟨Z1358,Z5066,Z1358,Z1358⟩,⟨(R Z2165 u108 108),Z6257,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2944 121),Z7136,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4280,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1507,(R Z5180 u114 114),Z1507,Z1507⟩,⟨Z2386,Z6566,Z2386,Z2386⟩,⟨Z3176,(R (R Z7273 u44 44) u108 108),Z3176,Z3176⟩⟩,⟨⟨Z887,(R Z4500 u120 120),Z887,Z887⟩,⟨(R u16 Z1625 16),Z5591,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2563,Z6689,Z2563,Z2563⟩,⟨Z3283,Z7526,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3789,Z7765,(R u72 Z185 72)⟩,⟨Z1167,Z4722,Z1167,Z1167⟩,⟨(R u101 Z1988 101),Z6016,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2827 u183 183),Z6872,(R Z2827 u183 183),(R Z2827 u183 183)⟩⟩,⟨⟨(R u27 Z522 27),Z4146,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1389 91),Z5093,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2221 u108 108),Z6289,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4328,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R Z1526 u158 158),(R Z5309 u120 120),(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨Z2427,Z6594,Z2427,Z2427⟩,⟨Z3200,Z7318,Z3200,Z3200⟩⟩,⟨⟨(R u27 Z941 27),Z4546,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u162 162),Z5660,(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R Z1733 u36 36) u38 38) u162 162)⟩,⟨Z2645,Z6753,Z2645,Z2645⟩,⟨(R Z3315 u120 120),(R (R Z7548 u44 44) u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3401,Z7560,(R u1 Z10 1)⟩,⟨(R u91 Z973 91),(R Z4560 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5711 u36 36) u114 114),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2651,Z6760,Z2651,Z2651⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3830,Z7770,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1183 88),Z4732,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z1999 101),Z6026,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2855 u120 120),Z6877,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4156,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,Z5099,Z1394,Z1394⟩,⟨(R u37 Z2285 37),Z6369,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7164,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4342,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1531,(R Z5375 u36 36),Z1531,Z1531⟩,⟨Z2435,(R (R Z6602 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3205,Z7350,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R (R Z7705 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R Z1015 u24 24),(R Z4608 u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1848,(R Z5772 u36 36),Z1848,Z1848⟩,⟨(R (R Z2699 u114 114) u120 120),(R (R Z6799 u44 44) u108 108),(R (R Z2699 u114 114) u120 120),(R (R Z2699 u114 114) u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3875,Z7789,(R u88 (R u72 Z398 72) 88)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4942 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2080 57),Z6146,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R Z2884 u24 24),Z7058,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4192,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1427 91),(R Z5134 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,(R (R Z6507 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3099 u108 108),Z7209,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4384 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1548,Z5440,Z1548,Z1548⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6634 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3247,Z7372,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R (R Z7734 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u21 Z1057 21),(R Z4660 u120 120),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1882 37),(R Z5863 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2754,Z6842,Z2754,Z2754⟩⟩,⟨⟨Z463,Z4078,Z7810,Z463⟩,⟨Z1345,Z5005,Z1345,Z1345⟩,⟨(R Z2140 u44 44),Z6209,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2933 121),Z7124,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z668,Z4244,Z668,Z668⟩,⟨(R Z1495 u85 85),(R Z5155 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2367,(R (R Z6543 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u121 Z3143 121),Z7257,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u144 144),(R Z4456 u120 120),(R (R u16 (R Z799 u8 8) 16) u144 144),(R (R u16 (R Z799 u8 8) 16) u144 144)⟩,⟨(R u91 Z1585 91),(R Z5490 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2552,Z6654,Z2552,Z2552⟩,⟨Z3272,Z7395,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z3722,(R (R Z7752 u44 44) u108 108),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1132 88),(R Z4692 u114 114),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1961 37),Z5990,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2806,Z6860,Z2806,Z2806⟩⟩,⟨⟨Z501,Z4126,(R (R Z7830 u44 44) u108 108),Z501⟩,⟨(R u27 Z1377 27),(R Z5078 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,(R (R Z6267 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2949 57),Z7144,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R u6 Z685 6) 16),Z4296,(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,⟨Z1512,Z5190,Z1512,Z1512⟩,⟨Z2401,(R (R Z6574 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3186,Z7279,Z3186,Z3186⟩⟩,⟨⟨Z901,Z4524,Z901,Z901⟩,⟨(R u88 Z1647 88),Z5601,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2616,Z6732,Z2616,Z2616⟩,⟨Z3294,Z7536,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z3410,Z7565,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨(R u91 Z982 91),(R Z4570 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1787 u36 36) u163 163),Z5735,(R (R Z1787 u36 36) u163 163),(R (R Z1787 u36 36) u163 163)⟩,⟨Z2658,Z6771,Z2658,Z2658⟩⟩,⟨⟨Z320,Z3837,Z7774,Z320⟩,⟨(R Z1200 u85 85),Z4908,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6104,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2860,Z6882,Z2860,Z2860⟩⟩,⟨⟨(R u91 Z554 91),(R Z4166 u114 114),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z5108,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),(R (R Z6373 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7172,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4348 u114 114),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1536,(R Z5379 u36 36),Z1536,Z1536⟩,⟨Z2443,Z6607,Z2443,Z2443⟩,⟨Z3209,Z7356,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R (R Z7714 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u88 Z1022 88),Z4620,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1856,(R (R Z5779 u36 36) u120 120),Z1856,Z1856⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6805,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,Z7795,(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4949,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2100 121),Z6162,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2917 57),Z7063,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z621,Z4204,Z621,Z621⟩,⟨Z1446,(R Z5138 u36 36),Z1446,Z1446⟩,⟨Z2341,Z6519,Z2341,Z2341⟩,⟨(R Z3103 u108 108),(R (R Z7241 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z775 u80 80),Z4404,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1552,Z5451,Z1552,Z1552⟩,⟨Z2488,(R (R Z6639 u44 44) u108 108),Z2488,Z2488⟩,⟨Z3259,Z7376,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,Z7739,(R u1 Z103 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),Z4670,(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R u101 Z1895 101),Z5872,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2766,Z6846,Z2766,Z2766⟩⟩,⟨⟨Z478,Z4088,(R (R Z7818 u44 44) u108 108),Z478⟩,⟨Z1351,(R Z5036 u114 114),Z1351,Z1351⟩,⟨Z2150,Z6220,Z2150,Z2150⟩,⟨(R u121 Z2937 121),Z7129,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4254,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1500,Z5171,Z1500,Z1500⟩,⟨(R Z2376 u102 102),Z6550,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3155,Z7266,Z3155,Z3155⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4470,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1592 91),(R Z5511 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2556,Z6670,Z2556,Z2556⟩,⟨Z3276,Z7518,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3763,Z7756,(R u72 Z174 72)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4708,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1971 37),Z5999,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2813,(R (R Z6865 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨Z508,Z4132,Z7836,Z508⟩,⟨(R u91 Z1381 91),Z5085,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),Z6274,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2953 57),Z7148,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u6 Z689 6),Z4312,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1518,Z5221,Z1518,Z1518⟩,⟨Z2409,Z6581,Z2409,Z2409⟩,⟨Z3193,Z7288,Z3193,Z3193⟩⟩,⟨⟨Z920,(R Z4530 u114 114),Z920,Z920⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5613 u36 36) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2627,(R (R Z6741 u44 44) u108 108),Z2627,Z2627⟩,⟨Z3302,Z7541,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7693,(R u65 Z22 65)⟩,⟨Z999,(R Z4578 u36 36),Z999,Z999⟩,⟨Z1799,(R Z5748 u120 120),Z1799,Z1799⟩,⟨Z2681,Z6775,Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z3858,(R (R Z7778 u44 44) u108 108),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4912,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u72 Z2046 72),Z6132,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2865,Z7042,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z576 16),(R Z4174 u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1402 27),Z5120,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z6382,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,Z7180,Z3052,Z3052⟩⟩,⟨⟨Z750,(R Z4356 u120 120),Z750,Z750⟩,⟨Z1540,(R Z5408 u120 120),Z1540,Z1540⟩,⟨(R u16 Z2450 16),Z6617,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3233,Z7360,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,Z7719,(R u65 Z69 65)⟩,⟨Z1029,(R Z4636 u120 120),Z1029,Z1029⟩,⟨(R Z1865 u108 108),(R Z5847 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6833,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z429,Z3903,(R (R Z7800 u44 44) u108 108),Z429⟩,⟨Z1307,Z4957,Z1307,Z1307⟩,⟨Z2117,Z6170,Z2117,Z2117⟩,⟨(R u57 Z2924 57),Z7089,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z4216 u36 36),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u21 Z1456 21),Z5145,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R Z2351 u38 38) u174 174),Z6525,(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,⟨(R u57 Z3112 57),Z7248,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z781 16),Z4420,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1559 27),(R Z5466 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R (R Z6643 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3264,(R (R Z7380 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7743,(R u65 Z126 65)⟩,⟨(R u21 (R u6 Z1101 6) 21),(R Z4676 u114 114),(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u101 Z1899 101),Z5923,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2777 u38 38) u182 182),Z6850,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩⟩,⟨⟨(R (R Z485 u2 2) u138 138),(R Z4100 u114 114),(R (R Z7822 u44 44) u108 108),(R (R Z485 u2 2) u138 138)⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨Z2162,Z6238,Z2162,Z2162⟩,⟨(R u121 Z2941 121),Z7133,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u6 Z676 6),Z4268,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1504,Z5176,Z1504,Z1504⟩,⟨(R Z2381 u102 102),Z6560,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3172,Z7270,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z866 65),Z4484,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1603,(R (R Z5547 u36 36) u120 120),Z1603,Z1603⟩,⟨Z2560,Z6678,Z2560,Z2560⟩,⟨Z3280,Z7523,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3784,Z7761,(R u72 Z180 72)⟩,⟨(R u21 Z1162 21),(R Z4716 u120 120),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1985 101),(R (R Z6004 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2819,Z6869,Z2819,Z2819⟩⟩,⟨⟨(R u27 Z515 27),Z4140,Z7849,(R u27 Z515 27)⟩,⟨(R u91 Z1385 91),Z5090,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2217 u108 108),Z6282,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z707,Z4322,Z707,Z707⟩,⟨(R Z1522 u158 158),Z5265,(R Z1522 u158 158),(R Z1522 u158 158)⟩,⟨Z2420,Z6589,Z2420,Z2420⟩,⟨Z3197,Z7310,Z3197,Z3197⟩⟩,⟨⟨(R Z933 u114 114),(R Z4540 u120 120),(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5649 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2641,Z6746,Z2641,Z2641⟩,⟨(R Z3311 u120 120),Z7545,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R (R Z7698 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R Z1010 u24 24),Z4592,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1814,Z5752,Z1814,Z1814⟩,⟨(R (R Z2694 u114 114) u120 120),Z6795,(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨Z352,Z3862,Z7783,Z352⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4918,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u57 Z2067 57),(R (R Z6141 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2873,Z7047,Z2873,Z2873⟩⟩,⟨⟨Z593,Z4182,Z593,Z593⟩,⟨(R u91 Z1422 91),Z5125,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z6494,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3089,Z7187,Z3089,Z3089⟩⟩,⟨⟨Z765,Z4364,Z765,Z765⟩,⟨Z1544,Z5424,Z1544,Z1544⟩,⟨Z2464,Z6624,Z2464,Z2464⟩,⟨Z3239,Z7368,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z7727,Z88⟩,⟨Z1035,(R Z4650 u114 114),Z1035,Z1035⟩,⟨(R Z1869 u108 108),Z5851,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2738 101),Z6837,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z443 65),Z4054,Z7805,(R u65 Z443 65)⟩,⟨Z1329,Z4972,Z1329,Z1329⟩,⟨Z2135,Z6201,Z2135,Z2135⟩,⟨(R u57 Z2929 57),Z7118,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z647,Z4228,Z647,Z647⟩,⟨Z1470,(R (R Z5151 u36 36) u114 114),Z1470,Z1470⟩,⟨Z2356,Z6539,Z2356,Z2356⟩,⟨(R u121 Z3136 121),Z7252,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4436,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1571 27),(R Z5471 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2545,(R (R Z6647 u44 44) u108 108),Z2545,Z2545⟩,⟨Z3268,Z7385,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R (R Z7748 u44 44) u108 108),Z139⟩,⟨(R u21 (R u6 Z1105 6) 21),(R Z4684 u114 114),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5965,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R Z6856 u44 44) u108 108),(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z492,Z4112,(R (R Z7826 u44 44) u108 108),Z492⟩,⟨(R u27 Z1362 27),Z5072,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2166 u108 108),Z6258,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2945 121),Z7137,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z681,Z4284,Z681,Z681⟩,⟨Z1508,(R Z5183 u120 120),Z1508,Z1508⟩,⟨Z2388,Z6569,Z2388,Z2388⟩,⟨Z3178,(R (R Z7274 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z892,Z4504,Z892,Z892⟩,⟨(R Z1628 u24 24),(R Z5594 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z6690,Z2594,Z2594⟩,⟨Z3284,Z7528,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3826,Z7766,(R u72 Z186 72)⟩,⟨(R Z1173 u24 24),Z4724,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1995 101),Z6018,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2845,Z6873,Z2845,Z2845⟩⟩,⟨⟨(R u27 Z524 27),Z4148,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1390 91),Z5095,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,Z6357,Z2276,Z2276⟩,⟨(R u121 Z2979 121),Z7159,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4330 u36 36),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1527,Z5312,Z1527,Z1527⟩,⟨Z2429,Z6597,Z2429,Z2429⟩,⟨Z3201,Z7343,Z3201,Z3201⟩⟩,⟨⟨(R u27 Z944 27),Z4548,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),Z5661,(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162)⟩,⟨Z2646,Z6754,Z2646,Z2646⟩,⟨(R Z3316 u120 120),(R (R Z7549 u44 44) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3403,Z7561,(R u1 Z11 1)⟩,⟨(R u91 Z977 91),(R Z4564 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5714 u36 36),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2652,Z6768,Z2652,Z2652⟩⟩,⟨⟨Z300,Z3832,Z7771,Z300⟩,⟨(R u88 Z1184 88),Z4904,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u101 Z2000 101),Z6027,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2856 u120 120),Z6878,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4162,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),Z5100,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2287 37),Z6370,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7167,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z727 16),Z4343,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1532,(R (R Z5376 u36 36) u114 114),Z1532,Z1532⟩,⟨Z2437,(R (R Z6603 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3206,Z7353,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z7709,(R u65 Z31 65)⟩,⟨(R u88 Z1016 88),Z4612,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1850,(R Z5773 u36 36),Z1850,Z1850⟩,⟨Z2700,Z6800,Z2700,Z2700⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u80 80),Z3879,Z7792,(R (R u72 (R Z401 u70 70) 72) u80 80)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4945,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2083 57),Z6150,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z2885 u24 24),Z7059,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4194,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1428 91),Z5135,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2330,(R (R Z6508 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3100,Z7212,Z3100,Z3100⟩⟩,⟨⟨(R Z772 u80 80),Z4396,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1549,Z5441,Z1549,Z1549⟩,⟨(R Z2485 u80 80),(R (R Z6636 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3251,Z7373,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,Z7736,(R u1 Z99 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),Z4662,(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R u37 Z1885 37),(R Z5869 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2755,Z6843,Z2755,Z2755⟩⟩,⟨⟨Z471,Z4080,Z7811,Z471⟩,⟨Z1347,(R (R Z5015 u36 36) u114 114),Z1347,Z1347⟩,⟨(R Z2141 u44 44),Z6210,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2934 121),Z7125,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z669,Z4246,Z669,Z669⟩,⟨Z1496,Z5158,Z1496,Z1496⟩,⟨Z2368,(R (R Z6544 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u121 Z3144 121),(R (R Z7258 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u144 144),Z4460,(R (R u16 (R Z801 u8 8) 16) u144 144),(R (R u16 (R Z801 u8 8) 16) u144 144)⟩,⟨(R u91 Z1586 91),Z5491,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2553,Z6657,Z2553,Z2553⟩,⟨Z3273,Z7512,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z3724,(R (R Z7753 u44 44) u108 108),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1134 88),(R Z4696 u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1962 37),Z5993,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2807,Z6861,Z2807,Z2807⟩⟩,⟨⟨Z504,Z4128,(R (R Z7831 u44 44) u108 108),Z504⟩,⟨(R u91 Z1378 91),(R Z5082 u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2181,Z6269,Z2181,Z2181⟩,⟨(R u57 Z2950 57),(R (R Z7145 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 (R u6 Z686 6) 16),(R Z4300 u120 120),(R u16 (R u6 Z686 6) 16),(R u16 (R u6 Z686 6) 16)⟩,⟨Z1513,(R Z5212 u36 36),Z1513,Z1513⟩,⟨(R Z2404 u175 175),(R (R Z6575 u44 44) u108 108),(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3187,Z7280,Z3187,Z3187⟩⟩,⟨⟨(R (R Z904 u2 2) u146 146),Z4526,(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R u88 Z1650 88),Z5605,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2621,Z6737,Z2621,Z2621⟩,⟨Z3296,Z7537,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z7688,(R u65 Z19 65)⟩,⟨Z985,(R Z4572 u36 36),Z985,Z985⟩,⟨(R (R Z1788 u36 36) u163 163),Z5736,(R (R Z1788 u36 36) u163 163),(R (R Z1788 u36 36) u163 163)⟩,⟨Z2660,(R (R Z6772 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),Z3839,Z7775,(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R u88 Z1228 88),Z4909,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6106,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2861,Z6883,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z557 91),(R Z4168 u114 114),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),Z5115,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),(R (R Z6374 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7177,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4350,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1537,(R Z5403 u114 114),Z1537,Z1537⟩,⟨(R u16 Z2444 16),Z6609,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3210,Z7357,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R (R Z7715 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u88 Z1026 88),Z4624,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1857,(R Z5780 u36 36),Z1857,Z1857⟩,⟨(R u37 Z2714 37),Z6829,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u1 Z415 1),Z3884,(R (R Z7797 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4953,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2102 121),Z6163,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2918 57),Z7084,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z630,Z4206,Z630,Z630⟩,⟨Z1447,Z5139,Z1447,Z1447⟩,⟨Z2342,Z6520,Z2342,Z2342⟩,⟨Z3105,Z7242,Z3105,Z3105⟩⟩,⟨⟨Z776,(R Z4408 u120 120),Z776,Z776⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨(R u57 Z2490 57),(R (R Z6640 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,(R (R Z7377 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,Z7740,(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),Z4671,(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R u101 Z1896 101),Z5918,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2768,Z6847,Z2768,Z2768⟩⟩,⟨⟨(R (R Z480 u2 2) u138 138),Z4094,(R (R Z7819 u44 44) u108 108),(R (R Z480 u2 2) u138 138)⟩,⟨Z1352,(R Z5038 u120 120),Z1352,Z1352⟩,⟨Z2152,Z6222,Z2152,Z2152⟩,⟨(R u121 Z2938 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 (R u6 Z673 6) 16),Z4256,(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨Z1501,(R Z5172 u114 114),Z1501,Z1501⟩,⟨(R Z2377 u102 102),Z6554,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3158,Z7267,Z3158,Z3158⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4472,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1596 91),(R Z5532 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2557,Z6673,Z2557,Z2557⟩,⟨Z3277,Z7519,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z175,Z3775,Z7758,Z175⟩,⟨Z1148,(R Z4710 u120 120),Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R (R Z6001 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2815,(R (R Z6866 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨Z509,Z4134,Z7844,Z509⟩,⟨(R u91 Z1382 91),Z5086,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2196,Z6277,Z2196,Z2196⟩,⟨(R u57 Z2954 57),Z7150,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u6 Z691 6),Z4316,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1519,Z5236,Z1519,Z1519⟩,⟨Z2414,Z6582,Z2414,Z2414⟩,⟨Z3194,Z7290,Z3194,Z3194⟩⟩,⟨⟨Z930,(R Z4532 u114 114),Z930,Z930⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5634 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2630,Z6742,Z2630,Z2630⟩,⟨Z3303,Z7542,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7694,(R u65 Z23 65)⟩,⟨Z1003,(R Z4580 u36 36),Z1003,Z1003⟩,⟨Z1811,(R Z5749 u120 120),Z1811,Z1811⟩,⟨Z2682,Z6776,Z2682,Z2682⟩⟩,⟨⟨(R u72 Z331 72),Z3859,(R (R Z7779 u44 44) u108 108),(R u72 Z331 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4914,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u72 Z2055 72),Z6134,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2867,Z7044,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z577 16),(R Z4176 u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1403 27),(R Z5121 u114 114),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z6387,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3074,(R (R Z7181 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z761,Z4358,Z761,Z761⟩,⟨Z1541,Z5409,Z1541,Z1541⟩,⟨(R u16 Z2451 16),Z6619,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3234,Z7362,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7720,(R u65 Z70 65)⟩,⟨Z1031,Z4644,Z1031,Z1031⟩,⟨(R Z1866 u108 108),(R Z5848 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u101 Z2729 101),Z6834,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3915,(R (R Z7801 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1318,Z4959,Z1318,Z1318⟩,⟨Z2122,Z6194,Z2122,Z2122⟩,⟨(R u57 Z2925 57),Z7091,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4220,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1457,Z5146,Z1457,Z1457⟩,⟨(R (R Z2353 u38 38) u174 174),Z6534,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u57 Z3118 57),Z7249,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4424,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1560 27),(R (R Z5467 u36 36) u114 114),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),(R (R Z6644 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3265,(R (R Z7381 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,Z7744,(R u65 Z127 65)⟩,⟨(R u21 Z1102 21),(R (R Z4678 u114 114) u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1901 101),Z5946,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2778 u38 38) u182 182),Z6851,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨Z486,Z4104,(R (R Z7823 u44 44) u108 108),Z486⟩,⟨Z1356,Z5062,Z1356,Z1356⟩,⟨Z2163,Z6249,Z2163,Z2163⟩,⟨(R u121 Z2942 121),Z7134,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z678,Z4272,Z678,Z678⟩,⟨Z1505,Z5177,Z1505,Z1505⟩,⟨Z2382,Z6562,Z2382,Z2382⟩,⟨Z3173,Z7271,Z3173,Z3173⟩⟩,⟨⟨(R Z878 u85 85),Z4488,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,(R Z5549 u36 36),Z1606,Z1606⟩,⟨Z2561,Z6681,Z2561,Z2561⟩,⟨Z3281,(R (R Z7524 u44 44) u108 108),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z181,Z3786,Z7763,Z181⟩,⟨(R u21 Z1163 21),(R Z4718 u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1986 101),Z6005,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2821,Z6870,Z2821,Z2821⟩⟩,⟨⟨(R u27 Z518 27),Z4142,Z7851,(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),Z5091,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2219 u108 108),Z6285,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),(R (R Z7155 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z716,Z4324,Z716,Z716⟩,⟨(R Z1524 u158 158),(R Z5294 u120 120),(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨Z2421,Z6590,Z2421,Z2421⟩,⟨Z3198,(R (R Z7313 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z934 u114 114),Z4542,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5656,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2642,Z6747,Z2642,Z2642⟩,⟨(R Z3312 u120 120),(R (R Z7546 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,Z7701,(R u65 Z27 65)⟩,⟨(R Z1011 u24 24),Z4596,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1817,(R Z5754 u36 36),Z1817,Z1817⟩,⟨(R (R Z2695 u114 114) u120 120),Z6796,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3863,Z7785,(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4919,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u57 Z2070 57),(R (R Z6142 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2876,Z7048,Z2876,Z2876⟩⟩,⟨⟨Z605,Z4184,Z605,Z605⟩,⟨(R u91 Z1423 91),Z5127,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z6498,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3091,Z7204,Z3091,Z3091⟩⟩,⟨⟨Z766,Z4366,Z766,Z766⟩,⟨Z1545,Z5431,Z1545,Z1545⟩,⟨Z2469,(R (R Z6629 u44 44) u108 108),Z2469,Z2469⟩,⟨Z3240,Z7369,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,Z7728,(R u1 Z89 1)⟩,⟨Z1039,(R Z4652 u114 114),Z1039,Z1039⟩,⟨(R Z1870 u108 108),(R (R Z5853 u114 114) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u101 Z2740 101),Z6839,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z450 65),Z4062,Z7806,(R u65 Z450 65)⟩,⟨Z1330,(R Z4981 u36 36),Z1330,Z1330⟩,⟨Z2136,Z6203,Z2136,Z2136⟩,⟨(R u121 Z2930 121),Z7119,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z648,(R Z4230 u114 114),Z648,Z648⟩,⟨Z1476,(R Z5152 u36 36),Z1476,Z1476⟩,⟨Z2358,Z6540,Z2358,Z2358⟩,⟨(R u121 Z3137 121),Z7253,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z793 16),Z4444,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1572 27),Z5481,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2547,(R (R Z6648 u44 44) u108 108),Z2547,Z2547⟩,⟨Z3269,Z7387,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R (R Z7749 u44 44) u108 108),Z141⟩,⟨(R u6 Z1112 6),(R Z4686 u114 114),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z1958,Z5973,Z1958,Z1958⟩,⟨(R (R Z2803 u102 102) u120 120),Z6857,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z496,Z4114,(R (R Z7827 u44 44) u108 108),Z496⟩,⟨(R u27 Z1364 27),Z5073,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2167 u108 108),Z6261,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2946,(R (R Z7138 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u6 Z682 6) 16),Z4288,(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,⟨Z1509,Z5184,Z1509,Z1509⟩,⟨Z2389,Z6571,Z2389,Z2389⟩,⟨Z3179,(R (R Z7275 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨Z894,Z4512,Z894,Z894⟩,⟨(R u88 Z1634 88),Z5595,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2600,Z6691,Z2600,Z2600⟩,⟨(R Z3287 u192 192),Z7529,(R Z3287 u192 192),(R Z3287 u192 192)⟩⟩⟩,⟨⟨⟨Z187,Z3827,Z7767,Z187⟩,⟨(R u88 Z1180 88),Z4726,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z1996 101),Z6021,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2850,Z6874,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z528 27),(R Z4150 u36 36),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1391 91),(R Z5096 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),Z6362,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),Z7161,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z4332 u36 36),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1528,Z5320,Z1528,Z1528⟩,⟨Z2430,Z6598,Z2430,Z2430⟩,⟨Z3202,(R (R Z7346 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u27 Z945 27),Z4550,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R (R Z5668 u36 36) u120 120),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162)⟩,⟨Z2647,Z6755,Z2647,Z2647⟩,⟨Z3337,(R (R Z7550 u44 44) u108 108),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3407,Z7562,(R u1 Z15 1)⟩,⟨(R u91 Z979 91),(R (R Z4566 u36 36) u114 114),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,(R Z5732 u114 114),Z1765,Z1765⟩,⟨Z2654,Z6769,Z2654,Z2654⟩⟩,⟨⟨Z317,Z3833,Z7772,Z317⟩,⟨Z1193,Z4905,Z1193,Z1193⟩,⟨Z2011,Z6028,Z2011,Z2011⟩,⟨(R Z2857 u120 120),Z6879,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4163,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),Z5102,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2290 37),Z6371,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7168,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4344,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1533,(R Z5377 u36 36),Z1533,Z1533⟩,⟨Z2438,(R (R Z6604 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3207,Z7354,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7712 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1018,Z4614,Z1018,Z1018⟩,⟨Z1851,(R (R (R Z5775 u36 36) u114 114) u120 120),Z1851,Z1851⟩,⟨(R u37 Z2703 37),Z6801,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z406,Z3880,Z7793,Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4946 u114 114),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2093 121),Z6153,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2914 57),Z7060,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4196,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1429 91),Z5136,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2332,Z6509,Z2332,Z2332⟩,⟨(R Z3101 u108 108),Z7238,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4398 u114 114),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1550,Z5443,Z1550,Z1550⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6637 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3257,Z7374,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,Z7737,(R u1 Z100 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),Z4664,(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R Z5870 u120 120),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2758,Z6844,Z2758,Z2758⟩⟩,⟨⟨Z472,(R Z4083 u36 36),Z7814,Z472⟩,⟨Z1349,(R (R Z5017 u36 36) u120 120),Z1349,Z1349⟩,⟨(R Z2143 u44 44),Z6214,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2935 121),Z7127,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z670,Z4250,Z670,Z670⟩,⟨(R Z1498 u85 85),Z5165,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2371,Z6546,Z2371,Z2371⟩,⟨(R u121 Z3149 121),Z7261,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u144 144),Z4464,(R (R u16 (R Z803 u8 8) 16) u144 144),(R (R u16 (R Z803 u8 8) 16) u144 144)⟩,⟨(R u91 Z1590 91),Z5493,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2554,Z6665,Z2554,Z2554⟩,⟨Z3274,Z7513,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z3733,Z7754,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1136 88),Z4700,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1969 37),Z5994,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2808,(R (R Z6863 u44 44) u108 108),Z2808,Z2808⟩⟩,⟨⟨Z506,Z4130,(R (R Z7832 u44 44) u108 108),Z506⟩,⟨(R u91 Z1379 91),Z5083,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2188,Z6270,Z2188,Z2188⟩,⟨(R u57 Z2951 57),Z7146,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4304,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1515,Z5214,Z1515,Z1515⟩,⟨(R Z2405 u175 175),(R (R Z6576 u44 44) u108 108),(R Z2405 u175 175),(R Z2405 u175 175)⟩,⟨Z3188,Z7283,Z3188,Z3188⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z4527,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R Z1655 u80 80),Z5606,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2623,Z6738,Z2623,Z2623⟩,⟨Z3297,(R (R Z7539 u44 44) u108 108),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R (R Z7690 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z989,(R (R Z4574 u36 36) u120 120),Z989,Z989⟩,⟨(R (R Z1789 u36 36) u163 163),Z5737,(R (R Z1789 u36 36) u163 163),(R (R Z1789 u36 36) u163 163)⟩,⟨Z2662,Z6773,Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z3840,(R (R Z7776 u44 44) u108 108),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u88 Z1229 88),Z4910,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6114,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨Z2862,Z7037,Z2862,Z2862⟩⟩,⟨⟨Z565,Z4170,Z565,Z565⟩,⟨(R u27 Z1400 27),Z5116,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2299,(R (R Z6375 u44 44) u108 108),Z2299,Z2299⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7178,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4352,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1538,(R (R Z5404 u114 114) u120 120),Z1538,Z1538⟩,⟨(R u16 Z2445 16),Z6613,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3211,Z7358,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3568,(R (R Z7716 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u88 Z1027 88),(R Z4626 u114 114),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1860,(R (R Z5783 u36 36) u120 120),Z1860,Z1860⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6830,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3885,(R (R Z7798 u44 44) u108 108),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4954,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2106 121),Z6166,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2921 57),Z7087,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z637,Z4210,Z637,Z637⟩,⟨(R u21 Z1449 21),Z5141,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2345,Z6522,Z2345,Z2345⟩,⟨(R u57 Z3106 57),Z7244,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z778 16),Z4412,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1554 27),Z5457,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2493 57),(R (R Z6641 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3262,(R (R Z7378 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R (R Z7741 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1095,Z4672,Z1095,Z1095⟩,⟨(R u101 Z1897 101),Z5919,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2771,Z6848,Z2771,Z2771⟩⟩,⟨⟨(R (R Z481 u2 2) u138 138),Z4096,(R (R Z7820 u44 44) u108 108),(R (R Z481 u2 2) u138 138)⟩,⟨Z1353,Z5039,Z1353,Z1353⟩,⟨Z2160,Z6226,Z2160,Z2160⟩,⟨(R u121 Z2939 121),Z7131,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4260,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1502,(R Z5174 u120 120),Z1502,Z1502⟩,⟨(R Z2379 u102 102),Z6556,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3160,Z7268,Z3160,Z3160⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4476 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1597 91),Z5535,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2558,Z6674,Z2558,Z2558⟩,⟨Z3278,Z7520,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3776,Z7759,(R u72 Z178 72)⟩,⟨(R u21 Z1160 21),(R Z4712 u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1973 37),(R (R Z6002 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2816,(R (R Z6867 u44 44) u108 108),Z2816,Z2816⟩⟩,⟨⟨Z510,Z4136,Z7846,Z510⟩,⟨(R u91 Z1383 91),Z5088,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2207,Z6279,Z2207,Z2207⟩,⟨(R u57 Z2955 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z703,Z4318,Z703,Z703⟩,⟨Z1520,Z5257,Z1520,Z1520⟩,⟨Z2415,Z6583,Z2415,Z2415⟩,⟨Z3195,Z7291,Z3195,Z3195⟩⟩,⟨⟨(R Z931 u114 114),Z4536,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5635,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2632,Z6743,Z2632,Z2632⟩,⟨Z3306,Z7543,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3508,Z7695,(R u65 Z24 65)⟩,⟨Z1005,(R Z4584 u36 36),Z1005,Z1005⟩,⟨Z1812,Z5750,Z1812,Z1812⟩,⟨Z2683,Z6777,Z2683,Z2683⟩⟩,⟨⟨(R u72 Z334 72),Z3860,(R (R Z7780 u44 44) u108 108),(R u72 Z334 72)⟩,⟨(R u88 Z1238 88),(R Z4915 u114 114),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R Z2058 u102 102) u120 120),Z6135,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨Z2870,Z7045,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z582 16),Z4178,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1404 27),(R Z5123 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z6390,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3075 u44 44),Z7184,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z763,Z4360,Z763,Z763⟩,⟨Z1542,(R Z5412 u120 120),Z1542,Z1542⟩,⟨(R u16 Z2455 16),Z6621,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3236,(R (R Z7363 u44 44) u108 108),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z7723,(R u65 Z71 65)⟩,⟨(R u88 Z1033 88),Z4646,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1867,(R Z5849 u120 120),Z1867,Z1867⟩,⟨(R u101 Z2732 101),Z6835,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z437 65),Z4050,(R (R Z7802 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1319,Z4964,Z1319,Z1319⟩,⟨Z2126,Z6196,Z2126,Z2126⟩,⟨(R u57 Z2926 57),Z7092,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4224,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u21 Z1461 21),(R Z5148 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2354 u38 38) u174 174),Z6536,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,⟨(R u57 Z3124 57),(R (R Z7250 u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u16 Z784 16),Z4428,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1564 27),(R Z5468 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2537 u114 114),(R (R Z6645 u44 44) u108 108),(R Z2537 u114 114),(R Z2537 u114 114)⟩,⟨Z3266,(R (R Z7382 u44 44) u108 108),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3713,Z7745,(R u65 Z129 65)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R (R Z4680 u114 114) u120 120),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1902 101),Z5950,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2788,Z6853,Z2788,Z2788⟩⟩,⟨⟨Z488,(R Z4106 u120 120),(R (R Z7824 u44 44) u108 108),Z488⟩,⟨Z1357,Z5065,Z1357,Z1357⟩,⟨(R Z2164 u108 108),Z6254,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2943 121),Z7135,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u6 Z679 6),(R Z4276 u36 36),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1506,(R (R Z5179 u114 114) u120 120),Z1506,Z1506⟩,⟨Z2383,Z6564,Z2383,Z2383⟩,⟨Z3174,(R (R Z7272 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z883,(R Z4490 u114 114),Z883,Z883⟩,⟨(R u16 Z1622 16),Z5587,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2562,Z6682,Z2562,Z2562⟩,⟨Z3282,Z7525,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3787,Z7764,(R u72 Z184 72)⟩,⟨(R u21 Z1164 21),(R Z4720 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1987 101),Z6010,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2824,Z6871,Z2824,Z2824⟩⟩,⟨⟨(R u27 Z520 27),Z4144,Z7852,(R u27 Z520 27)⟩,⟨(R u91 Z1388 91),(R Z5092 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2220 u108 108),Z6286,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4326,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R Z1525 u158 158),Z5297,(R Z1525 u158 158),(R Z1525 u158 158)⟩,⟨Z2424,Z6593,Z2424,Z2424⟩,⟨Z3199,Z7317,Z3199,Z3199⟩⟩,⟨⟨(R Z935 u114 114),Z4544,(R Z935 u114 114),(R Z935 u114 114)⟩,⟨Z1712,(R Z5659 u120 120),Z1712,Z1712⟩,⟨Z2644,Z6748,Z2644,Z2644⟩,⟨(R Z3314 u120 120),(R (R Z7547 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3515,Z7702,(R u65 Z28 65)⟩,⟨(R Z1012 u24 24),(R Z4598 u114 114),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1845,(R Z5759 u36 36),Z1845,Z1845⟩,⟨(R (R Z2696 u114 114) u120 120),Z6797,(R (R Z2696 u114 114) u120 120),(R (R Z2696 u114 114) u120 120)⟩⟩,⟨⟨(R u72 Z386 72),Z3864,Z7786,(R u72 Z386 72)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4920,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u57 Z2074 57),(R (R Z6143 u44 44) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2881 u24 24),Z7049,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z612 u80 80),Z4186,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1424 91),(R Z5128 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),(R (R Z6505 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3093,Z7207,Z3093,Z3093⟩⟩,⟨⟨Z768,Z4368,Z768,Z768⟩,⟨Z1546,Z5432,Z1546,Z1546⟩,⟨Z2475,(R (R Z6630 u44 44) u108 108),Z2475,Z2475⟩,⟨Z3245,(R (R Z7370 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,Z7730,(R u1 Z90 1)⟩,⟨(R u21 Z1044 21),(R Z4658 u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1879 37),(R Z5854 u114 114),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2748 u85 85),Z6840,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z455,Z4072,Z7807,Z455⟩,⟨Z1331,Z4984,Z1331,Z1331⟩,⟨Z2137,Z6204,Z2137,Z2137⟩,⟨(R u121 Z2931 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,(R Z4238 u120 120),Z665,Z665⟩,⟨Z1483,(R (R Z5153 u36 36) u120 120),Z1483,Z1483⟩,⟨Z2361,(R (R Z6541 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u121 Z3138 121),Z7254,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4446 u114 114),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1580 91),Z5487,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2548,(R (R Z6650 u44 44) u108 108),Z2548,Z2548⟩,⟨Z3270,Z7388,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z149,Z3719,(R (R Z7750 u44 44) u108 108),Z149⟩,⟨(R u6 Z1114 6),(R Z4688 u114 114),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u37 Z1959 37),Z5974,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2804 u102 102) u114 114),Z6858,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨Z497,Z4116,(R (R Z7828 u44 44) u108 108),Z497⟩,⟨(R u27 Z1367 27),Z5075,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2168,Z6263,Z2168,Z2168⟩,⟨(R u57 Z2947 57),Z7140,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4290 u114 114),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1510,(R Z5187 u120 120),Z1510,Z1510⟩,⟨Z2392,Z6572,Z2392,Z2392⟩,⟨Z3180,(R (R Z7276 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z896,(R Z4516 u36 36),Z896,Z896⟩,⟨(R u88 Z1641 88),Z5596,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2606,Z6693,Z2606,Z2606⟩,⟨Z3291,Z7531,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z191,Z3828,Z7768,Z191⟩,⟨(R u88 Z1181 88),Z4728,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z1997 101),Z6022,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2853 u120 120),Z6875,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4152 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1392 91),Z5097,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2281 37),Z6364,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z2998 u114 114),Z7162,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z724,Z4334,Z724,Z724⟩,⟨Z1529,(R Z5363 u36 36),Z1529,Z1529⟩,⟨Z2432,Z6600,Z2432,Z2432⟩,⟨Z3203,Z7347,Z3203,Z3203⟩⟩,⟨⟨(R u27 Z954 27),Z4552,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5704 u120 120),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2648,Z6756,Z2648,Z2648⟩,⟨Z3339,(R (R Z7551 u44 44) u108 108),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35749 ok35749)
