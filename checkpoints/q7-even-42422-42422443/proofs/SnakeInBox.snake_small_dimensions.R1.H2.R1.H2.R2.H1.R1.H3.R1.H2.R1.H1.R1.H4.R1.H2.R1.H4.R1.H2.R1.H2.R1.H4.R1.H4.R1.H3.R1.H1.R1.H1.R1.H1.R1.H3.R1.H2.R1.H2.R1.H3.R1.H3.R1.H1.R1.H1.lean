import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s29337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10470121500) (lf 57349) (lf 57349)) (node (lf 7315234829) (lf 1135039057962696732) (lf 7315234829) (lf 7315234829)) (node (lf 102157552558725185994768402) (lf 936823494652755976) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980582645)) (node (node (lf 85771370446980) (lf 131953878720570) (lf 85771370446980) (lf 85771370446980)) (node (lf 4094074917) (lf 9150449847353957941294) (lf 4094074917) (lf 4094074917)) (node (lf 12839492372788973043740) (lf 87971265249306) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872513900345131196)) (node (node (lf 1946378253) (lf 126455514972206) (lf 1946378253) (lf 1946378253)) (node (lf 139100906021021) (lf 806229004821676040) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025113761) (lf 140753327095916) (lf 123710025113761) (lf 123710025113761)) (lf 3326217)) (node (node (lf 88521357631641) (lf 7084324427007554584600) (lf 88521357631641) (lf 88521357631641)) (node (lf 15302557828) (lf 120958292295716) (lf 15302557828) (lf 15302557828)) (node (lf 1639378441399468076) (lf 7674737344151785357360) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3260743))) (node (node (node (lf 1335431) (lf 17046790270) (lf 1335431) (lf 1335431)) (node (lf 129754989985965) (lf 7084387486198430908456) (lf 129754989985965) (lf 129754989985965)) (node (lf 5839151175) (lf 9445732839631948070920) (lf 5839151175) (lf 5839151175)) (lf 2023655)) (node (node (lf 10182981046451145162756) (lf 1144037459983581280) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564823) (lf 1144046258828066868) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 120957017227296) (lf 1826911) (lf 1826911)) (lf 140203773386943)) (node (node (lf 88521223397517) (lf 123158187999296) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523358271) (lf 1153057303689166860) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 8117414153830718210074) (lf 15772475619) (lf 15772475619)) (lf 3277083)) (node (node (lf 55528894341157) (lf 1008916277895102488) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 1153030368271532102) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 8781587036667273412678) (lf 1957999) (lf 1957999)) (lf 3277139))) (node (node (node (lf 1543577607) (lf 131951865454620) (lf 1543577607) (lf 1543577607)) (node (lf 104465417232550) (lf 9150593959243499175976) (lf 104465417232550) (lf 104465417232550)) (node (lf 8120967253) (lf 6936669403027247153164) (lf 8120967253) (lf 8120967253)) (lf 16980599003)) (node (node (lf 204823) (lf 98966515908636) (lf 204823) (lf 204823)) (node (lf 12953526441) (lf 1135030264822464608) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 114361021104176) (lf 140202699579551) (lf 140202699579551)) (lf 70926620958785)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (node (lf 70922862567473) (lf 13289021510) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029808365607) (lf 936836688792289312) (lf 61029808365607) (lf 61029808365607)) (lf 3162407)) (node (node (lf 8486285992611741450374) (lf 1080990364607496216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794187) (lf 9445363544462503018504) (lf 1794187) (lf 1794187)) (lf 9372022478413690945710) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 963864887586111532) (lf 110511187370119) (lf 110511187370119)) (node (lf 132504104607917) (lf 1080966176693501996) (lf 132504104607917) (lf 132504104607917)) (node (lf 104576584825608357357961242) (lf 7305703363693911605260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68726792364093)) (node (node (lf 1269787) (lf 123156577386536) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1080987070233313366) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 129755660517446) (lf 53332689952801) (lf 53332689952801)) (lf 9482770506747171700928)) (node (node (lf 999903581552459926) (lf 139654889193596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7121298999747529801888) (lf 98416625745946) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 197920146882600) (lf 1071953475719790628) (lf 197920146882600) (lf 197920146882600)) (lf 3506487)) (node (node (lf 3959808035) (lf 9150395794262824747036) (lf 3959808035) (lf 3959808035)) (node (lf 16040845519) (lf 7674539163777948139528) (lf 16040845519) (lf 16040845519)) (lf 111830139851395718072385586) (lf 3424627)))) (node (node (node (node (lf 155655) (lf 11543863340) (lf 155655) (lf 155655)) (node (lf 33538393350157) (lf 9297915704756752678942) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 1071931485487136776) (lf 14698602707) (lf 14698602707)) (lf 16980549861)) (node (node (lf 1204243) (lf 1116998270033264704) (lf 1204243) (lf 1204243)) (node (lf 134152768102578) (lf 8486529190285791756334) (lf 134152768102578) (lf 134152768102578)) (node (lf 123709890977949) (lf 108861986488346) (lf 123709890977949) (lf 123709890977949)) (lf 9445872510601273245884)) (node (node (lf 51129237069837) (lf 123157382692916) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472877) (lf 990890333439754248) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345474209) (lf 8117288053041151606810) (lf 141302345474209) (lf 141302345474209)) (lf 3260685)) (node (node (lf 123705863938201) (lf 1080958478769815576) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736546106338197510) (lf 140749501890596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127639781) (lf 8781541988576371720240) (lf 139104127639781) (lf 139104127639781)) (lf 3195211))) (node (node (node (lf 729663413244969092) (lf 837753098071392280) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1062952877965025420) (lf 1008916278968844328) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122609976631447) (lf 9395535884) (lf 122609976631447) (lf 122609976631447)) (lf 140754200477940)) (node (node (lf 2080563219) (lf 85772107743256) (lf 2080563219) (lf 2080563219)) (node (lf 2023575) (lf 1144024269400817728) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 140748226822176) (lf 69825364418591) (lf 69825364418591)) (lf 9445881518900173848766)) (node (node (lf 121506572230797) (lf 138551351017536) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575611) (lf 16577200160) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 8707755000186771390490) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 88255274414894044026257412) (lf 7896161310237346398232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114362699792520) (lf 1062963873282097232) (lf 114362699792520) (lf 114362699792520)) (node (lf 13503516619794991923246) (lf 8781641079862801956934) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3490139))) (node (node (node (lf 11208302727) (lf 963857191004717086) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410598) (lf 1117024660258488360) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549304248956272724) (lf 6936696424625011425292) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 17114816699)) (node (node (lf 270361) (lf 16107405340) (lf 270361) (lf 270361)) (node (lf 16711622825) (lf 1117018065336205412) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161129118) (lf 130853695766576) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304359002353)) (node (node (lf 10551960982613844549654) (lf 138553498501216) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 96716463925156082222497824) (lf 13960110160) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1108016365720846534) (lf 7674737335355692335136) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3260715)) (node (node (lf 3288670245) (lf 1080950782456741916) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 96766150443016) (lf 5436465223) (lf 5436465223)) (lf 141303419363537) (lf 3195245))) (node (node (node (lf 900812293645844612) (lf 810743599766863918) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564880040) (lf 8265096202707324796972) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832853147) (lf 7305757406889440149516) (lf 14832853147) (lf 14832853147)) (lf 139105067180221)) (node (node (lf 10404369013426501156891) (lf 136350717116456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860077) (lf 1117024663345496150) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321697) (lf 122059750096976) (lf 6510321697) (lf 6510321697)) (lf 9482761497348356702400)) (node (node (lf 53328528793629) (lf 6641530511643681980440) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933327044768) (lf 1112511164086730778) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 909419) (lf 936857579513495588) (lf 909419) (lf 909419)) (lf 3178813)) (node (node (lf 1342130966965370924) (lf 9371783744745506291740) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 22549241934) (lf 9445426594857286320136) (lf 22549241934) (lf 22549241934)) (lf 2007219) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 1638539) (lf 548883) (lf 548883)) (node (lf 59927477723173) (lf 1080958479843557416) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 8191147077034557440008) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 14161207443) (lf 1008922874092453972) (lf 14161207443) (lf 14161207443)) (node (lf 1564857) (lf 1035937877538422836) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 129752707727386) (lf 123709890928797) (lf 123709890928797)) (lf 115457138711704186634616894)) (node (node (lf 6241394717) (lf 136351522422836) (lf 6241394717) (lf 6241394717)) (node (lf 9298023808194401697964) (lf 1112477078286237708) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1153045214564941984) (lf 990876586591158298) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195157)) (node (node (lf 8265006124671624773784) (lf 9371729699350954491928) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 118210990497927) (lf 1112503468981616688) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057823917) (lf 8191345257408394657840) (lf 132507057823917) (lf 132507057823917)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 131951597019160) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 1117002670025932840) (lf 7449485359) (lf 7449485359)) (node (lf 1108003719927611542) (lf 114358605185036) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140754200477880)) (node (node (lf 14429659287) (lf 13423018008) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 1135039060378615872) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 13959299108) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841377)) (node (node (lf 121508719763613) (lf 15436677222) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325103) (lf 2023460) (lf 12819325103) (lf 12819325103)) (node (lf 7315693605) (lf 8191291202118238208026) (lf 7315693605) (lf 7315693605)) (lf 3277089)) (node (node (lf 88859811084653856798556166) (lf 8265105198911463276568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 745539) (lf 1153042462899437660) (lf 745539) (lf 745539)) (node (lf 140203907735783) (lf 9445723872015111913552) (lf 140203907735783) (lf 140203907735783)) (lf 3277149))) (node (node (node (lf 891803995751907463) (lf 1144001176099864606) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 35737416622125) (lf 8264925065921484406828) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 8191075021639542636556) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 88520954929289) (lf 123155906297886) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550665754) (lf 136355549610104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338141) (lf 120958896275516) (lf 6510338141) (lf 6510338141)) (lf 141304224751841)) (node (node (lf 122606352326811) (lf 138553766936676) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115691323553) (lf 14899634270) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 8191345248612301635616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178801)) (node (node (lf 97318121824393) (lf 6862963500321660567580) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 120955406614536) (lf 7449731143) (lf 7449731143)) (lf 141303419347121) (lf 3342701))) (node (node (node (lf 1155211) (lf 1116988374428614702) (lf 1155211) (lf 1155211)) (node (lf 417811) (lf 1080981569856520236) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 8117459182130410602508) (lf 14698569883) (lf 14698569883)) (lf 141304224719037)) (node (node (lf 8043618172539944263818) (lf 98967589650476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311901) (lf 1080990369707769956) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838161) (lf 122060555403356) (lf 8657838161) (lf 8657838161)) (lf 3260675)) (node (node (lf 35736342732825) (lf 6641584554839210524696) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369674953) (lf 846764698862321696) (lf 15369674953) (lf 15369674953)) (node (lf 16040943843) (lf 1071965570347876388) (lf 16040943843) (lf 16040943843)) (lf 3350935)) (node (node (lf 4094042157) (lf 963880281889751068) (lf 4094042157) (lf 4094042157)) (node (lf 132505178595529) (lf 7674566185375712411656) (lf 132505178595529) (lf 132505178595529)) (lf 2056403) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 15301959780) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 8264925063722461151272) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832804051) (lf 8191345235418162102280) (lf 14832804051) (lf 14832804051)) (lf 974951)) (node (node (lf 5704491033) (lf 131956428857440) (lf 5704491033) (lf 5704491033)) (node (lf 1564851) (lf 9371954894725486215220) (lf 1564851) (lf 1564851)) (node (lf 1008927827197329564) (lf 96767761055776) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304358887615)) (node (node (lf 4093878285) (lf 16107651130) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808193998979228) (lf 1112497969007476748) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778806307) (lf 8117360110635189665818) (lf 6778806307) (lf 6778806307)) (lf 3326229)) (node (node (lf 303139) (lf 9297996766251510611992) (lf 303139) (lf 303139)) (node (lf 963883583378350214) (lf 936857586157355078) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1080994218402152620) (lf 8707755018878469062716) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 810733704162213916) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 8265105207707556298792) (lf 7449600047) (lf 7449600047)) (node (lf 5839167513) (lf 130851279847436) (lf 5839167513) (lf 5839167513)) (lf 8389615675)) (node (node (lf 14429708439) (lf 136349643374616) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1117010368754810966) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862863) (lf 15972810788) (lf 140202833862863) (lf 140202833862863)) (lf 70927023611969)) (node (node (lf 990895282853224602) (lf 17047289982) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325167) (lf 16577331248) (lf 17114325167) (lf 17114325167)) (node (lf 134156258156770) (lf 8781650062872800903194) (lf 134156258156770) (lf 134156258156770)) (lf 3227941)) (node (node (lf 11745419427) (lf 8412724187497681911832) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 630578717038575624) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017710) (lf 9445804936808404729936) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3211615))) (node (node (node (lf 1188963496369373188) (lf 783720902490964012) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369129474381414440) (lf 8486313016404165951532) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6241869851) (lf 936825693676011532) (lf 6241869851) (lf 6241869851)) (lf 70926889492541)) (node (node (lf 101165808427158) (lf 98967321215016) (lf 101165808427158) (lf 101165808427158)) (node (lf 1126004373065261234) (lf 9150548947436481200212) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338129) (lf 140750105870396) (lf 6510338129) (lf 6510338129)) (lf 141303956250849)) (node (node (lf 999887088878043286) (lf 16913399932) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 141300197728417) (lf 15973376110) (lf 141300197728417) (lf 141300197728417)) (node (lf 8120999977) (lf 936845484885409828) (lf 8120999977) (lf 8120999977)) (lf 3424565)) (node (node (lf 96768366002312) (lf 7084360458003596869660) (lf 96768366002312) (lf 96768366002312)) (node (lf 14966989007) (lf 140746616209416) (lf 14966989007) (lf 14966989007)) (lf 1153054011731837104) (lf 3309935))) (node (node (node (lf 147337511018500) (lf 131953475477556) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466515) (lf 9150620983040286703660) (lf 1466515) (lf 1466515)) (node (lf 68725987057749) (lf 8117504218126684389388) (lf 68725987057749) (lf 68725987057749)) (lf 139104664527069)) (node (node (lf 2214830107) (lf 136350985551916) (lf 2214830107) (lf 2214830107)) (node (lf 95509714816837451367415836) (lf 1144050660901109880) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123710025212113) (lf 129757271130206) (lf 123710025212113) (lf 123710025212113)) (lf 3211529)) (node (node (lf 87046201075363972919820312) (lf 1080956279746527256) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 15302557896) (lf 103366105989156) (lf 15302557896) (lf 15302557896)) (node (lf 1639378441399517284) (lf 1071971067906097188) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3547567)) (node (node (lf 3020201997) (lf 9150548916650155622428) (lf 3020201997) (lf 3020201997)) (node (lf 123159329751240) (lf 9445453616455050592264) (lf 123159329751240) (lf 123159329751240)) (lf 1728691) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 10604339230) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 9372062967922403770396) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430150867) (lf 990866690986508296) (lf 14430150867) (lf 14430150867)) (lf 16712114405)) (node (node (lf 94567463469188) (lf 1135009370007896122) (lf 94567463469188) (lf 94567463469188)) (node (lf 93091568025198314593337380) (lf 1026930677881012270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441811996) (lf 10335059994) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513900345000124)) (node (node (lf 4093878299) (lf 16107552814) (lf 4093878299) (lf 4093878299)) (node (lf 106115557138605) (lf 98415417786376) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490593) (lf 140753461313646) (lf 141302345490593) (lf 141302345490593)) (lf 3178765)) (node (node (lf 106113677910173) (lf 7822194189957278826520) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 122057803939876) (lf 1630279) (lf 1630279)) (node (lf 132507057873125) (lf 8117459201921619902512) (lf 132507057873125) (lf 132507057873125)) (lf 3293511))) (node (node (node (lf 1204363) (lf 711652313336627224) (lf 1204363) (lf 1204363)) (node (lf 129754184654988) (lf 8412580081105698816040) (lf 129754184654988) (lf 129754184654988)) (node (lf 6376054855) (lf 9445804897225986129928) (lf 6376054855) (lf 6376054855)) (lf 2023639)) (node (node (lf 10182981059645553180690) (lf 136355549110392) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 2023615) (lf 1080987068354265146) (lf 2023615) (lf 2023615)) (node (lf 69825498701911) (lf 122056528871456) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106334)) (node (node (lf 103914654638235) (lf 125357211287616) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228341807) (lf 12013748250) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 8781496940485470027802) (lf 15504007331) (lf 15504007331)) (lf 3293467)) (node (node (lf 88253503491431971867082756) (lf 1035937875659374616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512009) (lf 990906279244038224) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324327) (lf 9445669823322025230406) (lf 69826438324327) (lf 69826438324327)) (lf 3211609))) (node (node (node (lf 2617319431) (lf 1116978478823964700) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176731410598) (lf 9371954888128416448552) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510256153) (lf 7674539165976971395084) (lf 6510256153) (lf 6510256153)) (lf 16980598971)) (node (node (lf 18143619768329) (lf 105563585773596) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526425) (lf 1144037464077221984) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194702) (lf 120958090969136) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14167680482238421467232)) (node (node (lf 18144022454295) (lf 125359358771296) (lf 18144022454295) (lf 18144022454295)) (node (lf 70922862567457) (lf 13288529990) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143526599) (lf 999887084515000352) (lf 131407143526599) (lf 131407143526599)) (lf 3162411)) (node (node (lf 1384489) (lf 1117024659184746520) (lf 1384489) (lf 1384489)) (node (lf 1925259) (lf 84671522357256) (lf 1925259) (lf 1925259)) (lf 141303419363565) (lf 3228009))) (node (node (node (lf 110512261243017) (lf 1008900883859898412) (lf 110512261243017) (lf 110512261243017)) (node (lf 132504104607913) (lf 9297996777246626889772) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967087323) (lf 7674638245168773726220) (lf 14967087323) (lf 14967087323)) (lf 114852675792889672658419772)) (node (node (lf 50031738724379) (lf 125355600674856) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738222026805) (lf 9150593984532266614870) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329633) (lf 130855172161606) (lf 70925010329633) (lf 70925010329633)) (lf 9482770506747171569856)) (node (node (lf 1318945) (lf 5829873772398985314328) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 806241100657721370) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925227) (lf 891816085010481188) (lf 1925227) (lf 1925227)) (lf 3522871)) (node (node (lf 7181131823) (lf 9371756723147742019612) (lf 7181131823) (lf 7181131823)) (node (lf 1712209) (lf 8191047997842755108872) (lf 1712209) (lf 1712209)) (lf 2056437) (lf 3506547)))) (node (node (node (node (lf 286727) (lf 12080734260) (lf 286727) (lf 286727)) (node (lf 59927477755949) (lf 7084324435803647606824) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134419) (lf 1152996279987765256) (lf 14430134419) (lf 14430134419)) (lf 16980549845)) (node (node (lf 188435) (lf 1135012668542779456) (lf 188435) (lf 188435)) (node (lf 134153036538034) (lf 9150611976940543574062) (lf 134153036538034) (lf 134153036538034)) (node (lf 139103053766869) (lf 114359544709146) (lf 139103053766869) (lf 139103053766869)) (lf 2089087)) (node (node (lf 51131384569883) (lf 125356405981236) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 1062947927477813256) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345375905) (lf 792718200034066458) (lf 141302345375905) (lf 141302345375905)) (lf 3293453)) (node (node (lf 123708011454621) (lf 9150359763266782461976) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504384708614) (lf 846775148047990832) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307900350637) (lf 8117504237917893689392) (lf 130307900350637) (lf 130307900350637)) (lf 3244363))) (node (node (node (lf 1089541) (lf 864774700667502616) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1026930677478359080) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 96766418878476) (lf 122609976533143) (lf 122609976533143)) (lf 1153058410315284664)) (node (node (lf 10268893331) (lf 92369177608216) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361316282518) (lf 8265105220901695832128) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664186958) (lf 11811553316) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9408965512754617893054)) (node (node (lf 121508719730843) (lf 139650862661696) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575599) (lf 417828) (lf 12953575599) (lf 12953575599)) (node (lf 7315693667) (lf 8781541976481743814682) (lf 7315693667) (lf 7315693667)) (lf 3178785)) (node (node (lf 88255274414894044227608580) (lf 8265096191712208519192) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 647235) (lf 1071971072536854608) (lf 647235) (lf 647235)) (node (lf 13503584176538449985582) (lf 8781650087062056714310) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3178845))) (node (node (node (lf 13355786375) (lf 1008893187278503966) (lf 13355786375) (lf 13355786375)) (node (lf 130854635823270) (lf 9372062974519473537064) (lf 130854635823270) (lf 130854635823270)) (node (lf 1549291054145634328) (lf 7305631306099873546252) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16846250171)) (node (node (lf 204809) (lf 136349911810076) (lf 204809) (lf 204809)) (node (lf 16711622809) (lf 131956832010342) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918370892693662) (lf 140749300564016) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304359002305)) (node (node (lf 10551960982613777399830) (lf 139653010145376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 96718788228421268288241712) (lf 13959618640) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108016365720846502) (lf 8781541979780278698016) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309867)) (node (node (lf 2751766537) (lf 6346436651858344083484) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 103363220307976) (lf 6376005711) (lf 6376005711)) (lf 141303419363505) (lf 3244397))) (node (node (node (lf 7379454317793297612932) (lf 837765197531136046) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080969475564863656) (lf 8486457131592242069548) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967070931) (lf 8117414146134136815628) (lf 14967070931) (lf 14967070931)) (lf 139105067049149)) (node (node (lf 10404369013426366930962) (lf 138549740404776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977645) (lf 1135039061855010902) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313297) (lf 129756331606096) (lf 70925010313297) (lf 70925010313297)) (lf 3162371)) (node (node (lf 35736342749209) (lf 7084252369413516525592) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602263833815416992) (lf 1153057304628690970) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040960235) (lf 990900775847247908) (lf 16040960235) (lf 16040960235)) (lf 3195197)) (node (node (lf 1342130966965354530) (lf 7896071240443822080028) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 184724396580942) (lf 720650709586149384) (lf 184724396580942) (lf 184724396580942)) (lf 2023651) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 14228217940) (lf 548899) (lf 548899)) (node (lf 59926403915789) (lf 6641611585233067819048) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820755) (lf 8781496930589865377800) (lf 6241820755) (lf 6241820755)) (lf 16443416757)) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 1515687) (lf 8265105214304626065460) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 130852219371546) (lf 139103322218653) (lf 139103322218653)) (lf 141304358985967)) (node (node (lf 33537319477261) (lf 138550545711156) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808194401697948) (lf 98415686221836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9445746397716005126304) (lf 999883785980117018) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227925)) (node (node (lf 1008911880453079196) (lf 6862999526919656341528) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007083520135) (lf 990890336124108848) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091565) (lf 8707854091473201627184) (lf 139104396091565) (lf 139104396091565)) (lf 3440975))) (node (node (node (lf 106501) (lf 1116976279800709144) (lf 106501) (lf 106501)) (node (lf 61026184060967) (lf 7896161319033439420456) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108007568553853078) (lf 120955675049996) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8523849851)) (node (node (lf 10671546515) (lf 116558433779736) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 1008923977697722454) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195679) (lf 14764703780) (lf 123710025195679) (lf 123710025195679)) (lf 70927023841345)) (node (node (lf 121508719730829) (lf 1966280) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325087) (lf 11811577904) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918501) (lf 8781587012478017601562) (lf 64328745918501) (lf 64328745918501)) (lf 3326241)) (node (node (lf 11342766243) (lf 1080981568514342936) (lf 11342766243) (lf 11342766243)) (node (lf 876611) (lf 1062971569863491678) (lf 876611) (lf 876611)) (node (lf 132507192058031) (lf 8707863116264642429008) (lf 132507192058031) (lf 132507192058031)) (lf 3293533))) (node (node (node (lf 1122313) (lf 774711504212951080) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 1080959579623637036) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376104027) (lf 9445453618654073847820) (lf 6376104027) (lf 6376104027)) (lf 68727732019293)) (node (node (lf 101715631349897) (lf 16107421726) (lf 101715631349897) (lf 101715631349897)) (node (lf 105016045559963) (lf 1135043458961997944) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051153) (lf 122058407919676) (lf 53332690051153) (lf 53332690051153)) (lf 141304224751809)) (node (node (lf 122606352326807) (lf 16108011622) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744801) (lf 16577708126) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121016421) (lf 8781641058972081029152) (lf 8121016421) (lf 8121016421)) (lf 3211569)) (node (node (lf 101716705222793) (lf 8486276978811053899804) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449862223) (lf 122054918258696) (lf 7449862223) (lf 7449862223)) (lf 132507057660081) (lf 3211631))) (node (node (node (lf 1269899) (lf 1135002772938129454) (lf 1269899) (lf 1269899)) (node (lf 1482931) (lf 8486511174787770613804) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 8191246158425383026700) (lf 16846119067) (lf 16846119067)) (lf 141304224653533)) (node (node (lf 8043618171440365453450) (lf 116559775957036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810925) (lf 1117024664285020260) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 129757136912476) (lf 6510223393) (lf 6510223393)) (lf 3318163)) (node (node (lf 53330676293657) (lf 7084306412609045069848) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295834757) (lf 936847139521822752) (lf 14295834757) (lf 14295834757)) (node (lf 16846282987) (lf 1153030364848504868) (lf 16846282987) (lf 16846282987)) (lf 3375425)) (node (node (lf 3288702989) (lf 1008916278163537948) (lf 3288702989) (lf 3288702989)) (node (lf 132506252353743) (lf 8191075019440519381000) (lf 132506252353743) (lf 132506252353743)) (lf 2056371) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 1966219) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 8412499016312405999656) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443482325) (lf 8707854069482969071624) (lf 16443482325) (lf 16443482325)) (lf 974935)) (node (node (lf 5704687641) (lf 131956428505155) (lf 5704687641) (lf 5704687641)) (node (lf 1466535) (lf 1080990366486544436) (lf 1466535) (lf 1466535)) (node (lf 1135030266232520860) (lf 103364830920736) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304358756543)) (node (node (lf 6241361933) (lf 136351925076026) (lf 6241361933) (lf 6241361933)) (node (lf 4362592315) (lf 936847138179645452) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 8191147086930162090010) (lf 15504023779) (lf 15504023779)) (lf 3162395)) (node (node (lf 124256760676515) (lf 8265006119719660945432) (lf 124256760676515) (lf 124256760676515)) (node (lf 1035941177416278150) (lf 1112503470458011718) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1135039063399415980) (lf 8781541995173441486908) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260753))) (node (node (node (lf 1122437) (lf 837755301926486044) (lf 1122437) (lf 1122437)) (node (lf 11142328850567662002214) (lf 1080981569588084776) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120967255) (lf 140746884644876) (lf 8120967255) (lf 8120967255)) (lf 8523833435)) (node (node (lf 14429642887) (lf 139648178307096) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 1035951073020133472) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 17180917796) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590881)) (node (node (lf 8117414157133615939724) (lf 16107864148) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 12616958003) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 9445732849527552720922) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 15503515811) (lf 1080987066072563736) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 6493884492663606050824) (lf 1925327) (lf 1925327)) (node (lf 8855513644349823500462) (lf 9445732885811436437596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277151))) (node (node (node (lf 1188972292462395396) (lf 810742500255236140) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132504104607919) (lf 1080962878158569516) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 990868890009763852) (lf 6376087579) (lf 6376087579)) (lf 70926889361469)) (node (node (lf 101165338640520) (lf 102265856147496) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227824150620029082) (lf 1080987070099095636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838175) (lf 114362497499206) (lf 8657838175) (lf 8657838175)) (lf 141303956119745)) (node (node (lf 8191210140627843104918) (lf 17047617662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 15972884590) (lf 141300197695665) (lf 141300197695665)) (node (lf 197920146899044) (lf 990888681219162148) (lf 197920146899044) (lf 197920146899044)) (lf 3359031)) (node (node (lf 101166412513416) (lf 7896017197248293535772) (lf 101166412513416) (lf 101166412513416)) (node (lf 16040730831) (lf 693629111821877256) (lf 16040730831) (lf 16040730831)) (lf 1085498367919390896) (lf 3342703))) (node (node (node (lf 147337511141389) (lf 1116991672963498036) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482805) (lf 1117024660526923820) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861204) (lf 8191291194421656813580) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664395965)) (node (node (lf 18143888236557) (lf 105564793733166) (lf 18143888236557) (lf 18143888236557)) (node (lf 95509714830349899516968988) (lf 1144052859924365436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490653) (lf 130856782774366) (lf 141302345490653) (lf 141302345490653)) (lf 3227913)) (node (node (lf 10625756967207516225564) (lf 9150341748868272947224) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14228717700) (lf 108863664209956) (lf 14228717700) (lf 14228717700)) (node (lf 1639370194860933164) (lf 1062970465587003428) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3162439)) (node (node (lf 7315234853) (lf 1080987066340999196) (lf 7315234853) (lf 7315234853)) (node (lf 131955422773448) (lf 792708304429416456) (lf 131955422773448) (lf 131955422773448)) (lf 9224480056518695862450) (lf 3211649))))) (node (node (node (node (node (lf 286725) (lf 11275427880) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 6862945487022662680606) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 999873890375467016) (lf 14698586323) (lf 14698586323)) (lf 16712114389)) (node (node (lf 94568470126730) (lf 1008911878976176192) (lf 94568470126730) (lf 94568470126730)) (node (lf 103366442524850) (lf 1035937877135769646) (lf 103366442524850) (lf 103366442524850)) (node (lf 123709890978005) (lf 96767358402586) (lf 123709890978005) (lf 123709890978005)) (lf 9445872513899808129212)) (node (node (lf 6241361947) (lf 102266661453876) (lf 6241361947) (lf 6241361947)) (node (lf 106115557138589) (lf 806241099449761800) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345474257) (lf 6936696432321592819738) (lf 141302345474257) (lf 141302345474257)) (lf 3195149)) (node (node (lf 123705863954585) (lf 8264916047727113371672) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736550504854511682) (lf 129754385448996) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091627) (lf 8191246178216592326704) (lf 139104396091627) (lf 139104396091627)) (lf 3342663))) (node (node (node (lf 1335435) (lf 774702708119928856) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025420) (lf 1080969474959999016) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376054807) (lf 84671790792716) (lf 6376054807) (lf 6376054807)) (lf 991349)) (node (node (lf 10182981059645553131524) (lf 138554572365948) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1368215) (lf 9298276008120105762874) (lf 1368215) (lf 1368215)) (node (lf 53332690001951) (lf 129753110380576) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099734106302)) (node (node (lf 121506840682651) (lf 16107700288) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228341791) (lf 16577151002) (lf 4228341791) (lf 4228341791)) (node (lf 15772442787) (lf 7674737332057157451802) (lf 15772442787) (lf 15772442787)) (lf 3326235)) (node (node (lf 88255274414894044227608610) (lf 131954818351128) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 114912455614601) (lf 999913478498795600) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438291503) (lf 8191345269503022563398) (lf 69826438291503) (lf 69826438291503)) (lf 3227993))) (node (node (node (lf 4764803079) (lf 1134992877333479452) (lf 4764803079) (lf 4764803079)) (node (lf 130853696299174) (lf 1080989266169593896) (lf 130853696299174) (lf 130853696299174)) (node (lf 8120868889) (lf 8117261023746805940236) (lf 8120868889) (lf 8120868889)) (lf 17114816747)) (node (node (lf 1677910025) (lf 117658213859356) (lf 1677910025) (lf 1677910025)) (node (lf 16711688377) (lf 1035953272043389028) (lf 16711688377) (lf 16711688377)) (node (lf 8265145767599913156766) (lf 122057602613296) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14167680482238152835136)) (node (node (lf 34636831121435) (lf 16107962464) (lf 34636831121435) (lf 34636831121435)) (node (lf 35737953509409) (lf 16577511494) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143526567) (lf 7674638256163890004000) (lf 131407143526567) (lf 131407143526567)) (lf 3195179)) (node (node (lf 26940786663461) (lf 1144046256949018648) (lf 26940786663461) (lf 26940786663461)) (node (lf 128657491869834) (lf 87970057289736) (lf 128657491869834) (lf 128657491869834)) (lf 132507192107217) (lf 3309929))) (node (node (node (lf 756688309476966532) (lf 131952939196460) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 864788446912544936) (lf 963880282963492908) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853203) (lf 8117360102938608271372) (lf 14832853203) (lf 14832853203)) (lf 141304224768221)) (node (node (lf 10404224882845128286226) (lf 126455112319016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311931) (lf 9371954913417183887446) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 140750776959046) (lf 6510321745) (lf 6510321745)) (lf 9482770506746634698944)) (node (node (lf 18144022470681) (lf 6198808653873847435288) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933595545760) (lf 936847139119169562) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449976939) (lf 1062952873400696868) (lf 7449976939) (lf 7449976939)) (lf 3391803)) (node (node (lf 1342104577880981538) (lf 8264979100320919928860) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 184724396580942) (lf 8707556831907562078216) (lf 184724396580942) (lf 184724396580942)) (lf 2007267) (lf 3539315)))) (node (node (node (node (lf 548871) (lf 12483387450) (lf 548871) (lf 548871)) (node (lf 59926672416781) (lf 7822194198753371848744) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 7674638242969750470664) (lf 14698569875) (lf 14698569875)) (lf 16980549813)) (node (node (lf 221203) (lf 123158725222496) (lf 221203) (lf 221203)) (node (lf 93696104730989123072213014) (lf 1080990366083891246) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510733455517) (lf 120956614574106) (lf 121510733455517) (lf 121510733455517)) (lf 70927023726687)) (node (node (lf 2214830093) (lf 126455917625396) (lf 2214830093) (lf 2214830093)) (node (lf 139100905906333) (lf 12013633548) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564942032) (lf 846761396367818778) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326221)) (node (node (lf 123708011454617) (lf 9297933715856727310360) (lf 123708011454617) (lf 123708011454617)) (node (lf 127007486189767) (lf 891811144321777712) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104127639725) (lf 8191291214212866113584) (lf 139104127639725) (lf 139104127639725)) (lf 3260747))) (node (node (node (lf 872488965) (lf 954846693215076376) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 1035937876733116456) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568553951430) (lf 103363488743436) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315284664)) (node (node (lf 10671562903) (lf 98966247473176) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 9298167925027583557696) (lf 1515577) (lf 1515577)) (node (lf 105784551419033653416149022) (lf 12616957988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2105473)) (node (node (lf 103914654638221) (lf 14362935382) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 1466404) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520101) (lf 9445624763136495632410) (lf 59930162520101) (lf 59930162520101)) (lf 3211553)) (node (node (lf 3154452519) (lf 1080980469002698776) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 1112519963803762768) (lf 745551) (lf 745551)) (node (lf 132507192090855) (lf 9445804931310846591046) (lf 132507192090855) (lf 132507192090855)) (lf 3195229))) (node (node (node (lf 13355901063) (lf 1116979578335592478) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 7084333445201925619756) (lf 1450033) (lf 1450033)) (node (lf 1549304248956272664) (lf 7674566187574735667212) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16846119099)) (node (node (lf 2214797321) (lf 138548935098396) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 1117019164847833190) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 108864268189756) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358904033)) (node (node (lf 88521357615255) (lf 126459138850916) (lf 88521357615255) (lf 88521357615255)) (node (lf 96718788228421268288241696) (lf 16577593424) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108012517094375590) (lf 8117504229121800667168) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326251)) (node (node (lf 3288670217) (lf 6862945485923151052828) (lf 3288670217) (lf 3288670217)) (node (lf 7449747535) (lf 108860778528776) (lf 7449747535) (lf 7449747535)) (lf 132507191877809) (lf 3260781))) (node (node (node (lf 900812294652502150) (lf 864786795295408174) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 434227) (lf 1080980470344876076) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 8781496932788888633356) (lf 16846151899) (lf 16846151899)) (lf 141304224719085)) (node (node (lf 6862900449933387776138) (lf 139649252048936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738221977629) (lf 1117024664016584800) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555735073) (lf 130855843250256) (lf 53332555735073) (lf 53332555735073)) (lf 3195139)) (node (node (lf 53328528793625) (lf 8264843990133075312664) (lf 53328528793625) (lf 53328528793625)) (node (lf 581699) (lf 98417028399136) (lf 581699) (lf 581699)) (node (lf 15906726115) (lf 999907975236206628) (lf 15906726115) (lf 15906726115)) (lf 3244349)) (node (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 184724396580942) (lf 6493974564656153624584) (lf 184724396580942) (lf 184724396580942)) (lf 2023603) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362435670) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59927477723149) (lf 6862972514117985091624) (lf 59927477723149) (lf 59927477723149)) (node (lf 761941) (lf 8707754990291166740488) (lf 761941) (lf 761941)) (lf 991351)) (node (node (lf 945853788618670227) (lf 1008923973604081750) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515671) (lf 1080981570393391156) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 140747824168986) (lf 139103053717661) (lf 139103053717661)) (lf 141304358985951)) (node (node (lf 51129505521677) (lf 105565599039546) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808194401632412) (lf 806241099718197260) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564843680) (lf 1062934181702828058) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277077)) (node (node (lf 1008911880453079192) (lf 8264979098121896673304) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127008023044231) (lf 1062947930162167856) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 8781641067768174051376) (lf 139104127590573) (lf 139104127590573)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 1134990678310223896) (lf 2483134469) (lf 2483134469)) (node (lf 61027123601455) (lf 8265096200508301541416) (lf 61027123601455) (lf 61027123601455)) (node (lf 6510272597) (lf 122055186694156) (lf 6510272597) (lf 6510272597)) (lf 8389615723)) (node (node (lf 14429642899) (lf 123155503644696) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 1035945575461994582) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 14898937892) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808609)) (node (node (lf 846764701413228684) (lf 16644636792) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325179) (lf 12013928496) (lf 17114325179) (lf 17114325179)) (node (lf 15906676963) (lf 9445669799132769419290) (lf 15906676963) (lf 15906676963)) (lf 3178789)) (node (node (lf 11745435815) (lf 9150548914451132366872) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 1153051258992459884) (lf 876635) (lf 876635)) (node (lf 140203907735759) (lf 8781650092559614853200) (lf 140203907735759) (lf 140203907735759)) (lf 3342685))) (node (node (node (lf 22541666164743) (lf 109962438205480) (lf 22541666164743) (lf 22541666164743)) (node (lf 1369121227842879528) (lf 9297942734051098345516) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6241869907) (lf 792710503452672012) (lf 6241869907) (lf 6241869907)) (lf 68727732019261)) (node (node (lf 828750302635278472) (lf 94569274638376) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001394393243) (lf 8265105231896812109908) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329693) (lf 129754989428796) (lf 70925010329693) (lf 70925010329693)) (lf 141304224686305)) (node (node (lf 122608365609119) (lf 136354877866086) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557105825) (lf 15839158380) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040425) (lf 846773490995822628) (lf 6913040425) (lf 6913040425)) (lf 3244337)) (node (node (lf 828759099802173576) (lf 9371720694350722990108) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12322920488879407095878) (lf 129751499767816) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 141303419117745) (lf 3244399))) (node (node (node (lf 1155085) (lf 837768491234181172) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 1080987067414741036) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 8707754992490189996044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224653501)) (node (node (lf 8043618172539877081226) (lf 125355869110316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95507501207548606221221916) (lf 1117024664419237990) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657838113) (lf 130856648556636) (lf 8657838113) (lf 8657838113)) (lf 3383707)) (node (node (lf 10625612834976808796184) (lf 900812294651707416) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 15369576581) (lf 990890335050367008) (lf 15369576581) (lf 15369576581)) (node (lf 1126030764565946594) (lf 990906273405468708) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3506497)) (node (node (lf 7315267629) (lf 1035937875927810076) (lf 7315267629) (lf 7315267629)) (node (lf 132506252353737) (lf 8707583853505326350344) (lf 132506252353737) (lf 132506252353737)) (lf 1859795) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 16644137080) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 9150368779262130241576) (lf 130304812884109) (lf 130304812884109)) (node (lf 134155184283858) (lf 8781641045777941495816) (lf 134155184283858) (lf 134155184283858)) (lf 2040055)) (node (node (lf 5704687645) (lf 1117015862219309152) (lf 5704687645) (lf 5704687645)) (node (lf 1466519) (lf 9150620987438333214772) (lf 1466519) (lf 1466519)) (node (lf 1135028616763703452) (lf 108862389141536) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 140204578824415)) (node (node (lf 6241624093) (lf 138550948364346) (lf 6241624093) (lf 6241624093)) (node (lf 4362592303) (lf 1112511163147206668) (lf 4362592303) (lf 4362592303)) (node (lf 15772459235) (lf 8781442897289941483546) (lf 15772459235) (lf 15772459235)) (lf 3195163)) (node (node (lf 55528357437477) (lf 9371810764144247308312) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575462789254) (lf 990900781685899334) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1135037413930598572) (lf 8117504250012521594950) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293521))) (node (node (node (lf 1155205) (lf 864776899690758172) (lf 1155205) (lf 1155205)) (node (lf 131403519221927) (lf 9150548923247225389096) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272537) (lf 5903651734897633214476) (lf 6510272537) (lf 6510272537)) (lf 17114833147)) (node (node (lf 7895918115861830975622) (lf 92369446043676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 131956429357152) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 103365904662576) (lf 140202699612375) (lf 140202699612375)) (lf 70926889590849)) (node (node (lf 990895282651873420) (lf 136353669906516) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 12617932860) (lf 1581121) (lf 1581121)) (node (lf 6913024071) (lf 9445795899922336022554) (lf 6913024071) (lf 6913024071)) (lf 3309861)) (node (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 1695883) (lf 7305541231908302716936) (lf 1695883) (lf 1695883)) (lf 9372026984762365821102) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 837764098019508268) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751766697) (lf 7084387488397454164012) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107586587) (lf 1062926485121433612) (lf 6107586587) (lf 6107586587)) (lf 68727329366109)) (node (node (lf 828750302635278472) (lf 105564391079976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126003273486450842) (lf 9150593983432754987092) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338081) (lf 120959567364166) (lf 6510338081) (lf 6510338081)) (lf 141303419248833)) (node (node (lf 999903581619609754) (lf 138555109113976) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 141300197695649) (lf 16577839214) (lf 141300197695649) (lf 141300197695649)) (node (lf 197918938923048) (lf 999895880608120868) (lf 197918938923048) (lf 197918938923048)) (lf 3408183)) (node (node (lf 828759099802173576) (lf 8264952078723155656732) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14966972615) (lf 6493947543058389352456) (lf 14966972615) (lf 14966972615)) (lf 1153054011731607728) (lf 3359091))) (node (node (node (lf 1206988891270258692) (lf 864793392365174842) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4094107701) (lf 1144046258291195948) (lf 4094107701) (lf 4094107701)) (node (lf 12839366271999406669852) (lf 8781587004781436207116) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104127525053)) (node (node (lf 33537319477275) (lf 13423198254) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472891) (lf 12013600776) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212065) (lf 140752387571806) (lf 123710025212065) (lf 123710025212065)) (lf 3260681)) (node (node (lf 10625756967207516225560) (lf 9371702677753190219800) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 15302459524) (lf 135802974158884) (lf 15302459524) (lf 15302459524)) (node (lf 1639378441399517228) (lf 1071978764487606308) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3211591)) (node (node (lf 4094009357) (lf 9150620974244193681436) (lf 4094009357) (lf 4094009357)) (node (lf 131956429430990) (lf 846751500763168776) (lf 131956429430990) (lf 131956429430990)) (lf 8389599349) (lf 3309953))))) (node (node (node (node (node (lf 548869) (lf 11274838056) (lf 548869) (lf 548869)) (node (lf 59926672416805) (lf 9150341752166807830558) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 1062924286098178056) (lf 14295916691) (lf 14295916691)) (lf 16712114357)) (node (node (lf 774704907278172292) (lf 131954281373760) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098981675520925874) (lf 1117002670428586030) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103322218715) (lf 103364428267546) (lf 139103322218715) (lf 139103322218715)) (lf 9335178535360133824700)) (node (node (lf 33537051025421) (lf 105565196386356) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557073053) (lf 936847137911209992) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890896033) (lf 7674566195271317061658) (lf 123709890896033) (lf 123709890896033)) (lf 3244301)) (node (node (lf 106113677893785) (lf 8486276976612030644248) (lf 106113677893785) (lf 106113677893785)) (node (lf 12027664488512300269574) (lf 130853897093156) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057873069) (lf 8707755012281399296048) (lf 132507057873069) (lf 132507057873069)) (lf 3162443))) (node (node (node (lf 1335443) (lf 837753102903230488) (lf 1335443) (lf 1335443)) (node (lf 129754989961356) (lf 963880282695057448) (lf 129754989961356) (lf 129754989961356)) (node (lf 122609976631495) (lf 87970325725196) (lf 122609976631495) (lf 122609976631495)) (lf 1056889)) (node (node (lf 10182981059645553180676) (lf 1135043454868357240) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 2023591) (lf 1117002671636545600) (lf 2023591) (lf 2023591)) (node (lf 69825498701855) (lf 130852622024736) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099733975230)) (node (node (lf 103914386186381) (lf 136352327729216) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341871) (lf 12013797408) (lf 8523341871) (lf 8523341871)) (node (lf 1053968771944571042) (lf 8191246166121964421146) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3440927)) (node (node (lf 88255274378863047984037892) (lf 1117002668952191000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399305) (lf 1112511167710609488) (lf 14027399305) (lf 14027399305)) (node (lf 13503584176538450182222) (lf 8707854103567829532742) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3277145))) (node (node (node (lf 10134560903) (lf 864777999202385950) (lf 10134560903) (lf 10134560903)) (node (lf 130854635831471) (lf 1080990365681238056) (lf 130854635831471) (lf 130854635831471)) (node (lf 8120967193) (lf 6493974566855176880140) (lf 8120967193) (lf 8120967193)) (lf 17114816731)) (node (node (lf 2214797321) (lf 123155772080156) (lf 2214797321) (lf 2214797321)) (node (lf 12416524441) (lf 131956697792612) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194654) (lf 129754184122416) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 14167680481138641207360)) (node (node (lf 52229017165851) (lf 136354475212896) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862469153) (lf 13959299123) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143297191) (lf 8117414157129253093408) (lf 131407143297191) (lf 131407143297191)) (lf 3244331)) (node (node (lf 26940786647049) (lf 6641539521041959993372) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9127100424) (lf 1695823) (lf 1695823)) (lf 132507192107185) (lf 3178861))) (node (node (node (lf 900803497552822404) (lf 1116987274916986924) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1080969475564880044) (lf 1035937877001551916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16846135515) (lf 8707655913298387664908) (lf 16846135515) (lf 16846135515)) (lf 139105067180253)) (node (node (lf 10404368998033204142098) (lf 16107503656) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860085) (lf 1080989269256601686) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838173) (lf 120960238452816) (lf 8657838173) (lf 8657838173)) (lf 9482770504547611443392)) (node (node (lf 35736342749213) (lf 6346382606463792283672) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595480224) (lf 1112503467505221658) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 893035) (lf 1071960072789655588) (lf 893035) (lf 893035)) (lf 3522875)) (node (node (lf 1342130966160048162) (lf 9150422815860589019164) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 184724396580942) (lf 8781343808202534502408) (lf 184724396580942) (lf 184724396580942)) (lf 2007251) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 12886040640) (lf 286739) (lf 286739)) (node (lf 33538124849165) (lf 8412490009113151242280) (lf 33538124849165) (lf 33538124849165)) (node (lf 981902380739747986) (lf 8117360100739585015816) (lf 981902380739747986) (lf 981902380739747986)) (lf 16443547861)) (node (node (lf 10403111059) (lf 16107765899) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 8486367063997741006900) (lf 1515699) (lf 1515699)) (node (lf 139103322218709) (lf 122056126218266) (lf 139103322218709) (lf 139103322218709)) (lf 115457138711704186634747966)) (node (node (lf 4093911069) (lf 16107601972) (lf 4093911069) (lf 4093911069)) (node (lf 7084401006900703232156) (lf 16577036300) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1013431976714698912) (lf 891797393312612378) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178773)) (node (node (lf 864779649745649816) (lf 9371720692151699734552) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 127008023060679) (lf 936847140595564592) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 8781587024572645507120) (lf 139104396091621) (lf 139104396091621)) (lf 3293515))) (node (node (node (lf 73733) (lf 1008889888743620632) (lf 73733) (lf 73733)) (node (lf 4228259887) (lf 131954818482216) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951382) (lf 108861046964236) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905708437688)) (node (node (lf 10268893319) (lf 105563317338136) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 1117024661869101120) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195735) (lf 13288128548) (lf 123710025195735) (lf 123710025195735)) (lf 70927023841401)) (node (node (lf 121506840682637) (lf 15034024032) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114341567) (lf 974884) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 8117504225823265783834) (lf 7852630117) (lf 7852630117)) (lf 3244321)) (node (node (lf 3154436131) (lf 9150539907251877609496) (lf 3154436131) (lf 3154436131)) (node (lf 876623) (lf 1153035865829670992) (lf 876623) (lf 876623)) (node (lf 140203907735787) (lf 8191345275000580702288) (lf 140203907735787) (lf 140203907735787)) (lf 3244381))) (node (node (node (lf 13356032135) (lf 1134993976845107230) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365801) (lf 900815594528817196) (lf 26941189365801) (lf 26941189365801)) (node (lf 1549304248956256280) (lf 8117288045344570212364) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9372081034554964132026)) (node (node (lf 3825410057) (lf 105563719991326) (lf 3825410057) (lf 3825410057)) (node (lf 4094124059) (lf 1135033563357347942) (lf 4094124059) (lf 4094124059)) (node (lf 1843297) (lf 114361826410556) (lf 1843297) (lf 1843297)) (lf 141304358904001)) (node (node (lf 105014166282395) (lf 136354743648356) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691421857) (lf 14765416540) (lf 106115691421857) (lf 106115691421857)) (node (lf 1108016365720617126) (lf 9445669802431304302624) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440943)) (node (node (lf 3825541129) (lf 1080956280014962716) (lf 3825541129) (lf 3825541129)) (node (lf 6375989319) (lf 114358336749576) (lf 6375989319) (lf 6375989319)) (lf 141303419347153) (lf 3309933))) (node (node (node (lf 900812294652502148) (lf 131953073414190) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 483379) (lf 9150539918246993887276) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 7674737324360576057356) (lf 14967070875) (lf 14967070875)) (lf 141304224719069)) (node (node (lf 8043492070650799079562) (lf 95669054717996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311925) (lf 9372063005305799114848) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313249) (lf 140751448047696) (lf 70925010313249) (lf 70925010313249)) (lf 3227907)) (node (node (lf 53330676293663) (lf 6420223625954293252120) (lf 53330676293663) (lf 53330676293663)) (node (lf 680003) (lf 846764694902824992) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 1062958370958917668) (lf 16846266603) (lf 16846266603)) (lf 3277117)) (node (node (lf 3288703013) (lf 9298023790048298139676) (lf 3288703013) (lf 3288703013)) (node (lf 22549364817) (lf 6936696422425988169736) (lf 22549364817) (lf 22549364817)) (lf 2056419) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 15033524320) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 900815594260381736) (lf 103915728511117) (lf 103915728511117)) (node (lf 7852499029) (lf 8781541966586139164680) (lf 7852499029) (lf 7852499029)) (lf 1040503)) (node (node (lf 3557007385) (lf 1144031962425442390) (lf 3557007385) (lf 3557007385)) (node (lf 2023609) (lf 1080987067951611956) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520916) (lf 10737713184) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304358887647)) (node (node (lf 51131384602653) (lf 125356808634426) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298010295745849426076) (lf 1112485874379390988) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1153045214430625952) (lf 7674638252865355120666) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3293461)) (node (node (lf 1008911880453062808) (lf 9150422813661565763608) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1035945575865450695) (lf 891816092325429308) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1135039063399416036) (lf 8117459208518689669180) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211601))) (node (node (node (lf 303109) (lf 774704907143184412) (lf 303109) (lf 303109)) (node (lf 7449468967) (lf 9150539916047970631720) (lf 7449468967) (lf 7449468967)) (node (lf 8120885333) (lf 129751768203276) (lf 8120885333) (lf 8120885333)) (lf 8389615707)) (node (node (lf 10671546503) (lf 16107372568) (lf 10671546503) (lf 10671546503)) (node (lf 8120705081) (lf 131955758268502) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 15838576676) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808577)) (node (node (lf 990879889489084556) (lf 16913072252) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819226783) (lf 11812134960) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 8707854079378573721626) (lf 16443613413) (lf 16443613413)) (lf 3195173)) (node (node (lf 15503532199) (lf 9371909843336049639448) (lf 15503532199) (lf 15503532199)) (node (lf 1486246157188972610) (lf 76974940848136) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9372026984762366017742) (lf 9445732879214366670928) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3162463))) (node (node (node (lf 9740061028098481635332) (lf 131952670761000) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369129474381430828) (lf 8264952087519248678956) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8255152219) (lf 891789696731217932) (lf 8255152219) (lf 8255152219)) (lf 70926889492573)) (node (node (lf 87971199107208) (lf 95668786282536) (lf 87971199107208) (lf 87971199107208)) (node (lf 855787295844221082) (lf 1080981572540874836) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051105) (lf 130854501072956) (lf 53332690051105) (lf 53332690051105)) (lf 141304224555201)) (node (node (lf 855771900802187414) (lf 16644964472) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197728433) (lf 15972810803) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121016361) (lf 891809487940616228) (lf 8121016361) (lf 8121016361)) (lf 3309873)) (node (node (lf 101166882300070) (lf 1080959578549895196) (lf 101166882300070) (lf 101166882300070)) (node (lf 14027448519) (lf 130851011411976) (lf 14027448519) (lf 14027448519)) (lf 1153054011731837136) (lf 3285391))) (node (node (node (lf 147336437276676) (lf 109963243511860) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466531) (lf 9150593961442522431532) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 9445624755439914237964) (lf 1810525) (lf 1810525)) (lf 141304224522429)) (node (node (lf 1286173) (lf 16107536428) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919622172) (lf 1135043461646352504) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010214945) (lf 140752253354076) (lf 70925010214945) (lf 70925010214945)) (lf 3178761)) (node (node (lf 10625756950164884652056) (lf 8486258962213521129496) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15369674885) (lf 98418102239268) (lf 15369674885) (lf 15369674885)) (node (lf 1941613) (lf 999913472794427428) (lf 1941613) (lf 1941613)) (lf 3522881)) (node (node (lf 4094009381) (lf 1080980469271134236) (lf 4094009381) (lf 4094009381)) (node (lf 1080987069898670280) (lf 8781370829800298774536) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1859763) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 16912572540) (lf 1204359) (lf 1204359)) (node (lf 103365905588364) (lf 9371729708147047514152) (lf 103365905588364) (lf 103365905588364)) (node (lf 1761367) (lf 9445723832432693313544) (lf 1761367) (lf 1761367)) (lf 2089207)) (node (node (lf 10182836931263069306884) (lf 1135030260728823904) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564839) (lf 1117024661063794740) (lf 1564839) (lf 1564839)) (node (lf 1135030266232471708) (lf 114359947362336) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 140204578824383)) (node (node (lf 51131384569869) (lf 13423345728) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592287) (lf 1062947927746248716) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 7305757414586021543962) (lf 15369789603) (lf 15369789603)) (lf 3244315)) (node (node (lf 55528894308389) (lf 963880281621315608) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575865442438) (lf 1112511167039520838) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1135039063399366828) (lf 8191291226307494019142) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342673))) (node (node (node (lf 1105927) (lf 109961632899100) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 1080987067146305576) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885273) (lf 6493947545257412608012) (lf 8120885273) (lf 8120885273)) (lf 16980599019)) (node (node (lf 1253401) (lf 95667980976156) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1117015866312949856) (lf 16711622837) (lf 16711622837)) (node (lf 122610245099679) (lf 108863462883376) (lf 122610245099679) (lf 122610245099679)) (lf 70926889394241)) (node (node (lf 990895282853224588) (lf 16107880534) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221944865) (lf 12617441340) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449927751) (lf 9445804907121590779930) (lf 7449927751) (lf 7449927751)) (lf 3326245)) (node (node (lf 15503515783) (lf 1080989265095852056) (lf 15503515783) (lf 15503515783)) (node (lf 1925339) (lf 7674476113383164837896) (lf 1925339) (lf 1925339)) (lf 9372026984762097385646) (lf 3342687))) (node (node (node (lf 1188972293469052932) (lf 109962706640940) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 132503030833321) (lf 8264979109117012951084) (lf 132503030833321) (lf 132503030833321)) (node (lf 8255135771) (lf 1071933684510392332) (lf 8255135771) (lf 8255135771)) (lf 68727329366077)) (node (node (lf 101165808427144) (lf 13423149096) (lf 101165808427144) (lf 101165808427144)) (node (lf 1126004372998078618) (lf 9372062998708729348180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 122059079008326) (lf 70925010329681) (lf 70925010329681)) (lf 9482770506747171700960)) (node (node (lf 999903581619609750) (lf 139654620758136) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 141300197630113) (lf 17181335680) (lf 141300197630113) (lf 141300197630113)) (node (lf 197920146898984) (lf 1062946276330831908) (lf 197920146898984) (lf 197920146898984)) (lf 3424567)) (node (node (lf 101166882300040) (lf 1080962877084827676) (lf 101166882300040) (lf 101166882300040)) (node (lf 16040714439) (lf 6936669400828223897608) (lf 16040714439) (lf 16040714439)) (lf 1153054011597390000) (lf 3391859))) (node (node (node (lf 774704907278172292) (lf 1008908580441292858) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3825639461) (lf 1080969475362652206) (lf 3825639461) (lf 3825639461)) (node (lf 12839492374438441861148) (lf 9445732841830971326476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445872513900345131228)) (node (node (lf 51129505521691) (lf 125356003328046) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021037) (lf 16577003528) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490641) (lf 130857722298476) (lf 141302345490641) (lf 141302345490641)) (lf 3293449)) (node (node (lf 10625756967207516209176) (lf 6862963498122637312024) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 125358554284164) (lf 114361222430756) (lf 125358554284164) (lf 125358554284164)) (node (lf 13429788191944845590572) (lf 8707709976285125509168) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227975)) (node (node (lf 7315365933) (lf 1117024659453181980) (lf 7315365933) (lf 7315365933)) (node (lf 131956429430984) (lf 891787497707962376) (lf 131956429430984) (lf 131956429430984)) (lf 8389566517) (lf 10201686040))))))
set_option maxRecDepth 524288 in
private def p29337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207a25dc3c1077a132440a84c282e71fb43e4415d82ba12ec260816300e60f040ac83bd098602e47298817101e05cc06c87fe898312d440f84c1097601cc0b18159096e394c0ae86c919961b4440e8e6d0ffd1b263568e391c79130673584bb82ba12d40b1807300e21304364882b111612ec423482b999612d41e083bd1056397c26688210d6e188c724881d0c5a207a415c851109e1adc426861d0c5a3922364c4c1199605741e083bd0992397c42588470d722142260c15d07820ef4415816300e601c47078e2b09f604da0aec15d103512ee72f888509f239a409b883c82bb12d40b1807309761b24366888b113e05bc41a815d109d12ee0b184c1097612d440f8e63110b058c72085168983332c27a84c1110918b6165862c90571324707481580e60cb405c81568ee71dcc4428e45105d1dce3b98e4710551dce0b98e20896b12d440b8773135e20543ff49af9c1e1dcc25a8163135d383e0b1807302b2398240ac16300e605b4401832d02ae02e421e8814935f0b0c40580d89027126c734480b804a006400e83bd016226ba3b9c4b502c6205c4078e4b02e6394c3ff80ad01b112d625a8773101d12d672e8e650ee6058c25a8e711016383c400480b86ce396c40083050922202c04d88129ce305943ff44b59cca058c25a8e6f86d20a8406c4e5b9cb6200225ace6519960b141618e5d1cbe20743ff86af104212d4736c43f1029397672e88029ccb1dcc732880e9cd301cc0388e69187e045468c4e658dba206a168c26f05a139763b9816300e6056425b8e5d102a203c19686db02ae2074056843f0ffd39760b187730fea203a729c0730fef0a5414881568feb01cc729477382c61dcc66586b30fea12ec41047f59cca200a3b9c6ad1cca39740b1807300e2200c25d81590942208430b86331cd60c8434887ff0fea05c415a87f710021dcc09d82e1069539ae0398163015a055c14880d89cd303ec07f8c649ccf1fdc3fa4e659cba0cf40b1807300e2050409b8e2a9cc70fd44084e5d9cba398c27d8ccb1c921acc35e8821103a187c51a4e639cba39864018e5f998a01cc0a38c849cbb058c03984bb02b213ec66586b31041222670e88889cb704c440787ff0586370415083689cb31fac38d8e57811a039a72ac67d0935394e1968369052a055a728c0e71c9f373c3814e4d8172209620184308fe7218c433844710491dde3bb87790fe513060b18073004a006400e83bd1c960564260833b02ae26bc40b81730ffd392e401816f102d3926401816b0ffd1d663f487589c8f05bc4114e4582d605cc4254835913e05cc41a4e43866e0902720c4931c57200471588029c7f01c46134e3d901e207435b88209c7706dc2a6462b8c3a18aa71cc61d0c5938de304858f0cfd38d60da824a9c6717c43414339867216ea70fc0711c3d38c630682889c5f04746224e29866a38a2716c61f0c7a1a8a715c167101d384e039807118492296249818b00e601c4709475b8c421d6a443c8a50d7a221a25dc07309760562714c07304ea192416f4e2780e2098410f4e258b261a12711c6090d0538860b68846851709cc1454e1780e609d470b428784e60ae41434e1f8b26089270ece1d113e1af44424e1d8d761b04445415d815a0cec0ab415982b20a840ae4e1b82ee1c1470cc7ed0e59385e19482d68fbb187430382bf0c551bd637a87dd0bc11d6e28d854c86930a343ad83489c2b19243534e13861604ea708c6110511383e0398071026d371613a8dc4851309cc1444c6783f207ec6334dc58c923712706cd5f04023152453c6bf114d262e10085670af9091e31e86a4848b091414f82469307262c22089828e2b1f5c38a468988d203ba142c27305091a1634485e30d09382e31180b1080610ba704c61d0c0626d2703c6090d0e38162f785389c0709d416b42c98c3a0b22700c60b0d0d37fe146875b8eb61dca519c61d14650dae31081bb0a46152a06fc5e30be2107206bc0df052a035a1b3c36b05220d9a57cc6730dd2125c164c2c90c0a18ba06ec2c701ba0a940ed4af785220a7c0ed4a41955e2bdc3598af8947b04bc01e80808f8b0b1c0ee46f38de61f1251cc2c50c611d3e01e837c847708ec146874f0fd21d7a51bc61d146d020e038803d010528de164863083bf188c2d783c5081212f4323842f05421a9a0ecc1d90526077a4dac2c90c5d26be05680ab098a26ae1e08028886b26ac4d789b5086a26f251ac2cb0c6128ce165862e936326c451e8a41086a28da4d8c9b1147210dc51a49b18876110451949ab935226c421b89aa935310ec22089a89bfb180c3144dfb80f209546fcc7050fda1d4a6fbc071010537d63f587429be71c246f8c7d70f6137be01881cb00b51d2e379874a9bdb174c1fe473d8f7a1cf26f5c46b0bf537a62e2856b0b311d163f687449bcf11bc1e24dcb806a372c03c4de5838e378e022805a9bc315a411881e68c5b18043164ddf858e075a3efc7f10fbd1dee3f5877a9bbb1cdc3f686f89bb7159c2bd475b8fee1d6a6ecc0c702ed375e3a187eb0e0537562e28dd387b60fea533c53f14cd374606882aa9b9f1fac38d4dcd8f9e1ef43854dcb834e372638387398fce1ce26e3c621036e0aaa6e2c33505bd370e16380b1086236f406d83dd0096018c1cd4dc18586061c06c4af595ea15545244dbf836e152a6dec0b1085d) (ReplayFast.packedGroup 6 0x3392389c6231c9910c632884f908c6125c24d812f193a0cfc09480f7049a0f1c644803d08361064064843102823b0a218c4cd098a10c405880b50ee51b3e06480a085b302a47578e7f19c2194427c8463092e104424d80f70cb21b3c0b1813519ca01cc19f83c7185e39e401980c90e0a1c1c3f687e70e5a1c4c0ba80a1028202242648b4101ea1a5434d82d8977b130c31180b908611dce0b184cd098a132421886950d360a5414e80bb0bf60d843b983c50a4a00a2367c65109f2118c24b8411093603dc1e38c9d024a1064367814118960e9c6448e57011a1c6c3f587030e1e3b3c03e80a101962ef2767c033005e2ef2367c4f908c609341e384cd098a10c414a82a101621b3c1b181949d9b1f9c3894ecb811a03aa367c3c709f2118c26284cd0ca2125c2018431016213241fe86cf03293b260e68ec78196017e017805e9d8b09d416c4eaf9d5e336a761ce571d8305d475fc71b0fd61caa757c0a91d5e3ae240ac46310293abe7578eb08e671dc43994ebd9d760f12412c62310493aee2b985710bf53ae6670866119b93ade19f817a9d6b0234759c2cf01d53ac61e58cde9d5f33841e68463015219441e38659168a338c67284fb1d433a2434b84971c9a130a6d0cdab1b420f4c6cf4dab879a0f2c6d540a98152333274fc1f50af93916046809e856301cc1e240a9856202a26ccc0711b31312e28383f88563080c1058d6e815302a462582b09b3304bc74f4c4b875e0eb4670857d0f9a1f5c3d88a3d19ba04747514a3d80e228f25a1c5031c891e4e35084c88dd7141c1eac3a707f10ac66708ea1185d078634b85bc815302a40878c9c835b190c16c40c380720202054c1f11896327419f8d99075e030c670857d0f8e1f243e687eb0fda1f5c375872d0ea61dbc3d8825905ee0bec158833f00e20eb41678c89015200e4040812919ba13a423f40c3867e0ebc12b87530fda1f242be8ce081530c8c13781ad16862f340f082310152337c26e80cd02fd02a61d584a107aa1e4c3f4875f051a01040618175015200bc00a4c4b989639fc1d78ce10afa1f3c3de870b00f630ba3b5c7ed0ed53ab626a847e9d5715f43e68ea98fae1ec47514ea78a1620ea752c50b07f93a8e20a84809d4300cc73148f7844a23da74fc221010939661d68e590f8d3a7620884809d3713fc1fe4c4b8232043c6254e8f8fae1dba73fc20b041231d2723c7710e1936661d78d991cfe3384666857d0f8e1fac38d83cb19be3a3c64e81511912040c1e58cdf02a232240a083ad1c8d3a3e087833f0f921fb439681411d1d395e1d68e568e631f5c3984e499c9215f23a8c75304ad1d0e3a187eb0ea1392672487c69d331fb43d64e8f89e605ea73fc3cd1b320f2c1e383af075a39fc6718ce119be33946668e890d2e15f466e87cd0fae1ec47478c9d0a0613242378c890216139423f4e8f875a3a3a74bc62308613a56167891c9d27073402d4e9189e60fba747c4ed1d013a363e68df108fd3a2e23184c89d13118c34b84fb099136660f881f51b313a1627e8e849d0f13dc1f74e85825e118c264849909361a74741c60b0d013a0608b847e9cff0ebc670857d0f921fb473ec7971cf713c41f74e79822601ea73bc7b10fae1e6c1f74e7580f639ce38687710f3e0fba738c493125139be09780809cdb00b403c4e6b87de39a612c8e658eae1e72731c3af1c411336311861f09993986311861f0985397e14d85f70a95397603b87030e0a1fac3f6871b0df2039c004805a9cb704c40cb4e53805a016a390c7d70e41392e03d87031c931fac38d8e47859e03a2722c697099139062728c329c7b012c1d1839a9c5709042e04e219b8e01e270ec661042a047c70ac57d1b9a01ea707c4cb0f650d4e1a9835d055537ee13c82770051371e6e6857c9b7707345174db1839a237a6d7c4e509e6354251cc02d039a37ea4d7c6510af91d5e3de8756914f1e7c3da83e7075a11f2452c8a5114e13642728dba914f22946d884d11b6d229626d84f109ce36ba043c0230036021a0d9cdc705560e6c1ce81b3077a0f74014840b085d228e019810d00ed227e0348067058e0362445c03b06f9222627683ee910f00cc442c07d1b9a15ea265c7bd0f9d131e26583b9098d213e1dd83bf098921362da85af0789211e05a842e908b187c19a8e148d4f187c353483d85fe190c34042d780e609d416b483b8b920ff241ac887114520ae0cc8dca9043222470e88a71139207e14a829102c1205627e849a902701e438287ed0df201623c8c791076d1fd603c86d187ce0c2e38687710f3d0b5e19982d685d3207c36882e919960c2c1e08cc11026205c3fa86b109d60b144108cc3065e126c0988362902701c46158073190a062c0808800901f0b3c083883a901b1f9c37d46d18da2207c1748ccb0dae1fd640e86bb102d1b5e30e8a388da3398c40d4631859e2032260c61d0c610ba618583591c2e01c440f880d09760ba410f880889770d6465e44b5848206f42db430b9932057625a881f098205740b1830b09760d9a260c4c102ba058c3fa86d109771b5c0ae81630d9612ec70747f58dae12d41e0881310891b5e25a881f098205740b186d70da31fd440144c182ba058c72f84c1100205a40b28e69102e1ffc27d86c9858639ba260ce5f02ba12d426081630976207c18586cb06cd13060ae84b5114a)) (q (ReplayFast.packedGroup 6 0x1f5c3d346ef8fce1bba3d0c7e70f851e3e3f387a48eff1f9c3bf475d8fd61d720d8c7eb03611e363f587b68bc31f942f0478b8fc617823c4c7e10bc111863d4846088031e8420043b78f1a0eda3c3c78b076d1d863c483b68ebf1e3c1db475d8f0e0eda146c76105191d063af828c8de31d7414641b18e8206c200ac6f100291bb637680148ddf1bbc00a4f1380e6056272fc121010118b630e862c9c77188471d48478816211a123c61f048d1a260398688946b187451a4dfd8c3a37f24dac61d136903c603980f081db01cc07640f380e603ca07ac07301e91a8e30f86a285bf09d416f42dd84ea0b72355c61f0d551a9630f86a481df01cc077408580e2021203fc07100fd18be30e862e8c53187431446a98c3e1aa204ac27901291536310854c8aa318842a845498c4215226dfc6211b7d152e310854a8a9f18842a7419b84ee066a040c071010136f63118dbc885b188c216442f8c4610ba219c623086517b62f68e5e8f771f5c3dd4e5182020234728807c9e230e8c0344f0f87be0f12755c4671d553c3631389569e17034c0e980649e1314c47814f07877212623ecc7bd0fb13c162948f038ace08044434f018a621602382c7ed0e0a3bfa77ec0471df93bfe100807884d30d4411f82689dfb01241554e6f80e239ba77dc53f0ab53be6100807c80df00bc03740c380e204bc0614ef3805a3bca77bc0cb0f3e0164380c7710e013bd63138abe9de701dc386c70d0ee21e7c1f44ef180ee1c143f686f900df032c02c406d80da005c0374eef8a0a0ff2776c66108fd3bae06684e902fd3ba60228c448fbf0a342f087df0eb93b9620284749d5711942fd4ea3801e03aa6d0cda1079e0f446da4e579c1e15fa683cd070226395a683cc4d020e341a70cc74b0e451d8e14687790ec51c763f6871c9a8f0b041b047ad9c321eb23d8cee50f6131266828c49188203fc6354d059a0a03ec08a8d209a0b351c0848d049d43073402f4e938df23a363f68704923f0d1c48f4e8581ae22da73cc02f1bc539c60178c449cbb00b417d4e59823a040c6464e4b88c61262724c4430901385632386a69bf319842be4d09805a073403c8df904b1313e0168e5c85b709d419982da8edf0114016876f00f131160668058987b30f408980fd022e311261ecc4f023e042c61e4c4f989e041c6844729875e0eb4330872898f324ac49086b5124d27be277847e93d709d416d47cf859e298238dc6590cc233da054c71b01421fac387409b81520f2404d8cce8edf1c143f686f91d25026e04d80a9079e0f246748ceb0f9e0544645810307920f3c67481511916050410583af075a1dbc4f78ce68edf0f241e78ce913d60544645814104160ebc097876f102927ae0a88c8b0282082c4f58c308f9f02a41e883c919da0f3c674809b078e1f3c08c8c3118f2047467347cf81520f24675820b07a233b41e78ce901360f1c1d783ad0f9e30c463c8ce70cc23aaa63cce891d091f3e10583af0f9e387467347cf878e0ebc74487cf19dd27be3308e4893d70eb472547fb8232047463c47cf8cb238523e4c4030bf51dbe3288e590af91ca6746857c85f707346f1409b81520f2466780a9079e0f2467480a90792026c67541799d4203aa04dc17901520f241d783ad04161ca419f87cf0282339c33081170afa1f243e687ed0fae1cb43b787b105f6120404d81748f9f0cfc10583d107920f1c1d783ad021e339c67686610afa1f343eb876f0f620bdc23f84cf09de33bc34b84c908de3baa394c20b02f202a41e483af1a9a19842be87cd0fae1ec405483c902f2353408e80a9079205e46a683ad1d4512de3e0872882f31f3c7388515015205e41e48cea82f302a43e789ef1ce209341b38ee9067e118c26783c9075e082c67786590afa1f243e687ed0fae1cb43fd876f0d8e39e425b810f1cf2050426782f702f23bb421f89ea9cf3043c0388e7905ed3bb60948eeb859e322a774c3c9193d3a8600781ea9ce302a43e783c9079e13ec67449ef879209344f784fb06ce30c46758c9f19de044c19f88c30cb239c272bc0fd188527be1e783c919d11f3e05483c9049a0ebc3e783671cae33ac64f8cef04160cfc32c857d0f9a1f5c3b7810f079e0f24674846307a233b45a48b4d00e20f1c17b82cd059e27bc6454e79859a0b3c645812901e127be09489ef01e612641e280930c163aea72bc3c9075e30c46758c9f19de083432c8dc71cf11f3e05483c919d602a41e883cf07920f1c1d7820b1d4215f43e387cd0fd61f5c38d876f0f9e01c45a68b4919d233b464f84631d120cfc0a0810f1cae0bdc64582cd025203cc24d80930cde3af23e7c3af04163a842be87cf0f7a1c2c05483c9186239e464f4ea181520f441e783c9078e19447504ee78a5215ea750cb4d19d233b42318ea09dcb1f5c37e4ee3882a11f2770c92507ea247a76fc1cd1dbb033402f4edb88fa3b6674c87969daf14a420883809d731f243f687969ceb13b408a8e74815302a466642d99ce601e2054c0a905b23ae276ac4ff10753b4e08c807a9da30284767c6f90e231fb438846fb8fce1bec02f4ec3874e222a757c2a106c10b6616c8eaf0152338432c8ec30a0a3392761c6591d860f1c41d8ce49d87337c1e98ce29cff106c20c8eba9c9b1c24398817e8ee7125c20d843188323af216cceaf01520b6467086590862) (ReplayFast.packedGroup 6 0x4bc24c437f9c120b241bf49b58dce1b9430089b4a04b00d42989024a0e7141c1fe43218d660c841a64ac5909a1a92516cac5146228b42a98a2a958b41cc2ac8557158941ce5668555159141c62b5859a8c7b18f43534ead88a63ab2837c46320db0f841e2506b806a084c03c5069875e15ea833c3cd07d140d61b69034a0cb14fc8305063808a417e82f8da0a0c315743798782a0bf40ac3eb505d86761aaa82dc4eb07c941660f6807ca0af158c328859a909f0eec42784c306761a9282ac12508d212627dccfb90f2d414e27990491889414672388a6a09f00b4826c11500ed412e01783c909e63ba4824d03107cd411e0978fb0a08b20340374f3d87c23cf2071c7451d1a159c100876100f601e4071800503d53e762378f9ca08704948214ff19e6e114c7f8504382a2064a820c497207f15bc2b6841b083217ea376c1990dd93bde0178ef6a07b032c050503b86be09aa81bc1fb206d40e627683e6a06f159c298857b205a1cfe39f87d0a06b36842b28786a06700c47de87d720631c043cf4fd1805a3f42817c673092d40b60cc81a6a0571dfc3cc50298ace15ec75c87d6a04f1e741f450258af6373403c50238fae0c2e1858078a04311643b04fb7805e3eda80fc51f0a3600a41ce839b07ba211a80ec3dd1c15406e1ee839aa033007c035415f88de057a80bc56b0b793b5676a875ea02b002c02d4f559eaa03aa4f5c3a90e9d190e32189eaa027146c2fd501188da11ac7f94f238ace07d4791857a837306e40cd500f8ace1d723c3c77f0f0d40362b38760a0170f7c75e41e78ace079a7e0c0f31f8203ba804c0391ff9401e00781e6a00b195c2778482a0034004050500389361264305863f0bf5400600480589fff02347e946498c920cd43524ffd825202027fdc21b1bed1e063d287809ff3100c20e4ff781be15d27fac47308e23fce29a85370bf53fc66f883b69fdf05cc7f34fed8c4e29027f5c1291e393fa60dd852303353f9e2b2857a9e4311647e984d71b9e3c827f2c6090a713f8e22d8fe187a61d727efc7190f693f762058e969ea3135c7a84fdb801202827eacfd51dd13f6677480451e4f0f3c2118f269faf118c24b4fd58df23a343fe4fbb805a3eec774476785a21d9c2f04fd3828e116c0734fd1821a3dee7bd8c449f9f15a40f34da187a236827e6cfa107893f2e75f81769f933aec79a46cf882a1b3a7e3c08d01413f1606b88b09f8715ac79ac0731e693f0619981ac9f7f035c06388a89f7b072c6f14fbb8df23ee674688a29f6f20346224fb5807202027d9c56b1e1d3ec610d80849f5f1c543844fad840a01e27d5c4231f453ea621181d18a7e2ad20d9c1b303a13e9e2118f371f2e3e8a7d2c50909353e8e1e8853f07093e862b7856d0bf53e7e308828a9f3b05440774f9b867a09627ccc65108f53e5e3bf87ae9f2b01cc23483c49f27108c1c34f9183b2237a7c7ce6d1d26394a7c6c1f300f13e2e0058dca9f133d7c7364f8783e601f27c2c1cd1f09162629a853706e23aac24e858907893e16065805f0dfe1d5c0f9823104a93e0e74980789f03165c7bfc6791d560f127bec33103593bc6022802d02363bc27bdce9300ed3de67498e6c9eef0a7c0eb4f758e961c5a7a0c03b1e813dce2d487d30faa1d143bf8de11ee3002c1c44f6f8ce6165a3f1c035033201f46eb8de08367171c1ef856b009600ec1d18f4106f601a41cc80d301a2382c0d986a1047e16f20e8c04b00760e8c7a0888b06f601a429a81d10a961f8a7b6c1c7019601727b5c21b01053da6381807c9ecf1ba4373863d0d553d9619a86490d553d8e28d854a9ec3076446a4f5f8e0e3d764068ec69eb7100c2174f598ad6171c2cc4f57807237da7aac721076d3d4e22c80ea9ea3114c23e4dd181a6374279bc4531e6d3d3e72380769e9b1c0c03b47e38fc60e727a5c4ad1e931eec3c04f478a6e167430583808ab7157c0ce855a9e8b182c34146f78ef61bda7a1c40701293d061d18f3f8096019a79ec697098502de046810501cd02ce05980b700513cee32b85809e7306640f34f3789a211f279ac3e11bcd3cce1bd8f318c1e14e2797c03703563b5c0524f2d809600a23dec3bf0f793cae32b857c9e53382c1cc4f278dee1dec1c34f258f1e1eba791c75d0f8d3c7e78f81e69e431eac23e4f1f8e9a1e4278ec03d010137fe0f68082856b0ad46ff4f1b8afa3c661da847e9e2f11bc3de4dff9bfe0d3278ac6970dc93c4606885b49dab1f642d44ea78076012c7884e89823601ea728cdcf08b203ac008875c9b8710542414dab88b23b2a6d0c53f07112d0e1c485a90fb21e0a4d4c0f5059a07aa3fec02d00ed1f8622d87e08fe3083473647ed841a1fa23f5c3df07311fa601980788fcf192419a8ec48fcb13f423183e1099116d60e881d30555077e2da81de8fc7100c6e147e1806639423ebc3c907d11f0e1ed8ea68f830f8476a47bd87c22d0a3c9c3e10f251ede0f78c668f53111c4d446918c2e1a42347c6170d1d0e161b6838487170db41c5438986da0e22141c26d05050e1e1b68386835b09d40d647899b420f246d5477987c23a223b3c7790ecd1dc63f487888e831fa43a0474d8ee21d3239fc7710e7d1c963b887248e331dc438c47618fda1d82376c7ed0dd91cde3f6873688c31f0423047658fe21d923d3c7bd0ff910063eb84008f4b))) (q (q (ReplayFast.packedGroup 6 0xd440c951d787ae0e9462551d58a3636fa8e9c46309fa12628e8cecd0e5d473e01c807ea39b031c04f51cb8746222a8e4c5310351471e28283f69e23119c7f945b588d204ac24e40678b6a019c78880688b6b01240238dd10b6a01b28e2c15108de048c07751c3843a37da8e0c453213d46fe109807ca37b137421183cf095946ee27c83fca3730b2c31549538a7e254a8dbc4f3228146d61eb8398a17b433c85e8ffea36704e478e51b18442020a87ac03900960f5c1d290f4a35f0f741e251ad8e721d1a8d5d00d0f2d121e24383c4a19f0f2c86751a9883e11328d3c45308fd450e8a187069fff03e47ff51a5914e1c0438c90009f8f03e47e3519b8062466a8d1c6050c51468602b800b034d3af620c84851d791c161e683e90e0a1e5a8cfc02d1cba3a4c880519d8a520de28cdc1cb206d46660228c48a08b411438350e588fa0f2c6f890e4a32f0fbc8cad0311d8d4146272907b02361054828519387420f5c1fd51918ba60fea8c7c03b07460dea8c6c3a107ed462e6ee81a2a3130f641fe51878a0e0ffa8c2c4030859451e1d383fa9fc3114c7f04f938b9a0e9c6e94f7d840a01f22dfc3d9228d0bfe17f8f7c8b7316fc1dd85b89eab0b3c2b48f5498930f3c7c9477781620362319c6a9108a0cbc18a43218c661ddc19045fd80e601c41e1cc3d18910d361e183bd096a091215bc2b70bfa0b9431c834d0eef1ddc331518380e6380c16e82910bc618ba369c6d3058a38e28c0cc9b059e32028bfc073020232428bec1310c0d45ee3008628a2f301cc0388c95020230ea8b6c07322d90b4631c82d09d470cc42de41e98c0628ca0f2cdf51b9e07a40f283b51d4545de6e481a88c0f19dc24d42bb8576384215fc607057d1a463a08690857f0afc31751758d4e16da8b9c5cd20e50a1e3098286a2e3174433a859aa2df0f042838498a2db0cc4701516b9f5e01f272ac67d0b3521260988e54894f128c2538848a2d318145195167854210ba8b2c935146a28dc03640eb88b20b3c0758e1920ed458e1838366a2c3045403d515f8412047c03d515d833237827d6c0351f59456e03c91599d1a455e3cb9066a2ab19ec2fd515188c60f648a84ec98e0e203476451539466065a8a8c4f90991453e101910ca29b0cfc08b8eea9bb304446ec42f786820bda83bc56920ed452e40687991d21452681883eea23f011488f51478a020fe288fd11f0fad451615e8284a287203476e513789e644da8a0c0c902ed394616785691ca144fe04687110e3a1dac04f80e502d60bd289ec08d2277116407551399db211fa89bcfb907dd24de32d8936a26b032c4ba51338d722a9a898c62709ce2afa897c02106d60e6a7dec0311f7944161e89104a25b16a43edc74d0fb544ae1eb83a500960e6a894c51b0a91449e767809ea24b189c49a51238dee017272dc7971d1a396a890c2811225447e818805a9f6f3edc3cc4e5b83f201e26f1c0451bc61bdc6d042f78cb60bda4edc3551cb50ece21189da87630ec400883b301d60b3c88ec7230e9607aa88dc12d042e01fa075c2cf021603aa0a6c08f029a03ba88cc2bb0509445e368907a87db134c1f6511586b20d542ee51138cc215946e347f9879a0faa348c7f90d2144462b381ff059e0edc3af87210e9603ac0079080a21f0874042510d867e09627a5c04508463d2c1c3510b83ea159c884c3eb1d7215ea883c3a106f144160228388a20713e41fc5101841a01e2873c34721cd43fe29a853721fb3aac24b4e63841a398a7eac02d022a3f5287dc0cd116143e605c842ea1ef0e841bd50f580ce0e6444fc0b1113d43ce23f8f4f9e9e1ed2878c4ff0b9e0fda84ed09d00f943be305841ca1bb13cc06690dd07dd393e7278076a1db19d42cf502f88c613ec81750eba13a01ea874c2cf14b929de01e838094d329dc2228a68a1cf13d40bf50e58f360f9a871c6d100ed4126824806ea1c3031c86fc28112d14376818805ea1b702c474b50d987b20fe2409c02d1025435e6fa81e4a1ab0e2481583e8a1a70f24868c4f307cd433e27083e6a19b00ec1c050cb8df61c1a864c119218f083c03e50c586761aa2861c13300fd406e74b901b085d35fe04680331afe03aa860c131062902be0568160815702bc0558028a17f04c433b849ea17b1c843cd50bb83920a040d550b98b8641c285bc7390e3d42d60468c24a16702d401450b18a860e7a6bfc7210e1201f26b2c6130511355610a82131aa9357e6b28d7f041e357a6b2c209040a3592857d0af2162268421d89a6a16310fc21e8abea15f2acc4cf8447157142b626c83ed87960fb2855c1cd0392301a854c3bf0b86165a56ec6210c3e16da56cc04d07352b561e0829d0f5301446fd4435886a1ea456a843d08722b7256acad908862b8a3d4c4450f5210fc56a4ac7945e2b1c2ac8ad0a14f0f6c2e483f6a14b105484f50a38aca0f343ae50a1841a15f2073c10908b2039a84fc11b20f642766f9847ca1371e5c1f4509989ca0f9a84bc0fb041a01ea84ac0391ff5424e0999091842e0212847c01b0101423616381da9b8f371c03e508b86aa099a844c1250d11421e2378151098902de22c80b6a10b105479b5083874a0fe2840c56703d541fe3cb907d9d1a41ee019811b00ed41e635486a30522178c315464188de03c231fc63f0c820f12347c3270d1d41de11881e8a0eb) (ReplayFast.packedGroup 6 0x15d42f18538a4cb189c57647bf8c4e2b32256c4ad0e4a1efa896d2651f553f3e2b4912d1f9d49963bf9264a61f104486652bf884601f495f8fa2a61b17c434052e98a624ba2985c037021e0a0404f530988462b82983c0b108654c160cc91e2a607116c0819301859e44760cc856903ee447476552ff850206a27dccfb921a145de08c828122ee01f297ec1fb20594bee2ae87a18f421e6297cc1ff25794bde6f89084a5eb07dc63452f38e2a1cea978d14500d934860808d209c67179c71952ef86be14240cb52ed83f22e12963c219258d4bae3ec85a6a57708642e892ba81df03d407781231d894b1e2e892c6a51f19f494752e98426159444352e78cee4a3a8aac66b22a93c1e095808e97030ee47838e8309350b0e16180d895972db408a8b80945f2b445658557145d03a608c810117bd039607280e9001e4b961da81eaa5c713c48f752e189ce47ba96fc14f05a60bf28dac04b074a46d2079c13106aa086433e83190b3e0aec8f04093812603ca965c1fd259501560d1800900aa027a5fec1fd17f9307e1498c1ea5bb07f46675209859e4b6a60fc291049530669048c1909be307a96dc3ad075e05e296cc1990f2e1cdc0d152d78cb63ab296ac14719154b4e26d868d15c94b465a08b450bf543b610c90eca59f0efc24e52cd879a33ea725c4f91c952ff60fc8bfca59707e465644618cfa1672210c42108c14b2619785bca58b08f496252c786ae09aa154c2a9052e0362962c23f05554b0e0e5902c9c7338e4315860509394b060cc9080a57f1dec38152bd859e420400780e4a5770d5c13346b98d1631e435b86b9128d4ae623a83c4a56f1e7483352b589be0f92718c3151c620c3a959c657248d4ac66f88480873b012c1ce52af8a0e126a2c0c6590b014ab64228312a557046466752a98202322a8b9c3db22e54a9e275920ea54b0ed423d52a38aca196471052a18996262a94fc281199d4a7630e861f0dcd02b60cb80ad03254a6e2ea92998a160ffa85dc11f21753da6167810703ca3da294bc29301b54a5628290a6a52704544f7417b81f6051c0bd49ef8cae27ba948c6170c32169a947c4690256126a7ebc4f91fad4a3607b818ea197071c8658faca517137491e5289881e3aea8d3c4d7234d486616781e49d1713f474542fd824a48620d6c19306520bf40d652878236195c6e35285879e47f293ec1cd1bc548de91b870a9c9f03ec727927ca5070d1c0bf417d89c60d1c0be528188d203d293fc009071149f607d8fd2a4f704c424f527981960414050527789fa118c3c95077859e41da93ace0f0b0149ce06d8194a35746ac1f65271a15a40ac624526f9d720f92936c20b0cc21602935c2310ad2066478f52698a7e1572933c6cb048d49963cc90aca3ef088c18c436386560d8a722c0fd018e0a047224ebf8682353a75bc0fd23ee3afc75b52638e3a3f4a760c1471d823ffa930c10f01411d762b283d10eb9497e2b283d10ec1497619f921b8192486a92dc92512b6494619786a88f171044094846900fe494424e446188c21e2a92cc3c524af192c16e52558a8e0e7a929c0fd23ef0b3c8fb525183da26ba927d0150345493614081a29d3f082c88649cf8ace3a7a0b8c171139d492e27283eea4931984923c5650af9491627d84969e37082c33081171e351f7e34e864e84af08c40f88256846b08d43ef511188b64442921c9bf15e610fc5734f5588b63d52920c133044148fe152829301b1484e29f9212a47b108c256523ba2522b2a75bc1471d6d48e62b381fb1e7148de3ec9212a46b1e5c0b98ddaa46711640859110a46313846d7522f88221122909c56924253ade07e8eb6a45b132c6ed522b841637e26edc1f51bb5487e22c921ea453159c81692278e7e15fa3d6c17f0f5a120a3b6c09f1d9a1db2912c2310b55488e3d984cb1e7546860638fff0e461c7c39e880d2341488600780a4a43f03fc23e408f815a023c344417b868e138c0bd521d825211a424e521b821e05fa054c0c71ffe03e404680a8895b051c22d84ac8ecb03f488846f18eca1bc290cc46901e1485e80183c4a42b04ac0785213846216a2908c32d06c134161a38258987b01d461e8d04a41f1164084847ea41b0d5418c520b877e166a6b3c1f903fa359a904c4d309d630822cfc2190cfa167a185c30b07d1481e1e683c91a954816310839ea407086472a4fcf83323f3a900c1151ea147fe2cb83bf092d47f622d875ca3f701146d051f988b2114c69851f788b6051c07451f584e609d418b51f384f209d4079516ba2d602928f8c3bf0b3947be313844ea3db3ee483351eb8cea18f28f4c67d02622052889c68d12b50c8635983209ca3042c72850bb842a444a82dc0372175407e2f5901e8c6738b431940eb83e203aa15bc6bd056d3d2e1e78f4a9aff04046bf502584264092790c3cd20b51f8e07f8f20876307cc3f1401380260ec26aac20d1aa92b5614d8ad488031754777436f86de1002841c3d7210543c61ec90f0a1630f7c85850bf8c0a18ba78bc509217d36ae0a88f16860b04146d54287860a0a1a6b2c03d06f50af615e8d64a3cf02c441248478c46211a8f2c3bb0b35478e2b481ea92c31a34495c95f12561af44b051e186aa09aa8efc4691e1d47761ec85011bd9476e234812509353d4e33e85b484e309c41378f5286730ce42db51d9829e)) (q (ReplayFast.packedGroup 6 0x9541f7902d133614a42b583df0e9e0e4c2dd85c309e22d7a13bc053166a0a6c147827704f20bcc0ee81cd100a4d5c7c7490183922c1247fc08d0dd918c620e8a7682af00ac5aa8b2d1ed62c3413b8279006a07e403c87070e123a344068df10f2e055c59e863100520c3c02587d7168118c613a80730c622c8a187cafd007e37ba0abc01504ea09cc187402b802a09d4139802b007a00ec4808b0d16aa2cb40fc80790e1237c40ab830f84320d5447f8311061e2d3c328867502462d7c9538b2282af2cb457e8b0d02ae2cd24f6c355061d25ae10c908a920300f45868b2d120200ac0fc80790e161c1c39e880d1d9a2cf4140811900aa01ba481c15101e901560058054920300ec57e48ff84ea09cc33e8131062d23be33a821e8e873784118868f8e86095231cc27504e64d82179c1f303f22dda0afc4d32381055e06590ca802b0054586815705e62c9c5aa820d0c721e5c746807b212e03dc0af8b228c733a44593415785e6055c4b586390d1e1c2c3ab899b04aa240c47785910bda23fc2aa8900933708c45ac488988c60f12347c9ed1416055c59382f300f63eb44cd80fb26b22d8231cc2f30aee282c170896b11121ab433a85c30b4227b4593827504e62464487890312b218e42ff8b2d0cc63eb43f78e8d1cce1e5c34790cf12b61a5c5a8488994160bcc1268299051e09d41398369111219f418980f716be055c4f6807b1d1a1e5c7438b2691132c9c4cd8e8d0f2e288c4448bb094473a343cb8e86933727b40ab899b05e527b600a8b0c933701ec7d68aca92d70a6c179824d053209020abc01505e6055c0f78b1282af07cc1794015965a055c00a8083043a2d543d88b4105e6201e29883c9245a409a00ac157165a0054403892916e9201e179824d02ae2cb400a828f053607544038b09125304cc78e480785e60a7414780d5125100565938f1d053a0a3c06a82f3053609340ea815701064dac01f8127060e24a45808199006e072404688dd100e22ac0b580150e4202da494c1c7119f0334455416d805e05a60e6911e82af055c59e416582d205b40b289ec82d3266c0b4896a82af0bcc593833f1416093414c828f06c217cc2f481570d0e09d413988af920e2454173892882af0bcc19f8299051e0a7413a827326ba055c06c8f1d120e245446788af05ce05b449484931241282e1798b27049a0a641478361167a0bcc19f8b2d05e6093414d828f04e6075c50588dd033e241a505c1f103922894505859114454d4602d8ddd20594b061da8480a1a70b9c84042f3966a2c9c1798b5526a24dbc5868b2d21a61e5c3a28083042e2cf49b681ed16460b3c960536d967a2d542f985e904e64d745a786872241434e2fb85f90bd217cc9b690d325a14dbe2fb85f90bd217cc9a8936d25a24dbc3cb87d6a6df2d54746906b16594db69b68b548f6301c43d8536d80964c549b583a300e62c344458b230a52159c10080fb110d4d469a88b54a6d701c401e8dfaa6a32bf48cd8b2ca5ff00b418552ed84264bb28fac4110a5229da8f9c199239300dc97f51b7842e04e24ccc199006e0a048e447b180723cb2179cb2705e61ec44cc8b0c9f6f086409d499981f62cb401a80771d1a264e3cb8e908f630bcc59389930f622c3459188a31d1a1e5c0a0827504f203d42378b4f07da2d423d8cb0d021a1ec20afc299053a09d413c80ed02be47ca4c9cb2705e609d413c8b2326a211a407b80f502822c343d8c8a30e121cc48db42f3964e2cd484a821b00e200f40428dfb01ee00fc17983ad079a0f2c57e8b5916a215ac2e38b2d20de41c45a786511bde13b43d8847e85e7425457e829d212a00f40388dfb007e086c042828f04ea09cc9b58b231f6e2d3c8fa8b3d01aa033416784f312fe264c4ca82f3092626629b5c1291f6e2d3a9b4c5310af544863309120a6cf072c76353658a720e029b1c3a911614d8614082cf12093dee0168e4f01f600247bd535f87da1e5c74c811121093cb613b82791e594d760949350a6b70f240228fb79f6e40e29acc12b26a14d5e01f8028a6ab03244565353843a01fa9a8c46923e547d6099867d043a47d2990cdcf2275482606690a38396017a7e9c0fb1fa53f8e00690a29fa7373c7f180111fa5478e6e781ff241239428d4c11726411dd600591e28d2314ec2ab91a9073d0d2e0a5834b096e1dd2344c6890256333a31dc63b0d214d3e265879d21314d366f98482a69711441e25349805a456a9a3c21322b54bae9758782a68b0ee424e4bf59ed62fd29a1c52913d54d067f384cb256d4cfe7b58c06a67b085c041533b83ee23c299cd1990ef61c3a99bc4ed222d4cd601987049e4319cc8ff4eb99e423ae49594f1188ca3c42999c031019a448a998ceab09f6125c37284190d2a17ea997d03f0b2d4cb61669304a65307dc9944de38062378a995c1a905ce4c12994c2cf26094c9e022903587a240d26f1c1cb1bc544161b684530f0f1e1c8cc50618a7e072c298906122094c9610b81270109448e02281cb22463682991c11d264319842414f718c1a0a2a3eac62708462b8a3bfc56507a216a43e987d50e8a1dfc7b881e6a63f3e8423052458cee491272dc0351cb642b298ec4f3263707ec88444ad895a3ffa884c5670a62442298cc8a31d1a1e5c867531782363a2497bd2f70e114c5601d8dfaa62700d486353118a3a) (ReplayFast.packedGroup 6 0x2802633c1f518cd23e6019928091e723e422088f2a7bb07cc6334c559776072c62a4c5b98ca07bc62d5281823641ec7d780a6a4ab20fc01446b18d761ac45014f6988d2125a462c43b118936be26c8dae9c5f04646684d2199b2334c26f8cce865b07f47b4415b865a056a620c04f07be49524f3c9e71882046c6904c4193ce3102683cd07199d0dae1ce839907be0daa57ac61d0c3e1b7a2fec5fd107d27a609f92810269279e08c81031c5d27964f289e70d6a27a2522ca4515ea2bca93cc02f082a49e29edc62714614de68e5806908060e641ce83df23a94a9e9bc92a68e57373c3959140a7b30e8487b849107f14f5e2b983c49c931164724920ea7ab139c32b920ea7a711a49e453d18c5237f430085969c9b413c08a8e4c810f15ac09484690436171c0438fc10b35191632286a2a79f108c26d8448a79b17141fb53cb8a1219cc24f469b8d360cdc264524f858a38e20d5c0310ea61d5439b880d249d06960d5800503494f1e95e8d5b039a300a95ec1c90396303a931c71d0e8a4af291ec4dd08b6051c1e7923d18921ee400492629c0b178c702451f8a3e066a9cac5f50bde11d2961c1cb27294ae601892c2a20b17549e34af1a5621f32523c567079e4412292c19b0bea17bc29292b8948b2bc45228553148d2bc62ac855715e14f261eb83c4872b211c0148395017610ca9e3c4ff2311075614f829103a94f060bc87d0a6434bf439f8dda9f9b40447e645858b0a0f12836c56b20d949862de85b7037a1532800c3a71ba9393e0168fd89c1b0a0466c4a15811a116401793c08e1f4c8438748a1822246921a5c31f0695225e27c83d907ed22560468103014121460468e4e90971c1c4068ecd20010c76063926086370c7418d8a14894f129c45088950952212a253c4a7112e12944284c6798ce3832127c86510ae093c43752a780960e8c01d8f4100d2382c8ea839c9bcb00c46f2529d80760e8c025806a9f97051c7e54aad8d6e2ab2942c3db254d49de1b69284a3bf01cc8ef40a9805e02a2918c16324610ade18d82b6a0eb13f483a515d83de45724f6c12d13d946ee1ec91baa1db17448764fdd82aa49da05ac0b51fb92dce00a8b72975300ac5d44af9a53a2be289fc10f227d40060179000a0070efc80153c58c8a0f127edc6f30dfd1bee0e686fa80af20347668fdb00ad43ae27490eaa2cb189c8b253c38192113a891c03122454f0620a8ee31fbe49e2771c4e51dc54efe0388f4980763d229dec1211e394eee78e80f723494ee6307841c902300ec1d188111e914ede3f384c6a0eb118c83a53b58a0246227e5cfff09c203e40638fca8ebb0db43ae53b38a52472a9d8c3cd24d307cc18547a183921f5c29887a124d14ebe0cc81c90e853ca68c783a307be3ca47a04f6d80623db29d6c1cd21b94eae2a1911ea7531744339920b1f49469601784e5019646929d3c5f50a714e9610381a690770f6c41d53a387fe16443a753a1867209029cfc5b7067238529cec50b214d4e6e1a38cd8a143159485053998776165a9cbc1cb0a624e560188045019a4e4e02e8ddd25854e462fa85e508394e269c491fa95b30f5c1d08c4a956312446b24aa9872e2b647ad4a4195622904554538f84024c5a9c6c62715a138c608f93129abf14fc2b283d10b5135566aa8d5e95f7046c9744a4195f62902558ca4115622bee35b8afa95631abc5584afb8d7a2bea556c6af0d6a2ab21a7c29d0bf210ba198c291069e0cc4718514189ba450297bd07b02364bda9c5c04523324e263c2870100dd46f622984d921493d268e583a30096407c9a44c4998923d248de538782523ec27d2c6731f494e1699087aa9f3329dc2cb84111f314e0e28e8538a7030f842e085bb0d2e177a477c59911de165a9bfc11100121b3a8d7c46f00e646ba9bec21d2185469620a91a4a6f740fc1e2537987ba012c1cd91d500d14dde1d385bea6eb005c0278f6306f94dce1d39102a6e305e43c8536f8aca48aa881c3d9220542260a89088a17317348c9501394661b8a78ac5031e2919b6235846d077e0f8434b85c3217216642db866d202539fe73f906e9e3713b481c87971d3205cc78d536d843a4d6633a90b8a52708348b0870b0e12132c6f88f2b076a4a4a9abc4ff214d4d268e58f31231d4b6e3988eeaa54f17141fe5099879a426294bc21d0105496616e864d24b14a0e016807c8a4706ec291854ca4d707bc9354c6b8c0a3fe2620cc6b020a31028e0c6b91295447e2b685269e7b0a9494b47139fe6472a25cc4631e7a1c4c3bc44b1897212c41e250cb8ce642e284bc10900ed422e083820900f91d3627792828817102c05a80948e4b181431541798e4a1d340bc50278e3a1d1496d87609ccf08049a44b6196c22cb2071ce8d1dfe001c0714bb1814a2dd6221809e96c300ac5a8c035042640941d7830a9613419c3cb830b0e8a2c160028de0920711bc13a827912052c061f081e0959719f493d490183962402512c12d221d288e140890e941715ac83749ed84ea09cc10b89ec861f04847da4277849609920abc59111cd00ae015801502ae2d5413b8afd061e2c341798b2d166a0a6c14780350392075c8118b411e5a0e8c42a430f9f6a470c5968121167a18e45914277966a0a6c14c829d00a609dc586936b00a22cb4120830f038e00c40f786f90dfe203439b87570f32)))) (q (q (q (ReplayFast.packedGroup 6 0xfba2f9c1f3160a3e322f6c56b0a1e145c0f0c3e10b8607822f4c2c50db61c922d2c32f1c2905c60b889788b4717fc17782828b1f18148dc40bb817642ca29cc40320350c061808642894f07dc98243f18106490478e43658266443a188c423076a0ebc26c83110f7612ac2d190ad20560e12188c79b215909d61af8f1484e715a41e8879080a32cd40288015802a00ec06a8f931d860e9c1fd837b07760f642f982990d5603541ff85f70bd20a3c2fc862f083a141c282848f0a72480c1b28a4116bd096e27f83f68493116485242438ca23a72110c02d212e1c1c0eececd03b7023493c41a1850222b2028cb35002a0a6c14e80d5232601440d0881b1bf5005600a8b61169106862fb829b0a9a17a4147862f01aa076c51783a9033b0e9c14d828f06ea076c0ce4015802a2c342f485f9007a4dac0d08b491ed602040ee822109221072110c0d505360a741ff83a700a107762fb85e926c9068606a81a10106085c8c98ba316fe333c9ae863916c9068601e8df7042e086c2f984770bd21a1c06a82732326333c5bf91211751067606a85f70bd20a6c14783a10c5e153452240d584420354179819d049206740d080d516ed06860ce81a1161a0a3c2f485cf0c560a642e280d5044207b414d82431eae07745c38b89270608c43138a1c834315dc0158b7e833b0354110825b0aee00ac0d0819d03de2e3a0d0c0d5044207bc0fb8b8a833b096c0d08a250339068606a822103de2c520cec28f04b6173c14c85c501aa08840f6829b048617b40eb827504e60da4188858f121609cc1f8819d0342284a12dc0d50442096c0f78b9481ab088406a85d3094e169431881fb163d18c611080d50ba64bb42d2c0d50ba609265c28249094f37fc110425b83f6088206ac2210be617a414d8299051e0a7425385770b8e174401585ed17561a943158baf16fe07e40fb8b1b199e42544f68b0703b62dcc06a81cb018e25dc4be897b0b4a1adc4b7825b12e5129e1108dff1752088425382011625129e11081fb1751092658682010443092448082210bd2174c9f143f1851e17a43158a1b1516155c544422191c62d2414d8249051e076c2e985e90bee14e42ea862b053217cc11086a50bda0fc4516828f0bf20a741fa83a106e63a5c31843f18bd217dc29c829b05320a741be838107ea0fc41d0882500a22b542618dfb00e620640b084a7176614c45c149019692238e5b08015805615dc00a85f70bd2238c58648f5805a49f2318c0db0869092659a82210c6223d44cd829b0532092447ec3a711f923d648b88f505360a6411082490c6217cc2f4828f12362d5457e85cf039a1a943158b5f1216287c4808a1d07ea1ad450c491b8442246c5ac8afd27ca2c347368dcd1fcd246e11088f505360a641248631053a242c9b5805107422bf40e68a16922f08842f6490b93362cd2480ca85149e2a1c2c88553150523d6147829b03ad18c65a482210c611a0618681968c6300ac2bb85da844308842e2857727d1088631885e905360a3c1108ba9161617342e481dd0c562ed45ca81cd0c4e23a2110c631123a08842e68681002a2c1c9b5803f16fe00c40e5853126a11a0614785e90442172c3158631123a17dc2f9829b13da1a040ed853911ea14c44808b8916f2196447548f584ea09cc485891711ea25444a7826105ce2d04491490184ea09cc2ac8531123624444ae82e716f1238e2fc853914ee28f420e422192020a3c14d863103ba24742fb85e9165a088458193830a72238a110c91d0c622404596828f053607740e688d5044217dc2f4853916f62dfa110c1cd0bee17a400a81630a72238c5b68220965b17cc2f48275171e005478e8a3d025a04845c9868717162d8c3308e94920318c42e4828f053607742fb85e9165a14e45bb890116f714c44714b2d851e17a4315829b03ba2cb25a0c6bd19b12cb62fb85e905364e0c29c88e50a9a0e8446f494d87421d3a318c91d168218c448e8f2317522dec4a680150792030c59a8b4f0b962d7c59684eb221125363188f23175217dc14d891d0f6215342f4828f171e172c315853916fe14c44a688f5129e097c2ab88e496f73c8c5d487b1007217dc2f985e9171a2e642e58015174214e45bd80c3223614c45ce867f172e196c4a84b4187b617a42fc8b408c6324742f485f90c622d241ed8b41874e3594558841c8c630054318802a923b48b48348b0d169200ac48e83af204a2cb248ec91d1682012c015931500e62c8c071909aa0d32c34916906927d300ac5a45069a45a2d249f48afd0fe200b4385830b27ca132c83453e9a45a3c8c586922d1752159c9168ba916c240945bf53e78a523b0a916c5c527ce48b29f1c5f727c54f9e2fb85e927c714e4761522d8b8a4f8c5aa93e515fa2c343f8922d0e152c0e2988b02a7cb14c459653e38b9a17145ca8b150ace40945bb53e187960c2a791c5770b8e00ac5c748e591d223942a988e295633ed41ea83a7156118c63d88b4107921ec45a0836d01862d3c1878631164614a422c8f228c6317a42fc8630961700ac58385c516152db62988b6d27bf04b478e5383839a072458152cf8b22020a48ec0332045244e48982e312394a062788cca9f9b14dc7e64069809201a262dc583270530fe1318f7706d128069678e5493f7316c0f981f91ab527de61f81f91a1511e64fb89fb08f2) (ReplayFast.packedGroup 6 0x187c7154b9d801e068a5ccc0bf00c92d8e23693d68f0307ec914444b8096011c74b43358f02112a13cc03b08d6222c9dc837a81a3034427e8b9881a3034401d827907ba0f841bd8b99016a101c04a812502a20bf440a84c7066a499c0c9427984f2008c068803b11160dec5cc841b080e118c1e280951cc214740928b62973300ec445837b0c1e101c20e4b9780e611a47d94b938bce4c325c6c459020a3b8a5c3c12316f70544320494f8ad60f6c4a74b6b8b9e3a6a5a1c3cb25692c561ed8b13837a1d6c2db4ac5a0fa1df253eca7b14fa1ad453a4a8b868243a2537ca8506f9292e0b98e9909d6195c9528f2a93ef0f445a14983892a3d124b0c9830886111c53746178c2e1854525495da7223cc21b0c2c104ba0d82181c2b906060d824a4c463093524f6386807a922f4f1456247f78fee48420dec5b7037a16f23eec2171ead1ede01a90c88a47148c014467b8b9e1662316cc6727ba1edc62e460780760dea198c4590216084493a847e815f2a2c0808b13015e03a458a810d190203dc198867d23d22f8c303835504320c6486093a9160e1f744228be912c22f9a303cbe117ba00cc19891e916f62f8a198c33117c10d46284860686632f945a88bda85b318148a940af962602bc95440998c4e4f3c04c844c815f04340808c81122e0cc408c8b15015e0b64643867b13b6123c31483510c4e32521a8c93d013222e2198c101164a245c086810119020934028833102322c5407b803312ba00ec03383a319223224100902286630464080810d19022c546438331079627dc7ee8c8e866304340808c81122e03dc08c8b15049a01444ae8033015e0b641a8862d0ca2251c69e84f10c4e1fd449a81ed00c60cc41324947840201e4950870a85b319dc64340af81ee0464080810d19022c5448b894905b214240c9849f25de106c40a80af0676404a16cc101192a03dc08c8101021a320458a8917049a01444ae894900660b644a3494986aa321a16cc0f7023204040868c81162a245c126805112ba00cc27882d90fba07b4906820119a9251e49384f1128e13f45b549479292251c35e892096d713c442283ef0f2e3a3403c81ed21823bfc66a49f7879a324a4aecc870cfa47a4079835504322c1c18c90c10ba23d9415f892716d634fc69d912d13ed249e313892b12ba1acc49349f7836634b2368c6d11f59245e5c389f7162a2c4c0868101190200cc08c80f7171a142448b8b93172b00cc0f990229727142468f8d29143608349f08d26922f2e3c24d867719aa083448b9100971f463c20c841b2396012c1d1803b07720f042338b611e5a407c2fd4b8d8bbe00ec5c48b8d041a44045c5870b075e0f2c1e48e63099615ec3288529102a472c6934b8d9e1a34f25c5c20d06152e266fe91a307012e1e0808c84970b0d6478a4b8387962dfe26c8b6984021fd24fbc1010232321c07b8101021a320458a803313ee47a45b481ed00f21c2c746873d0f2e2dfc29490ad1a2607248164b7f80f23a343cb91cb07d2408c1e58d2696d347a40f980791d1a1e5c5bf90ad16d12dfe8f4867d0aee00ac5a0849b099e0fac1e58c8e93ef04340808c81162a47a401980751a360f2c26c89f70fe92dee1e59268905708140e4852910552cb60fc90229627046c589810115162cb45e14b79903e036a596c10d020232048eb8b790a0e04649b98b2d0b422dec6438c8f1912276c211853f1d860e9c9838ab5a2522ad25bdd3e726e6475c6448c8f190a3eac1068fef0ef92cb608681011902046407b8b2d23ae141c8b98d231a5634e44ed8423074e034c983929b09822ae43138d3e965b0e9c28383ff18960ee41ed92af165a348a5bcc119020204346408a8b190e03dc5e18c910cfa4abc1dc86ea96ef14fc97591fa96db47c424d4b639d56485a5b0c6230c420e5a5a0cf1123e12a2e54592a9160a032c58a810d020232045b08b40889b189c26d844c96c332148b98c932246320a5a0cad919112cb633e86770bb12c7e23284671fe6165a58dcec922012c5608d8b1382023232585c20506152a2e0808a8b02363232583c5c720e12a2e0808a8b1926040406590670f3220348518c82960b032c01981f300f22c0e37d8706951704340808c810066046454580791d1a1e5c58144319d5610c2581cc87215a323c27e8a1b1cf63252545c101023201d40f681f3151627dc2b585c71caa321a545c20119212a2601993b0950f07244734a018cfa2802542d01120d92a0e23184fb0972125a527c1ed061529262b381fb0af529061da857883ab07546a3491b83de246a50fc63f1d0512fe25f90f8943b15ac2e293d09437118c8be4a199d321d8482b847e80ff086c03f4a1789a6114c8724a13882246724f6c5652049266e269911692fb00ec953497ba07e3dba4bbc0df14ed25be1ec846b07891f5626d87d492a3189c5244547809e151c1cd494f8b8a16f2491cedb07c9247629f891b84623f3a48bc70b1d1a132c3cb83e9075e3b9c8e5477f8a7e08c43bf447ba32a0fa2178c4531e6e0bc423d490ba46e3e32471c7db1bc1206630587bb880a1072347c68f22b91e463cb874522b902ae05580d88e4b159c0ff8df8891b124424684950ee51b6e2b585c724051aae01a8f831f791a1e04191b71e39190e20d8ebc8c733b0c318c51b269118ae1d391908bf314a42cf45f789d6)) (q (ReplayFast.packedGroup 6 0x4d4a88bc36d0792116482d81ef222e4f7c66a46118c2229da88bc037020a0a0480983e8a2170f2476046ed806e1bb2760cec107d144269ef91b0a20300e48e190b782720202377c103011a066416786ef0e3e3b2a814d0b703453e760908f9c983740a460d4f3b97aa3ef465b4d7b995a3ef45e54c1b9af6306c0228f3b1bdd3996732914e9e771be439b92b89e6710447994ed7a63a356a525c1731e763b5c52550f98cc24a949154b6387c22d8a740c46d078905e608581789ccb39947484c7f808a00bc0638e711d9e3f1a520ca4123ea46a2520c66114823a0227bc4f709c231fa072c71d0e8a0392874c56b1edd43967678bb4a1ab15dc869c24d07e12ece19f8bb29bd70cfc6f583eea01f4c1c03246638cc6332c1a18cbc8a6713b41e4853281eb02d407a471981ee1c6278dd00f0f5514ce78d8532a193044438c50b3842e049c8e7471985021c6284dc00f239114ce1e4836d07d614cc3cb4e578cc200f46b2837d082214a472b91a8914f049c78e471989da105406488a70e32028a740c6611d01186e3a2820706da0664840826f0a66186430d83848ecf035c06488b68a671d140b982070332159c6ed89cf2472403484090210a5a14cc329822f08aa1d9a80cc01b203141f629b87ba9bd71e7c399921a8deb0a0420a86f48fdf0a0405146f58192028a331c33f273518d61f08add1bd60f1223fce9901fe1164810847f0c6a1bd43f7866303de341241cc28110710bb61768c9c9f33139488b46698b8e19a27c6c0bf25c53dce2e8902f1ee625ee1b8897a9ee7174491d888a85db0bb47b94669843219a48384f73984e325c596c03516593cb626c87f49a9718fc23a4b0983e62c226a1c7970be73a343a285f2865b08ac196476b83e208c42b48f728d1f446497844498ace07dc7c642ed85da112401e8ffd010607b47fd9093194a326c8c08c970ace066429881eb235a47ca224cc9d07923e641768f1d026632643478ca507d21e5c3ca879902e61dec3c784488d1f3c740998c9b007a3ff464080f7010607b40388a0b192e328c140803709b2404c1f745ed806e1f5c298857f9a861e5a176cf2d0072328404181ed05da3fec10b8c97194a326c0cc85670a621984347857e85db32646a58f9919323274796876b0ad617b479a82ec9f33326404181ed193a0f247cc8ca69e5b1a545e244b9a03e1e5a224cc9b07923cb44e785290cb229dc65484110972328c21184d9070a154c2244f99923a325a76ad3910701352e64e8ca1194a0f2464b853109ca442a3b5c03926a603dc0938c810ed64db46508c9d08b20f2465484eb12471054491476b80724d4c0938c8119421dac6a590671d831e5c551ce9917191dae9038ed519010bb66508c9b1946114c26987d70f2e1e7474c87370eae325c83e856b039225b412c8ca90b863e6429481a505da0bbc23f45ed9932328464e87d70f2e1dac38e87951902326c08583e3230207c489d82f703ca0024654822b1d82170c2f6853b0b7213943f38aa29dab0db46508459194e15a4118853f1da941f664d8203192d41de01b9037839240da834d34f0e49285e08e8a16a0b7403484d50578c9a0b72815c53106611d268ae87491be22e32811c01324651dfe0fa877ea03f1c4439b8f2ea0270b3c0cc87970f2a1cdc3b581e50346094c17a4fcf8e964ada7c6d22723e53e0e3d78ecd014505e62b48459059e05e41394f77842e430a7aac7011f793d160fb91f29e5b3cb464d4f3387523592365c32f0d9618f2796c56703fe15ea791c34104b13bde0228ef70fad3c4681883ec9ddb047c7764d7d8cc215f4394926e9a87159c0cc81730e6e1d142bf90d303512b961d488de92db17dc1a08e688d2b014c1f180d701964d8a347c7cb0e7247221adc231038e07bc34741b7836e1d6a0b7c4cf0aee00ac2e886730a6a14dc57a8eab092e10647f9816f207e166c0f69203093603dc279852900f61c2c39e84d919a60d6c8f98d4286b71c2c39e835f0dca1a4c8ac91f31af905be57a933106b61a5431786de82d73b3491041679e66222a0b2c16502de05ac0b3896c8f93183c3e44ae3a36a44ac761860723aa382c94e43318cc20cc235bcae30d6e2b92053cd9d09a2367a051c0a70006028a0dfc649141621120ddc1bb037e00a2773ce15278a1a9a76dc53125f61f5a760c3c921a93af601980af00f93abe761895d0c0d3a7629893409d2b0f5c1d0839926ea0e5a741cf3106f935760e681cb1ab9398e1ac86e89cab0ae41424e45852a3aba715c453079646aa712c12726a50d861608f7706c137fe1678d1698bf0c34712461f9ace07dc62f461d8c3a187c3704dfb8462330205cce970172132218ec02f063934b601b8d2c9a47042c691484f877e213a6fcc1f120ed0d46098835084eb172c13a4dcd843245c250dc4fb143509ce1b6827286d7012c1b54a15820a28526a3c3cf25152f9e0198be69a7f0f6c9e64607874e181a25fc409097d151e1ef85469a7b0cbc9334d3b805e468202ac00100a934e61e98f549a5b083c8bb4d239bea478a689c033250d319e10d93be98bb4e8c04146cf82221b3a25cc4fb0971312e01791cc97d300d49a34be7842a4a8a5dac0311c892ece07c8ec0975f0db492f4ba38406416a5d0c32b2591091e19d82468b470abc2d1462188b21d72153c61305150a8e31082a3054e) (ReplayFast.packedGroup 6 0x3bfc0f681fd196e15fc6564a01965a0f241c1906720be1e5c0008e8d00ee1c648f4811919591a4e5968b951955187633e85d106ae3734500861d207d166e339850924162bd4820859a86bb10647f986930dbe1b941ae862e9a1b26d481d4c7f8a124a3a585c0351615306e5a0849c97f7023408180a497b74e2c61a4b37817e2c02599c46906a12c0614081190145266623481251f82126a4c9c0af21c5039e0738141098d247683f9066922319849608e1c8f7b108c49f431186220f2427283e70f2a0db47f0476580662e2a3b1c3c91e591c667dc82ec8c2b047c96b41e18ad607822f0c7bd160115fe33e8b068a6700249854169a7162f520a1c1691fd6050a0f1d08909fa054432080b5276d05b67938de482d3050c0b4816d03c614cc84a90b319e633443eb8531006e08442bf453383c605a41c183e3007a020c7fd81ed2686306a22fcf6b19e5078e0a1816902da0e0c6618037039200f48198bd1061e0bb483b8cf31c4a33441018281229e043c0d7c7530e6e2e7480f416d996605a60a183830a6617840b49325277a0bb40b690951f6a1c6466a416d87920e0c0a193bd05da40e43cc880d1f7a00f47fd8bd482d31784299814307920e0c0b4830f05da40e43cb87110e6e05b40a1803d1c4a0e0c18782ed035e432465e41af828600f471283c907060c3c17690390f3a1d5c3cb87451d3207248a78111210a334c7e1915d19ad05b601e8cc70392456422f41698bc2050c1e4838302d20bb481c87970f321c4439b880d1f7a00f44538bc9035e2f2a0b4c5e10a6600f40a18121010a07b40b691210ec6418c018861502d23f0c0f1476397922f2c3eb81c9006e0a0496c46159f7a00c440681690f320fb4662416d998e05b45ea45e18a6600f40a183830bc20bb430a8763212a32da3b1cffb26b6301a30ac53302860e0c2f082ed079240e43cb8e990c2a1e743ec8cab242632e230accb702223f0c8428cb48bc30c3c65b8bc71ed605b4655453382860f241c193bd05da13b498d87d70f2e05cc1c18143277a0bb42768e991482229c6564519882e32f222fc8a719a9078e8198d60835f07248ac414383c6050c0d783c9070628f417684f32636320a0d7c1af08be050c0f18f6b1a2a00dc0e58fbd0df2424c39b819919aa11fe14081f70345117e0a181af1786425464841e58c4e24420d7c533028632120a2d12d1a35050e23f904b03c6050c849847f0c2a14cc3eb879702e61d140a280391bee07b42b39369195a2cac59782cf1236264c0f541458fae1e6440687970e6e35ec5e381fb1331050e30a853303c6050c09987d70f2e05cc7da8806828714cc65e847f0c2a0f241b6891d0ace1d9422f845d059e07fc07c8b371666332483387970f2a05cc3a2926303ca491c7f381eb028a050c0d7865f0a3200142f0913f04fa1d8a4c9c00b20bd24762998cbd08fe18541e485a1166e2ccc868891b859e07fc2b380f90f2e1e543a2926303ca07ac0a28143035e001411d827d227d201e5fd87a18ace07ec9b4479b82824be23b5c46307c2398473f471d9cfe41d230ac1e308fe18543b5871d00723ddc6fb8cd503da32dc1678037050244fc4c9471d88fe1dac1f183830e3a2f52072c14101c91dae7b586158a661854663471d9e6631fa30ac03d08fe14cc0f1807126fa32f40468cab019242f4279930b198a1c54505879b0ff2332223fc38308fe0bb2299c53321aa078a299c53308fe0e0c9d682ec82af055c04145338a660e0c23f82ed03c618545f28d1503923a443ce8757229e335430dc1331f69185623f8383007a0bb40f1937d190e13cc6f54533849a078c1f8838308fe0bb40f190bd007a4df403883c90a66282c2798e910f3e1ccc92e8cd7195a17b629f891a8a6732d42998cd28abb14fc3b545338392157223fca3d03c70f241c181e30a660bb423f86870bda440476b8d928bdb078c2f68615100e344230ac3830a660bb42f687d70f2e1c747ff868703c61f5c3ce87570f2e05cc2bb83e319e232cc10387a103923b6c9b4825519ea14ec2b1822b270117b623f853303c617b48808d368bdb0e0c29982ed03c60f246798cb3039207bc48e8cf50aba33449b68cf71d0e0d1c734455d83de00dc8868281059e44fc3a9453383c632cc299808303da3c7409681e30bda334229ec24d221114ce0f18cb303c6323423f81e30a664254679453383c6330c78e812d03c6334401b808303da3c7407b828120261f5a23fc1e31dee2f420f1c1e30d0e00f423f81e30792020c88d81ed221632442b387d720d21e5c686817326d111fe7b581e2882f04748d242718fae14c43cb81731491078e0f1910b1909078e0f182712216320c3eb87970e221cdc01c81c922b21e543bd83c90c363242209c4ed05d909c60b687d70f2e05cc1388be517b614c46ed427182da0f241b6845904e2416c60342718fae1e5c38e836d07920414138808d007a1e7437987570e6e1c4474c83830392454c88b82ed09da487c2088413082e29dc29485610aba185429e853308fd078e0f1910b190600e43eb87970e6e1c440e49159220200e48908c8683c705b43eb87970e6e0f8c1c181e317b600dc0e481ef268640b28acc037023a080c1408b9d22a5078e0b68bc70fae1e5c38e830506da0f24810803d0f3a1d5c0e48df703da078c12a515384060a047975121825a))) (q (q (ReplayFast.packedGroup 6 0x17f638780a487170c3c618416581c6339c2bb816501c62554667838b01c632c43558bce871717f42e3857702ca25542b580e3199e32c43db87091be21c1c76687030ef61c2c39e820f006a00ec08f8281033247cc0d185290aaa0e042cb84110ca22c0424180a5087a00241c546ab841e1aaa44cc56b1e8e16642ce85c3113125562bb81650ad6038c2fe85c71b9a08648388cef0ca2046c83d87091be23ab46748fc3191624f6273920e8bfb17f449bc0e319810bc626882f08bfb17f42bb816500ea09342b580e3196200d410281c91f5a1c2c39e88ef126d090e121859691df32c4816852911dd24de1c48cee923f139c93246ed9d264a0a2fec5c30aee059407185fc8d33045487545fd99ce33bc2738525a5ee42946748459172906e60dc89aa881b11d4292840d005114be3b181c91771130609d85fc82d34e842dd416581c61a642608c3719d605947c98cb71e76020c5ea80370df2085c0e581990e6e493466a4165998e038c6758cf30a5e2f5402281cd005e016c37f875702ca4f7c3e18cd51e4634020b2cbd5039a00bc022805b0dfa1cc437f87570df21c440718ceb194a04446828d0101ae05a4274925d03b63bac67c8dd919aa324419e84ff024e0592297c0e319d633cc7ab8fb5074e374c2e48c5f1a0214bc9ef893719a914be6808cc7194a458c48f44c18dda14bc038856b0d320e0c26083db0b8a0f144aa93df276a3a9449e8b150d263852596c1e10d2e06f459649558982400401e856b00e20f6c1e2838315aa171456e8955043a46cc03883c517b711c45008a77173343bc2cb495587b615ac2e28add00e237a40429071162a2a14500869323d604e2260c0e31982339c2608bcf005e073417d86f90e221cdc01e91c31962456466744c181c6339c01c84c122420c3c6678c8b011a32c401b81c905020664814913a8983038c26042c1858230fa260cce7193e044420a80c909d21304677936d199e4974396871101460a0465844c189d2032408886270e9a25542604b959f86322a596ce430482131c15088248a5f1bb46198c2b0a5e2edc01782fb0df21c4459681db18492cb62978bb71f862f6a297c0e3186217142b58b2d0f8614ba596c3db18662c3c586856b184e04441d38ec30c0e14dc5008137083a101441f83c4940301cc7fa83c4922b0cfc48a498b81ae032c45549558f1e1cba331cccf0cc63afc6a24819903229da420c84111d51e363c68c0d0392300249eca770b2e182c44cc63f0d05210646c82e711b5206640c85968faf4b6c37e478d839a072c6ac4763839a315234cc1ed0d321bb40418c368ddb3dac071836d186230a47c98bb7008a3ef437c8bdb1f8642d4376469983da1a640418c2a8d3307b404186988ec34e4453b469983de30a2349c29f0eb60ce22a8cc2b03e230b20ddc1bb0aa118de08c893c8aff11bc83643a9875224ca255c125103d10862e190e887cf170c2bf438588c64dea188c56f1d0109c62b49224828719cc284835f0dca1a6401d857f00cd038e13880e3028630a2138d0330d2618dc1388311084200ec0a180e3161e171c2b583c909ca0f9c3cb84770aee00ac1b683830ec60bb41c28c3507c23f0c612845901fe1d844208fb714310e161c183c909ca0f9c3ca878d0ef611dc1f184a108a6108c938850f070a12ac570803f113214ec34580b5085a16e401485f503711d8e1e484e507ce1e5c74c80e302862514297835f0a0637344928c35185a1054178452f871230ea260c41527850c46349863708420f2427283e70f2e1c4423b827101c6050c1c18c390a7e0c4482f8c35007e0004004852f00763c2c3b18c3b0982189c4aa91290a924e4486647638ba2140c4a246378ec6038c0a18c2b04e210841e480e3028618dc7e187919d82309231bc27103921a4c21083c909ca0f9c3cc878f0f2a1e343bd879d0de61d5c0718143186a114c2118385095614ec3458637045616e42e18c3b0c4e15849e78529261d1d8e0a180e308420f2427283e70f2e1d1461c915d18551d8674c9021243e158c20883c520224332210c4210d27038c0a18bb68aff19cc87485090a6e14d41b890fc884309c407181430afe30cc13880e302861a4c2b585c7240630b40fb814301c600ec1c1881b20de30d49388423084200fc49f81c3201d1a4e01d814301c62c3c2bb802b070630e429f912d186a3dcc61d84f10c4e0fbc3ce87950f321bcc3bd878f1df6157c6d08529038600fc866841117324b8a31bc1ef04a915fe1c1857f05da13cc1f7879d0eae038c0a18c2b186607248a78c2d0cfa1e4461c81ef0842096461a8347150630ea2bfc0e3028630ac0e4857f01c6050c61981ef01c6050c2108c3514163f0c7ee91e9184a380c616821f059e21722bfc57f01c6050c615461997123c322bfc7d70f2e1d14071814322ba30e2297c6cf05d909c6071814304e230da210c3c909b249c421183ef001600043cb87950f321cdc3bd878f034e0e142948553245e4332071d05101c50e269e88f0c83c747a409281e284df0b3c44040e38d262cb41e48cb30afe32d40718cb7140232e42e3856b1f86480c6418cad03fa041c49e40e387920db43eb82010ace1e5c3ca830b0ec205cc3a280e30ef60014000898b0af642041c483870c6e14bc295826f0c3210822bfc693165a42b4938912d0f2e000465c8e8d0ec6) (ReplayFast.packedGroup 6 0x42422c85f70076337c1218ce483e3059466d801f05da059484a813f195e30bc08681350b8e23fc0f88ccc827f04fc36d8073212a007c0b28caf07ce31bc6a48d9d03f213a4852931708a241b46cf43e78db601cc84a816505da0f9c2bf81f918e24d7c63943e785da086436d85c70ad63cd4287923114e90d761ae8c5703fa358a09fc165212a32bc09f835d83f24bd209fc165195e007c0b2856b11fe3cd409f851506ba333c6d18d49050213d4484435d803e04fc28a85c705da13cc4a2413f91fe425400f816506ba31bc66792ab006601f46e4813e86bb42541768eb1049f3ee4617413f85023d144608529084204fa00fc01f0186093c3d8851e8557103423a84091881093e00f8fb501ee00e489080c3061e05941278d69199e34946ce8281011a00dc20a85fc849f059400f830f018600e4890823f999a33740e98c8883cb180c31741b39ce63eb20b6c1f9195a08246554097812e113a048c281023205b200fc091003e0e8c02583df231e38f45c787eb0a8e2d845cb84191f6606cc3b491e91fba087c0f282410e260a3c06a8b3503ae093a0f2c6670ad6087c83885b10c9e0b5c70187e522cd06ce00a81b2803f02440b2801f19b62d14617823f23d20794657423f807615dc0158143185e23fc65781f903ca282c27e821f10c6216c2788e0c83cb00d40fc8eb10615050e21085c307ce1424339853706ba0dea00fc091007605942b585c7002a480c47f801f1ad22e6c66781430502368c5c481e4803f171c4ef801f1036282a00fceb1003e2df45cf8035004f07e4796401f8b8e00ec0a18b89003e3c346b9401f8076171c0a18b890ad6480c01a81f911e6106c20c9185047e165c333848b1306123c3fa85fb003e02bc46288ca803f05348ec8fc1003e009c78585270a8a0aaa11fc5c700760dc47f98067053e08fc34f875b0b7123ce01a90cd0a6e14d475587f5099e125c2ca88f293bf171c2b5920311fe00ec58c8c5718d2050c1408b8913f231da048c0910746012c8c791cb0fd614dc7fc48178a8e1da6705929d03ae0a54217451fa396463c1d1804b0fd614d41ef8b6101be1f22048c1650122336a121c3e10ad6170c34b8b1304860e02048c16519ba05940488caf185e32fc7d68e8d0f2e492a0afc15f1b0904f60b28c2e817b0e8c7a08ea70a8e377a048c165002a024466d83a307be2d840d94091802a171c0b2856b0a3e2b740d98cdd002a059428f80911f86171c2b5803b05ee0074785813d043219a44b58f47017a3d6209ec13d13ce200217bc56b15ba0f145428b84812300542e3856b02ca147c56e81b31d620bdc00a856b1b9a024428688a5102d147e1f083df0a3e35ac6d28e5b18e1147e1ef8b4507be0f841de83c701220bde82882f6847b00d408f841502d5074e0468a9e8123171c10c866912d647847ac823d03a6147c04842f798d22b94639410b859e042a0f8c28113bd042e0f8810b05ee48643b44b2d87c215ac2e18503165919b62b583e10cda0f1231ac627134d10a608f8109190d054e40f8194812308fc01d8090817b14d411e823f0b8e15ac1f0863515ba008c00e92c51fe637440a98429017902469628ff31dfa02440144b999d7a1c2c3a58c8f033209ba5c2c46b17320e02572c4d9023a114c4914a9fa70a2e324fcc627153d23fe14586130a6e43320b5c2810f6e34b40b587068a6700dc1408ba325e602921c3c5c30cea2e12074cbb717862f1c5e580e9033200d403e8dd704dd0c4e22c8109213909be16792e51afd05b65ce80a482cb05b4137909500e2171c071836d0ad60594901906f010e333c6588bcf19d2322c018804508b61bba137c16d0ad6171c137920302c909be0b280e3186209bc039856b08d20f141e3906f01c6333c18992dd255633a464f8cb1006a01f438187070ef63b3421180c90a660e1a189c26f0ad601cc83780e3199e05b42e3811901c633a423481251f4a05341c1843327a2300421189f884df038c645826f13ce038c6678c3125ba01ec3818dcf227a339a137c56b062641bc0718ccf02da171c618810707163f74701906f01c609bc667438b826a2002189c0e3199e30c496e8c3119d2116c4aa416d82da059217dd0270df105b618980e305f63f0c6608cb102da11a461881291f8633a46588cc107060e2c01c8c9f1c4a333c140833f021e23bc4ec8e45076710cc1d948ef8516184c33c849c85f7038c66080e305f632c20b6c0e3179e33a4022816c85f7038c477831305f615ac038906f06da2f3c6458ce9008a00c422d83650dde333a17dc0e306da31645df8c43008a00c417d88ff0df123be18980e30ad623bc03880c3007241bc9be8ccf193e322c674894189ba3ada477c0e318610c4e62a88ef126e2b940b280e3070633a4658842300760c4c2348125029a3e942198c0117122502189c0e30392081401a8c8b2552023422d807d0e161c0c38387570e7a373c7668ecb22a63cbc1668ccf04f604c433e8f9b06253156477893702ca01d407191e9199e082410f8c3f8ad6202483748ef81c6327c0718cb1126e038c102803500ea15ac0e4810d00fa1c2c3ab873d1a0a33bc2e188ee9803189c6774bb982123922572c0e3070607643c68ae4972b03244554b1586ce23724aac2cf1afd1e4e0aa87928c6b2d8c31a470f8332493466746ab811a032c93c8ecf00bd)) (q (ReplayFast.packedGroup 6 0xa8c5a488051f661194233867d11d62e5c7f98421015e235445e8307091233bc46e86bf11c109be0f682f3168106ae5cb8be116ca2d9c68b8ff3084234d47918281035504ee09a801f0276072c5e7413b826a01e45cb8c8b199e083c01a810700fa1c2c39e870e80f304d4618801f0276076409a878d00f20cb45e78ce71982081473688d50e161cf46458109117a0c1c18688dd11d609bc2e18cef0d7e1492137c56b0b2e14a495c4079803e04d45e7801f0276076409a878d065a07e409a8ce711aa3f0c01a813500f21c2c39e88e70b86164c6608d09067a23ac0cc81a319d233bc13d826f0d66048c95688ec865b04ec00f81d9026a1e340fc821f11a90b8e17182e511b23dc4475426f8716135c26a8d4e8367002c7b641438cb624f209ec135186104ee09a8c31026a007c5e781f9026a00d403c8707101a1c2c39e81cb1bde002c6e581a30a523d6410c929e826b059409a8caf026a30a409a801f178e04d409d8b9707be007c2b5813d03b2050c2e181b303da09bc65a8a0b003220140e68ccb1e8e189c314881c84df07b42bb802b07960fa43cb8e8d0ffa03dc1378cad08c232ac0e6880511be2cc42c4426f8412041c68541b39cda3a3473e8cba828732ac09fc1cd11cd04f61ef8577005615ac2e38add027e07b48658b071eb219e4333813d0a6a3fcc0d98eab0832008c00c837b081e0e3c19c9174827f0f7c2b585c715ba15dc0158e6d1d1a1e5c09e8b970aee00ac6418cb51ef62d0c64b8143197504d600f813502ca04fc5e641e18682137c735413f826a007c09f8bb683670f7c2b58fb31f0214dc755413d8db6171c2b5813c827f04d400f813f03b211fa09fc035027604d42bb802b003e171c36d813f17fa4f845e9413f87be15ac56e813d9416118c1968389004645b429b853503c2199c3ef4135826a06cc09e4135826a04ec0d98b0f0aee00ac1378c3b027e2d0a0a1c4210a6e14d40a18eab00323eca137c4a1172e108429b85351d563ecc00c814302b2384c40181471c7d04d60d9813b003e04d40ec8763100a282c61a4135806215dc01585c70db6072c5cb8c35185a30941968389033207dc1678529045604d40d341b3836604ec0b2826f079610345858cbe881b0f2c01886db06ba3cb2137c1b30276007c0b2826f03b2072c4028a0b19bd09be0d9813b02ca15ac36d835d1cda1c2c383874b101a337c79a8def001633341378c888367009c09d81b3003e07640e58805141607e40e58e6d081a3a342948797084239ec67e41b38366009e1e58031004d06ce2bb802b0b8e06cc1968529039607e4206cf8b1f1d0e261968a0b00460f7c2b58add202e16ec34e85430a6e0782196ca0b004a008c1ef856b15ba165c33c86672756078623185fb084e106420741b38db6334c1078b97173104ee09d8cb302764144614413b803e113c5e8813b1cb604ec227801f03c2072c0ec8cc30366239c2e184f119ed078601a856b071233c479a84f3191a13c46508cf7070e07841968cd0871315ac2e38cf1081a0e2467b440d83c208ac206447f97923eb40e48e8d11ce1e5c2e18e7b17b10f0e0a083c2889f414409d440d83f200d403c870b0e963ce41d787f48787042422c8c4e827704ec619438b8a26238209dc01f02760e2c0e581d911ce170c61d84eb07de04fe3cc880d26cd04ee1c5813b186a3f0c50a8c2482770e2c1f687970e6e134c25080310b8e15ac0e5813b00160f0c6e6813f18750f0e23f8c2c8717007c5db413f8c4e4f442868aec82773c446f7401f827e04ec1e1844f003e04ec2068b49071630c200fc13f0276007c1e1c071171e3eca09ad0d70e69007e00f840d027e2dcc09d8b97026a149c6834135803e10346a08b73027e04ec5cb8b8f0a4e23fc09a8fb31072333a09dc13f02761ec42bf413b8a3e103409d8b490a4d04ee09f918f00960e8c3f5840307be2d842a391cb003e0f0c09d85b91c16130400a88011f9916e67a0813e8a3f04fc1ef856b00e6012c98a851f078910362068577005604fc2bfc071007215fc1ef83a316c229ba2bfc56b00e23c3c84a804b231e0e8c20288170fd5147e8e583a316c23fd2206c5770056149c2bf813f081a2e5c00f851f192e320464d918f239600d408384110a5205aa2bfc40d0aee00ac09f8c290746149c5c788ff185a3ecc1408876871704fc5cb801f1416149c086838a8a3f007c09f840d0aee00ac293810d172e2e3c7d983a3026a20fa206c5770056149c09f840d0aee00ac00f83df0ad600ec1d191af16c20f0c09d880114dd1036206813f003e143c91883a3111a147a206c57700561034293c13f07be012c8c791cb074614d43f5854716c21f243348f410983377c753440d889e007c09f840d0aee00ac1ef856b00760e8c8d78b6114de30f409d8800881b15dc01583df0ad62c448e583a3081a1304542451f87be15ac8c791cb20fa0f12227c13f00963ca2206ca0123950f9e087914083e3458c464413f82ca336c0b28caf003e0bb40f8813f02ca32fc27981c903de0fbc3cb879d1d1a1d5c7d68d05185e4db46724243807638920f8c16519b605946578165003e0bb409f8cbf199a0724732413f803e059484a813f03e21b6c10c82431ad231bc6928d491b3a00d408484e908b243cc3288b06848730bc65781f9006a01e43848e8d1be21e5c6448cdd215a) (ReplayFast.packedGroup 6 0xa046cd4475a3960c1c8c744618a6e165a02ac03100a90cae1958d6718d9113e1a3843f846207cc2f9875088430d0c32d87ac881f494c70c9328881b191435186470789102e08987fc88130824083807d0e161d2c6fc439384620e4a1cfd1f908b634ba02ac28103ee116c37782cf02063b2c39180550e3d0e4e2b4839322b90e560fe830a87271f6c2d543918f6e37cc30a42a392c20a8a1c7cf3d0f89024e09180928717048c0784389892e062c24e43638a7e2a321b0c91912b20b9c48742b1935600a470b864e82d305a41588e0285df256449282ef121d0ce64a289570d6a256a0cdd25703350cde1dc939e865b0f445bb432b85c2187a12ec25d06c109e623182788653188c3e4431b943a007a18bc3c91d6106fe71481be860f0dc44be42f78c7244aa171c5e50bde1a0a15cc2ed1a91057e6c08c6102be360a15bc939056e2ab489942b795862b043578abe855713dc62884db18a5021e5d08086854729a44c2428da5aa327a13dcc790d724704360895e84db0afc37041e1924a2464172895883bf1fec66741b992b2255c35e89248357102c014419b8fce3a8c701419191222274222882e827b01e409e4165919a1ac4463413f8c46481209eccd90d7224aa09dc98914f610fc5384087837a09042de4079915e244c17282ef1209013e19d83370b79008634b85030dcd007e010816519b601e402780711f66119c2b591df003e0874099867d08c2021c16f8095810e0a441948e110631021e18b83150572384200fc0211962013c2b591df0042333c09d804f0ad601e404a801f00e23ecc8ef90570042333c043802100f2013c04a81f7003e1e340ec80711f661194233812f139a0b3c0d5413b8206322a043cccf0f1a076404388db0ce60b8c4208e5511b9025612680510371013e09f8021196201e40388fb3009e415c00f813b00421e340ec8ccf012a322a043c6631629013e00f813b03b200845a48079010601c47d9847108de09ec2e1813c804300840b28caf00f2013c1b28021003e05945e6801f02ca01e40278021010e07640e5815713d5021e0388a0b208e021c1768bcd19be3f2c644402180f2013c1b2801f03222f1c03c804f003e15dc01581b90322076465581cd0041064603c804f06ca01e4027801f032215dc01581b903b201c4505856b23be15dc01581b903be07247d9905704da080c47385c3051a066c0f08a3d17f10a365f18c21059e28f41a08367144109b66698bdf147a42f45f741df98222f7451e90bd17d9064603c804f06ca007c03c85770056013c0dc81d90396008603c80711f6615ac02791df0aee00ac0dc905707be0a8c2328467141600f47f983810842106c246864309163aac15585970a86447c01090b11b7a12fc21781df03220a541b185c0837301c47d983df141615ac2e3821b160e2b748658f7f0a864e7a027c13f009d05a63268ec4809f007c0b4804f178d05a603c8083009e05a4659419b867e1384735416980f2086c00f81d903da013c28c924b039a1e743ab81690b86239a0b4ccab195a32ec0e68f22827f4a5c03c404f80f24a5c02740b3818e3542027c04f003e05945e6804f02ca337403c8165009e02cc7e1807116c615dc015813f007a33342b583e1078a11ac5a28cbf1fe6071c101896d14ee339459690b6827f15ac03883e1078a2d8c2e3821b15ba05a2059c04f00f2007c0b28ccd0166337404181d90336164409f8cbe833729dc2088a1719bd02ce03c821b1eb22c1c3048165009e333414581f7050223c204ac2cf11b5013e03c8095009e04ec00f8fc300e20f7c2bb802b0ad60a8c5428bd100e200f444c81ed03b22f2c05981c911ce25b42e18bd88167303c0e98bdc812b007c09d81d9009e2f240e488e70b86306428688e080b71f9c7518ec4809f01e40388fb302760c1c027846b07be15dc015801f0ad60a8c01e8a8514de42dc0ec8a7711320bdc20e93910c0a06e4620819b039631042e1859303da058c0388fb320ae11ac01883df0ad615dc136832b0482016c26385c101660e4c04a89aa80b707b40b183df0b620e7c01f805b0dfe20343ab879907de4a0412c88db11d60adc47441b987be0e441c784bd081606e42e0426d894200c40388fb307be15ac2bb84cf096612c425783ef0c2e1e5c3cc8737101a016c02f800b007e010402181a3073e09b413782b30b6639ac18d828d096e05245028a09056e281a195c1550d42131a155c36711b623ac46e88e10d7e0b9466c41698cda0cb202ac73d1d9a0152027c01f027601e402785c303960c1c0388fb303b205a4026850d065611d421785e301be0aaa195c5e708121014155c629136105a603c8307007a013c0388fb306720aaa027c01f00f204ec183803d0ad601c47d983df103214dc0ec832b009e05a41c987bb1ac90cae1ef82ab0c8e18fc2db81bd0b7a3fa4120839505220cac3f5862f06e21b842868fed1996071c4d84339a59e25da155c3df05550cb62cc8e2324150c1e00f813b060e07642e1807900e23ecc238846f010604f62c88a77114a143420e861302790c1e03c8577005609ee1ef856b15ba01c45ed8fb284df0a0465e413d921223840cf894282773dac03c4135867618f203cc079026a32c203cc13502ca336c09e8079026a007c09d86db0cfa1e340ec88051f6609ec1028b9104dd09ee36d83df0ad6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea43c484eb0b56360c6c4845321323b6428f45aba25a16aa2d9ca191d1a41622d5c99b1b29149600f80e30a4a0ea43c48f991b491496071801f07960ea426c83eb0f2e17cc97b8da8894b0034252852519962cd45c880330a1219cc0eb859b0916476c66781ed0822345c057808d1ab20a048b54525801a12942928db7174a2e9c284867303ae122c8ed8ccf082240fc0578d311ede023429485331aed1496006801f08ea12940068cdb0a4a0f4c293cfab0f061f649094525803e36e45d68bab0a1219cc0eb848b23b6333c208903f015e34cc7b7808d0a5214cc6bc44a5801a00ec00f83a903ba12946da89531b3d129697b8ce6875300ec1d1918f2396012c29b9379083907768948ed50a9105c601a8f7c808f07cc293400d801a011c663400d801a00f4053804702e207746608c991ffa42f464241dd814e135429240a7801a011c0538a3d1985029e0b88047001a029c0ee83a907db466c65543a9817a0fb43cb8173100d0776053815f81c632fa053c0a7181a28f478e8d8b01ee04848428d1703ba1eba053c0c31b164f7c18780bd197a345c6c0836d079e48ca006c0470a4a00340538c4702be2eec0668e8482bf038c1d48c60814f00340b88525008e029c98c84d9079616ac5f640a782e2149400683a907961c62006c52502e20f2c25280471996057c2d984d9014e31941f284530f2e00348248bba801b0f2c006900c8b67057c2528047199616dc0af852502e2011c1e591bd181e13642d5c02d16d1057e0238ccb094a057c292455981c631820afc1d702bd147e08d8ee282bf147c0af452f96a2355a0afc0e31b0610540af4525808e3302270d2f71b1512f61dc8350894b011c65e81ff11ed058609885090cee0d640c980ad0dca0cec0b044a3821a3efa21bcbc5028e2f0a1c5c2231b8a0c52169c3cf0f0d0a6e14e829b0f51078663a8b0b1add011e16981e1008e0d860718ce08663038c6d342d3817a07840ec90ab11cd0786023817106620b4c0f083610c36030c17690cf0f3e1ccc07184e124ba33321b0c04709aa44240f04331817a0b4e0f083f105a50c0e2988cb285b314c45e342d383c2011c0b8910903b236bc287889b147e38ac9e342b9a4da47d487c422f839214c49d241e182e2011c117851f03c20a360718c2e845f011c0b881e103b214bc47341e187961d920ebc50902620d6415c82d91e2d011e0238cea82b707347af92828277073425e40a786b20ae433b8131057e47da023c04703b21e344734047808e4efc11781e11e91011e0ad8171008e3c7418780c3025a333c09d828d14ee037c70081d70b56108c6ce80a720563492146cccf0a52381c0eb85ab0846367405383311a49075e6678aeb0cc235d40e482811476446454a41b7807635949c8816682774614216858914ed011e0db8171045e078409d804703ae0a3215cc5090cee398a0ebc06303ae0b243de8d690a62490a0ebc22f044629b44c4843914e1011e01d842d0866211c2f38295054a011c291862f03ae291209dc1b702e21624216813b00c60ae209dc1710b1210b409d82b9845e0a361118a1114e207242d5413b845e382409d41e9884626cc574844515ad06de0b8803b036e46141bd414f829e0b4c1c541e1844621920adc15b03c22fc40e681d901ae032c4bc41e18ece056e0ad80bda31e472c05e8306836f16cc55b415b836e00f40b8815b230a3c7404181e9127e125424881331ffa251466784a50946234c4ad8dc506760d8418181e082b700f453b8f1d03d23ff40998ccf02b6249419f82b9084616e449f415b9c8a056c14688d283d3143c0f48944836f06dc06b88b70192032c5f841b7836e0ea61d1888b231e149418341e989ba13446a641b7875205c40db81e9230a10dc6268c6f0846032455b89b306e245a40318ae715d2156451d4437a30a083420887bd057213743f48033021a032438187070e12373c76687311ffe02848a0925d1a4a02240a0868883d300ec1c0893b0b7224fc21c8437116e07a44ab45b9885a16262f393a6856b41947d541b782e206dc28791850b12134415a930918dd0ad68c2858909a21044287820d15c216e421182b8836f05c428781b709a2105456d41b78a1e353415a84dd01924c1c4dd40698eb606dc03445bd89223c722ddc10f21bd16e622986988b6f142409883590cee02b40cb86e905970b2c06d45b38846336a2d5c4231ad1162628782b482d704640b54527a62e339a09dc22302750ad66a68d9d09ba4c22117c207041a31620b8ccc502e2149a116c25500be0316117822d018a0ad22bfcf5f0fe105c667481710afe4f7c18780c301c64efc6d28d2701363b022bfcce919f214641d1888f1e9114660718c7316a235b20b8ccf919d205c428c452783b215fc47344d78a363cc20b8c52709ae149c0ec857f09e600f41f7879d0eae3a7c51f8cd30a1e430c09981ed04b2035c0b8457f9aba072460245278a3e038c66f451999d2146465193ad17a5146628c8ce88a4b00ec02583a31e82227c3f545198a32147e1d189328a33038c176913718e5144e39f81a489ef037c19444eb81c6361226bcbf301ae032c45b44d58a1e36bc4a244c7814a13067ef8480897f011408b833f0fae3db225ec2551eba1d5225bcec90fe112ce26589ce896314c40e48035264112be81f91fe891743fc8ff447f9ae2) (ReplayFast.packedGroup 6 0x4aa47848cb0854b007c6d984b11aed04fe894854f0a460e041528f42817b0ea42ed409b817a026c65f89370137026c09f809b05620ea42ed800c860f0e8c025839d0a72463a158c09b02f3007c408413f8746222c8c78307231e106420d8b8f009600ec00680d507be09f471e813f0a1216b42a185b1201617ec01180250cca193c15891830dc5026e0bc8481013605e423c80c30726338c6178033064911e60bc84790903038c6664479813605e41c98cdd19c642641e687971d823a34644915f061e30ba1c9c0e302f109e60718cdd09ca09e20bccccf013633b466d81d70ab9026e0bc83930136030c146409b8726007c04d8479061e13ac2408cd11d82321a275ccf31d823242240c08303da3c7407b830f00761174646808d08ba32cc181803703920a041cf8533203e1cec3cb871516ea0f9223cc179051a0e4a22ec66109ca05221c9c1790726030c6184393803e33ac6678179003e026c1058ce718620c3c8118c8a82f3007c04d81f302f2038c31b8ccc82f3003413e839302f10e7e2988ba28727007c6758ccf003e07cc04d81190a1201ec38584cb19b60db44e7865123b62a0c645911119d105e66738ccf03e6047c03d87091be205e400f8cea86df0f2c96643618806125a1a9c2810232027a192c20922b50ace265872485071a341c9427d8bbe007c2ee427981c60fbc6178d4319c508d66178ce3195e0f34585400d807600343568618829335f439483b522720f920a2c65720d61c246f8811b1b8502de32b865919a100ae08d86571d12344c38483b52561003600680b727be02f418780c301c608fa014c0e319b9003605b8029003e00346658c3b1a060f345858cba801b02dc014801f028a11d42ac80b7001a00a400f8577005611d40a280e31b12419c3cb8e8d20a2360c8f4859b197a07b476941458052007c23a80b701c630bc05b8029003e038c00685770056034483387971d1a00cc83d87e900ee07b410480af0b3605246cb40d181c6338a014c235198e08d405b800d19962cd40718279162e318402583dd00760e8c71e8145225e223c01480d1203247544454279966a332c0af804b07ba04fc0a29335199108d605b800d04f22ea461b83611a020f740258e3d0a7604fc0a28cff006608d213cc0b7001a09e414683dd074638f4318888a84f302dc071827d04f2339213ec00d016e08cc13cc3a30fda1c2c2658ddb0a52222a11ac3cd121508ce071803320a2337450d809b171502de66080b7046600e48908ccf061e007c06180bd11fe13ac0eb82350aba367211ac55d094a34920d5c399225e06aa119c0b70186339c67593df199e3c7407b830f0cc208cc53b85291916116420a84810f66132c9364233999e198407b8411191611640469385090102de6608c31016e003411a823323d24aaa11ac0b7001a08cc67791e9199e13f4817867323b6322c019908b011a00cc208870b0e0e1d2c76680a5050237e400f8d78846702dc1d4801f19da336c0eb80330a7e242a0ebc3d119b502de05b8cc082930d6428180c0828b140c1d181450a8e374413c8792816f02dc61841458d2e012c28183a3253a1fac2a389b508560d4a05bccef19d6075c0068145016e339c6768a1b199e0464106807b0e16132c9d98fe6816f0f746768233023602da060c1510246064a05bcccf06b22d1c5a5820d0a0612840b1807b0e161c0c38387090996373c76690a11fce194432e86530dd208d464584590066105404680b7060a429405280a1064a0acc21e80c102920dbc39387590ee214b4141423588ee048c8438c6b08f108ce106811f00f61c246f88179882a24420a2c14502f2333c50d8ce682f3339c08c8503168e2d2c66d8ced041a01ec38587030e0e132c3ec875d1d9a42847f386510caa197c29491db1916117486684110066023405280a11abe14ac13e80c1046608d20a2c14502360e7c106807b02f233b21cfc123048a33b46fd89d6828b333c08f820d028a01ea0ebcceb001a075c1cf83591e2a19dc673439f841a36ac667839f19ce322c3bc81411da61c2c381874b1b9e4be21cfcdab015d075e0068ceb073e075a269c07b1d521c221cfc3591e2a19441068dab1916042403d84b30e15075e6678dab041a322c22c8954828b051467641798e06336c3108c8a828b1c2c265936f19d5003605e839f001a075c01c8df703da3ed409680f701860c3c00f878909a632f40a28d5b1b22365468c845b2601051665e851f028a2b946c2414582f2051228fc1d31a39134e006801f0f120e7c0eb8fb5025a030c47f84d301c6365c5118d6a89a700e47da812d11fe37dc0f680f7061e134c28f80e31ac61d2468f451f8aba1494293801310f20a0468744d39f6a04b407b830f0a3e334c22984d31245149e2b4823124d63c7c6b68d0f001e34e2292c45908a6349a28fc0e303a634aa1cfc00d03ae3ed409680f701860c3c00f8ccf073e02f428f439f9b1e36346ac8d171bfe0e7c88e451f801a007c3c481d71f6a04b466780391bee07b447f84eb0aba4ebc6b444eb944635e2252c08d01d5075e006801f08ea075a245c48b12f62af20ebc1d7051a075c006801f08ea31ec00f8c7d07a6318c2938c6e83af00342bb84a5005613ac28f8ccb03ae087c2cd451f803e11d400f87891612038c2bb802b1b5a00cc527859a89d71294006801f0a4a)) (q (ReplayFast.packedGroup 6 0xc720e7c03d1cde329c01e8e6f1eee1594181404180e212841ee81e708c60f140208392834b246c1f74041807a3ddc0208cb919ae0a040e5853104223b1c6ee81a48083158c01e8f770081010e108936880830f34833879d0fb24a443cf87330f321e3c406879509e6033402f8e71007e010c0208fe30396073c3488cad1656169c2d4921b064e0d0c31d439380e20f7423183c50ac600f47bb8e6f0607325c64d828104224da429881cb0a25079e04181ed19ea419c3cb817306063f9a013c02703ce0e4a1cacb51195d079e1f1801f03ce0e5489b8ca4872b08045a88e6d1d1a1e5c1f784f3192d079e1ca83e3003e032c0f38cb6872b00b41ca8b51170632d21cacb51005a159c1008eff1c423a34328879704ea39ec65d4393804e0e4c1f1801f186d0e4e8cd8c2886b3072c1078f8e86af46647aa8784866b3cf4846432588460cd2185c0e318e90aae10c867d0262306a14bc6730ba21424245426da296428a11dd1492145079e0fc8f792145009e01380a704da079c11d8297197207e40e58f88852f00b41e6829705560c2a191c0af10010aae15591e9079a07e47dc8c96855707f41c94297879a4bfc0fc8cb6847733d41e681d325fd079e1368e6716b62d5c01680cb04023bfc409870b0e0e002c02180410e9620340f390811d8e0c8c0e7823a84db30e4614816f819605e2059c15105f9009e059828d01c6337c0138cae8167029c02880b3093e00b40b7870519f505be016836f16fd057e8228324816705bc0af80b3186e0dbc7dc8ca482bf02cc6798c3707c6112496f8b330d52175c67f8cf922263402059c0b306de0f8c136829701ee3bcc0af84cf055637341ab85d1258e0efc57c42978cfa086430e8515052d09b633e821906de0d5409893a9241a4304136802d052e133c8718289015d0a5e1f68b6c85133d4c16a841b08320a2414b8ff3263d09b6098867d02be133c22e8b410935074e0fc8cb2816730cc10c836f07c60fa43cb8e8d0ffa03dc0e9850f1b5e13542e88633129633dc06b88b501661a340868d5283a708641f18355065609b445281d286573d9431986750629074e1aa826d06b105be0b78c3719aa00b41b7839482df127c0e9832b005a0dbc1f184df0962133c33985d102de3dbc57a903f1e41137e016836f13250cae016836f07c60cac25884cf0ce617440b78af5265e3da2258c3951a410cae016836f21c60fac3cb8e8d1cda0cac08c839283a7127c1b7802d03a60c2a24fc15f09b230d222ecb1d09be2c82224c36f07d21e5c746832487db126c24f83b916820dc45b0435987c614346598cf519e233dc0e586270d1a2bbc51b8a42864b02bc3fe41d383fa33420afc32507dd029e0e98bc9014e074c0af40038006002482940a783a60f8c1ac80a6876f0f8c1acc01f07da331a053c1d3014e228464c40a783a60d646648449014e285464240a7998e332423b83e3010607b41db8eb90bb6029a224c359007a448404181ed1956066401881cb20ce1e5c39b826f03450ede09091af16f6192c2ba851d0ec10d668288c2a8027042422c80128567038c5e640e786da11642b283b70e422ebc3e9877d0a7e40d47d185a70012107c34580e683a70d640e941e185661eca009c56903fa0b3c009937083a707840e984b083ff14c422441d397ae074c2728bc503fe2f2c4538bc31cee2e320ffc4eb022e07fc22e41d3a77a4f7c5e581d3178513ae1f1801f17a912c68288bb683c312c499e84b11ed6078404181ed079a13941f583cd0f2e3a642758b8d17bd13ae3cb81730f2a49247288be483c312c47b583cd277a13941f5879717962f540f08bc48057080401544e19b9a43b429b8fa084db086433a85d104da0c62258c91d176d05a6762864b02d112062408cb487270f341c98cac890303340bc447995ee38d20ebcd6f19aa075c694439383f24bfa18bcc5701064ef49ef81ed062e343a1c5c8a105d90d669dd905124960c963cc880d1d8e072c6144317a046358a158d19b195d0a9690f8fdf1f8d09f6649801f192109e6671801f19c108d6652801f194d08ce0888f832351078674c81731481075e22c8569265207dc3a580130ebd05e68339031214502f674687972131026e0988463102a13f41f08e6122a9011e0f69316801b026c9ef800d04fa011c05e8179054a0a320bcc179075220420bcc09b27be02f41468046817b011c04d800d04fa02f42ed817903ae47a463f82a5006602bc3c480e31b0a136487141d7801a05e405e85db008e0ea407190511b0505e6006827d013602f402393df01c605e4152823482f3003405e85db0752011c05e809b27be09e205ec01f102202f402380e30a5e361a05ec04701c6007c04d800d04fa02f41198ce0817b038c9ef831703c2146426c80e30da232ba023c04701364f7c618404783ae003413e809b008e3604152817901790a965c7835082f3075c02381791b01011e006827d0136075c152800d008e176c0eb83a919b5011e0eb800d04fa026c02382a586a22e3c66d41d781364f7c6188cc1056233b41c181d705490ac6158800d04fa026c0238a1b19d10ac666083cf054a0ac404d800d04fa0d649ef801f008e04c433b85090716088c37182bf06310ac604d800d04fa2ccc1e784e10136003413e8b33008e0a9665885ed19d9011e006827d008e0a946d5801f19d6) (ReplayFast.packedGroup 6 0x247463a830f27be075a0bcc3cd01c602ac04282ed000605e403a830f01064f7c18b81ed1f9e4c1464482cf199905e607180ab01d3247461740858156038c67180e301563384071808509da02ac3fc85650f2e05cc65f8179195d021604280ab01a1021605580850106085c1e684ed01c60fac3cb8e9902e633845208ccc810b02ac0718ce1010a30ba055c4750005029e14980aa810b080473a407f8746012c1ee8399084e1d3c9dc8d648007082c042828901d2082c0d983af000601fc0e7820d010a029c05782d9110d03a6074808509e62f12105c70d0006073c3f6807e839f02145db807f000643540d9c0e9010a06ca074c08500fe000c16c80e8836713945e8416d83922f1a074d23507dd031627984e519410216042800300fe15dc1114085810a24a4001824d00fe15dc6cc89290006073412681d9007a3c747fe80f701ae233c0e74085800602140e6807f01d2334410580c50f2e1e743cc81730e8a1d5c40689cf04b20b9484080052029031603f800302da0214074856719a2082c06281cd07d242b473d83ab075a33c467b8dab191a396476382cf05f503a60628163010a00f4001807f249613943cb8e9902e60ae459d8b3f03ea06ca062c085000603149d68ca0818b000c9d680c4810b00f417080e9025a02140f6816300fe466c5978cb3165606ce00181cd00fe13949258e6b0f2e1e743cc8a4b0eae203411640c580fe000c0fa803d039a13949258e6b0f2e1e743cc8e9902e6292c3ab880d0572095402f8b6f16e203120d3c02f1da2017a0bcc20726d105be12681d91b7505b603f857700060f8c12685db02f1033e0d981a680ff033c0b7807f01c605bc0678bff0006033c0b781c907c6007c0b68c1682df05bc07180cf19c105be00180e3019e0f8c00f830305620c5401e937d1ae200bc6cd847f038e080c0b743158006038c06782f08607038c06783e3003e0c0c6d482b107c6007c1c580e327be105c6cd43038562033c00180e306060d6c6b54303807a038c1ad91a5023a03dc9a98d628563033c15883e303490bc61ad8cae8563000c06780e315120d6c62b40cf819e2f5406783e3003e2f5c1f1801f000609341228bc7046207241584235839205b20f7c08d0a6505b60cc81ef0e85033e0b68235019e434c00142eb80e21c7211ac0cf00060bac679416d819e000c5828c36819f000c1f1801f02da033c12681cd048a43741588a3d04690ac6001824d04a3076446b4235846208d20b6c3e300060934067801f039a0764473816d000609341f185dd131604c45998a1b0a124454056819316f2065a0b6c21f11aa05b42a84157846233d2067c0cf000609340ec81cd07c601c400f8f1d0106055c47388df01ee29dc2ee858708220944272924b11c21e5c36c8e9911ca11f41c6934a84a30ac467a40cf80060f8c067801f039a0dbc23d40cf819e03a600181cd049a07644c540cf82c60f8c001824d003e09140e681d911ae05e42ee850311c20bc488a88dd04a203a40e68c331852033c61c42f1849a087c46a84e513f5088e126862d044607347b042eb839a13948cb42b3a5e6068a0bcc24d039a076447340cf984e239c92584e502f21e5c47080cf1d32140c36e86d50db21b3461a88dd11d623a44768625088a0bc419040e99cda3a343cb92ff07de139407442b186b632ca14bc01f043209da0b0c5cb02c10a261e58bd2847710dc5e941ad89763c52074c3cd19e9000e0018bc900060edc074416f8332462c76340e9999205bc65540438262474a001c00300860aca053c12509fa054432081ad102901fe0718c148087000c05383e300fe2f44021801f17aa03a401e8f77008228f406b8bcb04fa2f1a074c03d1eee28f45f580e917dd010e03f80a700062f44021823b007a3ddc0208a3d01ae0a2413e933e851300f47bb8bca84fb0a049aa4043847600f47bb804318263024074c53101d1010e2b284f30ff21e5c0b98bcb00862f1a11dc03d1eee28f45fb8beb17de2fd41088e9c81d31e8439f8f4480ff000c03f8bb707c6007c5ea8b51178d01fe02880a700062f4403f823b176d01fe03f8bb717ae2bfc5e380e917a6136485682970f2e1e745ec8e8d0f4e189c34687b70d8a1b0c5e5833d0ca204c410c82ab0656483418a91a3051202bc50140e995fe13f48f48bfd01d246bc136d03f20a908ee5eb91ed178901fe5ea8bb7266a2f5a013c2151da5000e001802707c6168403f81a581c609e203fc0e30561009e0018027014e00f403f81a5147a035c7fe803d147a0f8c00f80cb1eee33542d08071047609f411a82cf09e642f44ca8cf909f62e246808627132d06961f1801f19e501fe01e807f23363ff401e8f77147a16840d2423ba0ae495c78741a5995a325c5978b2b190613cc0d2407fa33632ca020c28b08361842001c027014e000c0148a3d0d29000e01380a70006117c01e8e6f1eee010403f938701ee073c066826d09e608ea136ccd71972324c87290a2847708ec6568c83011a0fbc3cb87990f3e1c443a2880d0e66312c738817f059e0bac3ba41e7976a1c5c3a59328839f326c64b8c81005e032c140808d224e428a020cca5019609b465b4003807a01041b781e71eee073c181836f1972335c0e582110502043c00184b921a10c0e01e848120ce1e5c38881730aca3ddc0668003217a05e46568c830f16))) (q (q (ReplayFast.packedGroup 6 0xe8e6148c37176e03341d5816307450eae5db9061185d0e8e1d08fc4873b17548e343958742440a07ac64901e90176018805c87272adc1f98ab2871b0f442f6422d8512012c0b185a1010a30bc2d083830a7e08b21c5c4f912910dbe2de8d6484670d6c17641df84661312001c00303bd0dae001878c86bb000c6004331800637ea195c00325510c9e00192aa8643000c667431d80062d2a18bc00316990c560018db68617000c64543078006368a181c00319d90bee0018ce885db000c65842db80062d1a15dc00319b50ae60018bce852f000c675428d800633ba09dc0031981012e09d804b194109ae2d08264809704ec146804b186616841358cdd05622f42025c28d052e04ec2d0804b057214fc66e42b99d860e9c8948930852f0a342d081ab02760a342d08c710a7e00ec1d381dd126104ee146813b052d04f6351813c852f0a5c1218c2681770f5c038894d007a3a541d090f70c1e44bc20c80bb085e09e462d8896852f0a5c64e82b117890a5e6138fb521ea181c24882b8810b44ac8c791cb23aa146c042929c827728f4146829705760b6c6158bb7039a032c1eb850707420fdc09d85cf03b230ec4ba8627146a28c209dc3d70a0e0e841fb85a11d2a2edc06585d9027630dc6158bb7039a076461489750a6236f42c48a2a827730ac50d8551046204ea16dcbb7056230ba15dc28d23ae141c15cc60726e60e9c8c2892f125a10f421d88b122d224d214bc28d052e2edc1588ad9185d0ac60229388852f0a348eb85a11d8600ec1d39129253624c45c4853f126a189c63b428d848e0a34149c003193d0a3651e8289800630c213cc3dd111109ae8c980d504c906ae9bb8ae2809701c41eb803900960e9418781aa84cf09ac23c826684eb17547524265929a3a5401e90f7049f4e4427b42478006339a121c3d7007a4f6478e423f8c920b6c7454233848e130a02ec62700b908b69b981d7084630d2111c42303af181c1d38ec3230a2ad20dbc3a7036d01760e5853100ba3f6c2b041cfa41a0afc49341a58072446a071c1170de9000600580010e6e08ba062c627089a12a436240ab882a4c8a053c28108b20234263402989fa410a001c0e3000600a42d083e3015609e2001c0ab07c6000c053800d05da13cc07183ef0f2e05cc3d08cae814f029c1f180290b4202ac0d240218b960d5413a8021018a19c451940a780060f8c014801f03ae029a015c4150055029e05380e3072902ae00180ab0051029e01480a7000602ae1ef8e3d0a860f8c00f9348814f0f8c014801f01564cf4053830a818b05ac1aa82750a061a02053c00307c600a400f81d701564cf40538e41046630ba055c1cf014e088c001808307c600a400f8c6705da02ac66a83310826000c0418c6707c600a400f80c5196d05263d386c6818b00a41f180030b4209e41e48fb501ee03143cb83e4818b1c4437a40ab8006020c63383e30052007c0628413029232b40558ccc82931984001808303da3ed407b8148818b337465980c5045908ce614822d87924c6a111c00307c600a400f81d70519082e20a8281019208ca0e7c3e30052007c00181cf03af0f7c71e85432691073e0718003051a029c187823e82d7172c1af86970a063432053c3e30052007c0018811000600ec0538f770519029e00183e30052007c05382ed01c630bc7da8083201203dc0f68caf19c213cc6668c892636159c3d082cf075a4f02055c3c926363352053c003005202c4071800301860f8c00f8c7518ae31a410885310502029c63984d9215a02ac3cb81cf18ed029e00180c318ae31a414083e3003e31d4108816b014e089c2e58a5a839f05cc2c0416b89fa089c14081f714ad02ae2e58509152d00a6055802881231edc3838ecd0e061dec385873d02320a04107803502d60244052855524fd06ce3398509092d03462e88f6e80530344071802882f3433481f859c820702340818bb081633e7c145841b2199025605792e8805300a40bc80ab012a02c41f18003001a0bb427983e3000600340e740b1800600ec9be83e30006003417683cd1f72315c11a8c60814f13c463b409582f200a405580b1014e0f8c33e821903660bb40988355241a025470882bb05260a5a0d9c3cd0006425412740a7814e02c6001909522ae0d7474687e9185d029e00190cd0832106c33e82190b3a15bc2b692d0810b0e8c01d8085014e1ddc05882930a960c1a053c04b073a0e647b183bd014d05e60558ce1015605e4176802903662fa465741b38006030c61741798156338405591ed185e020c0f6934101d314c46574085a25e40741b540298156021401440bda65246b47a2408581560f8c0428577034a02ac042817907c6000c00680e901c63dac6668c2f195e047c05e931281d342640d987971d1a3a243ce87d9023602ac042817901d20db41f18003001a08641aa83cd007615a40fc90210a7e16a411592bb04ca07746418a371976048c31389fc836702ac042817901d20f8c001800d1ed60d541e6912d21321e4420a8c350f32048c060850302a21e3c61d8f8d031d03a600183e3001a3dac0744179810a02ac0bc81b301c6104c0e7c2ed197e37ac66641b388260bb41e680e3266e000c61783ef04861e5c5518c8882f302ac17683cd266e02ac0428003212a0a32042c0ab01c6338c07180ab010a0bb400183cd02f2) (ReplayFast.packedGroup 6 0x9a400f850b0a020f6c1e483a10ad614841f182ff074e141c1c0813500360f940de9261272a390c0764269803e142c1ed83c90a020e842b5852107c60e9c2838269043218f40c7c2e324c1021e58986931dcd013e00f8a2507920f6c8398ea5276a01c42b5863f1c66388c02d851d07c6397c090830f0436006c04380ed026a013c0c7419183220fa4449844710590fa61f484411065021e365808685ff0bfc42283e4831f12d41f241358c7a04d41508291031d158651e8eae8abb468c6fe8a76880b10148c9451580723ed428a81892105063e06d818e83c3139c0f044d9859e1362260c459082a13040ed455b80e241ba053c415014d1516330841280b320346f88058899b0834057865709ce01ec3858709099637c478c8f2a842b032c02e40ef8a020f840398151120611bc8438b63099a1e4c077855b0036093c05a41c18b9a4ed20b5c11b082a4d3474440d3859e209a04dc661042a07bc6e38709076a37c4776406782d60084113406187c2118c27e8e61049a01447ee803b00ce0d54021813113b639fc20c80ad01a601846e88063004a026c96285450381156e1ed85070a8d06a60d48ad2896712cc3d94559a34637f488345558ace0804943426995ee09a22a8c42d15d106a67028e36813b14c40e581fb2725025e29880968133108c04c4097842600cc0cc8f0314921f2c39c878f0352027404b454780e6415429ccf950ae20eca299c4db1de906b632886610359143631389c2880b03544a683a11aca183c01e807107b6107412784050a1a0e5a297c6570af114b642684eb09862e4c2018fd68a5717348c4452781aa118c1f084f91cc201cc73f8773109a392c275812b1725110e2e683fc87d302fc208844303210d361a683e8804700740119254861b0f242b583e3061a165a292c03d07d615ac00f83db00e20f141e48add08c6148c53b90f715aa2a12291c40508c112262b5801f07b601c41e2848907990b163e0801e83cb15ac1e485970dca1b7c16281e48a3b352c1e24487878a121c233851d0b2d148658986930c79147e30383a71f26205c8da451d96261a9c19b829f0eb5118687784610839146e287914c8a3310443034515874a3cfa289c2290545143e37d872e8a1b16b49e4436786ce1fdc3bc44fb91a20fd446943d587b62ac41ea44f780e64f4a279c4f508f513c68c985ad077913b60f9815a89d713e42318bbd22a113961a386570f59137e0998fe5093913663138aa4898f14c40fd92b887ab0e9c1ed8dd3098e0f5226bce0f2009135620a811101924b84792900489931be439b92fc810301c401e80811bee085c09c84b109764c4453b44c78b921442262ce1b00f50b5629082d50ae912ee9c88ff6897349748e880e289630f646f344a98ba617e224fc4e901ae032423d448b819a13a4726425b8baa096a193c321064e431a240c377272231ac6df8ac6849f0e8487b824f06f911fe7cf828b0c2629da23ec3a1116111ee45b847991620fd445a445f87b225bc7e6445d8a7e27d20f0c1e10155112684a81b6888b3d3c79b4439825a424220bc415082d10c60e688d6885f10540ed8fdf0905105e9b7866115e1104e298803103961e02169c36d05a50fbe017903c877b0e841de4337877e0cda1f6c3d12425024e238809287d7400400f43e9835e405a1f2c94f003d0f8e6f4801e87bf34fc00f43cda50a007a1e5cdd5003d0f262e2801e8767106c21840f582a211bc07a436f8b9e4ed21b5c5cf25310d4e51484e719950c961eb83a121ee0df426b8aa8862b466420a80cb09a20c9207ad08701ea132202ccbb900b10c1e313855a8007000c3f7832085cb083c3db870b0e0e1cf47668b011426426c16e40a585020b7421c80a485bb00d41a942b5824a11a47d2814d02320a044f0862703c60c1c1d9831484fb17549da416780760e9c0b385eb00cd07be10a807c835f0f6c00f408f8252058c19081af03de043c140833f011e27620f7c129064216ec0d7c28b0c1a184c90e413d931a2604172897e817b03242dd408f811e0b0a05dc0bd0175039606b8b948177168409e80e5017606bc11a8bc9266632fa0d7c13d0b420bb45e38cab017603340e68caf00be1bdc8fd413d8b4204f401e816304fa07240d78fb5201202149b983a70c0e3b0c07b8133008210442948069056a33340f78c88856b14fc15a8a910502334a0d7c1c9007a0b749be8321067e080c0878281006e06bc12c42dd90220e3415d427d82c604ec7da9009010a4dcc07b8c85197e48f4662413d82c60bb47da9009010a4dcc07b8c83195e48f465a40e583b216841b582450662235a05ecf6b007a3ddc07280bd02c604f412180d700823ff413e80cd224633340f38c8884fb09f45e5413d81ca02f415c80cd052e00f47bb83210422072c298805f1fde1be2072c0bd196e2f1c2b282ed212632b4087803d0486020c7fe8caf03da320c19691fb247a0b3c345877d196a03948a840bd80723ddc7fe80bd0b4204f205ec29706160bb41908531017904f601c8df71ffa3ddc7da9373074e181c76180b106de125470283ff05ba17541308dfd027908b61168c32877b0f5c1cd8aa9002e43da1dbc53f04450ebe2e78eee875b13d48f743a38a0a4b9a116c289009608b41d18c29046a30aa1d1c3a318522edc9998c2f019a174c0b183a101ae26921d5c5d32325)) (q (ReplayFast.packedGroup 6 0x12623b8003003e0a5c010813b20ee0bb2015c4e9019200dc20a82a4804300ac14482ed03f2012414b801f000611d448080670642086418b867d02f244a429b802101920c0c15d853f130e299c0318a33258e0d7453c4067804203240248297003e0c0c0018475057614fc18b82ed007600ac144890105c2083c14088ff00ce0e04208903f16020344388828d0f460eb2033d12914b2164454d404980920bb2030c4770b42000a024c02100560a242b38531006a084c08688848057008484a829705da4cf419082110ace06642988f450e6a1cec6fa871503d6038c167824720120c2a010c02105d900a614b802b051900861498021051a00a414b801f068a01241aa82190cfa04c48f48633039d01260148297068a4254144801f06060c8401d80b108ea0d745c482bb031e0a0429f887b153a153c024813e80530a34014824700c20694015828880c30c84123865703fd00a614680c30512084c01483210cb2009c38584cb1e0100a6061828900760d54098806117120d7403389ff00520caa033c2fb007615dc4088b8906ba14c415d8af3084616242a8406181860a242bb828d00c20bec26d835d012d018603085d680430a4c0108091052e019c50d8b3302c201fa033c021064202c403340918ba203ca033c02101860a2428480270e0e3b34033830b024a41549778411166d019e01387071d9a1c2c39e85770076083c1408119006e02340818bfb014a0b747978a93082202fc0e190cd00ca16242254021806e091c1a2829700420c84108866100ce02441444067848e01d4001931700ce0bea010c345052e06941448213034a0a241238003262e008417d40f385260d7c1a2850901e619cc19086e50dd21f9c15f8078868b007c001433d8446440c2d08ae3198a16841db8cbe866314fc0eb42238662330c5e8833d0b4211d466e82471d860e9c30385a10a7e44a41a284ff044633c21a2ccf723461efa19ecbd1048e181c1d383ff07f217541ec8cf7234614cc678433583e6238c1f6433197a2091c12685a1048a08c447e431f99664094619427f84fe0f12169d0c505f906560cb84ab03290b462b583c90b2e0f7c1b88496855f02ec025427f909e09fc26140b98be211b413f80b9098509fe23693c4849f17d42ba896e810f01c402783db079215ac29287c3010e165a125c34114fd08ce8948362844304848478f9c838b0fcc20641b98432174c8f08e35024506c674a842707420934028824f002e10ac80d801907ae2d842e98fcd0902441a0b5c4f90a3d052e92d895b067a38b483c81b88247174c4b5408ba07e480a03fc35f026214249778f1714360d4433b819322d2119c82e86e2800701fc001933d0115029e20a80cb005e069a045c2470642022c14b866103fe0bb2048c11d277a0c2c05382ec811701fc7b58003848e0c0c144800302460a4c048829705da00cc20a84e901920a94170811b063a0b6c1098e8902d61c2c383874b1d9a1b3c051808b04fe48e4982823704721bc41684091848e0a2420a8123052613a4048803b000601fc18183a9057607740d8853f043229cc5358a670a2e0dc487641238512091c1818123052e2bec176412380fe024401d8003048e0a2408d8415060608641d482bb03ba14fc7d382fb02960924185812313a606c60fc82ec829708644808317099e139c14684e10ba219d495d92c708d647940da869b0495024600182e1051200cc123841500fe093415c80cb01220a4c06b84e9209e122c15292f711f222d43838709055e145c76687310d5a1b3c6ec808b06950246001824705120c0c048829702960c2c1768213262e3a2428a82fa8297088415c40918572000c1448247023601fc10c822106160bb409182b90196072c0fc8967066a272a001c30306420a240198247000642ec14b40038642091c20a82890006032c15c83a905760bb41e880908007091c144841505da0c847188faf0005028614082ec80ff091c181813b029610540e282930222032403f81b1052e0bb40fa80a083630714149803d027638940d8407f8296091c0e28293019213a420a8303061611640468233052e0a9490f87e3005e1eac17d82b90eba01fc15d42338296071401e813b23860a4c12381b1864206c417641c582760c0c0068233057106c627484b88297091c144813b063a0b6c1818415023600cc169829309d2032483d92f7214a0a9447c87030e0e1c2422a84571d9a1cc46f886cf02ee05fc241800f0012022c18f814b068a17fc39387590e821dc419885a3038a15040d842d3848e0a2408d8415001a0ae4065851c84ab116c16941a789d20a920cfc1cd034d02861188565006e457405087471bea1d4c76687c704aa028c0cf857a8a4711641b683d124d51476425907a8a2b1c2c5c3874b265902863888745200e0282067c1c70062203439c80ce89cb03e40a38962896b00341ed86ea888f0f842378e611f910fa61268051066e0f9610c83e2866f15ac56e8a00861b488c80242ff824e3ed2171c9ef076a14ba15ac4ef09c90a7e28a90f484d3173c28583f6837b07e498b418f824a11a415a8fa5171104d6019811b088903b61e5801f0a160f24280856b07b60f1419b850707421484076830d05c649842a6829f0c7903b62b583c9003e0f6c28385010a160f141d0852107c604d429180ec826b1694184818e81db) (ReplayFast.packedGroup 6 0x2ec2a28c9a81d703cc05d80eb01e211dc2b280ff01fa4f7c65e8bcb195a104c32b8cd90baa44148c98cd304aa333207fc687193103f605d86610aca020c0f6857d0176348c3e340f19786321464084391906151464340eb817611dc07985a101d62f0c6408b2327be321c9b787c70ef647ec1328c8881d703ac05d845901e62f149938c9d164e11dc13540eb811a02ec07980f127be03ac5e540f18176041422c84770b424c9c9ef8417167a099466640bb81fa01d402580bb01e2330a07ec075009602ec03a804b02c600f42bb85a1044632cc040832520c2337207dc3ed193903ce07980ff00020e9c3a785291aca10447da80f71eae07b403a8fe70f9a37c407d80fd193503fe0008fb5053e014c17f812d02661f740798223193a32646408523192d03ce02980f30aca00041d3810308ee35943a7860f0a5210442bb85a100e2037c20e824f01fd040e000847708920e9c7ab81ed195613a472b8cbd05fe00ac64240ff9f6a03dc7ab81ed1fce1f1c3e68df51be23d448ae8cb481fb012c33084831e6e133c86c8ca281f7000401c85771cde06da078c0f1049a1dfc11a8caf053e07646d88bc681e702ec11140f18efe0e841d382f1179903461ed83fc819f10b421985e7052a18ba02ed1a322f63f5a018c28900ba30e40678c2f006230d461480f118563e4c06840f180ba30e40678c2f006230d42118289185207240788607074e00ec8c28a2706fe2ae43138c3b0b922ada078cc29006230d40678c2f01a30d5c5db405d819e30bc0188c35084630a414485a10a7e3eac0eb87851eaa2eda018c0f31856033c6178c2900620e3461c403181e630ac61481c9051200c45db9377074e222c61393571bfa30ec1a3862714622b441608aa6806303cc6158c2903920344029803103b201740788c37206e30a2078c38701e10176079805303b2033c6178045185630a40e48289184e03343e08c3b01e2017461b40f381a230a414480f3184e03ec0f680fd18723e4c5db81fb186e1b6c7e18b071866309432884e901fe10ba07ec10301fa2eda081c0f3184e033c6179333185103ee06880f3184e03f407d8bb681fb0a241ec80cf185e18ac7c993730c0e0e9c4458c37187244a4619860f04b6381429f8c3b0cfe195c56740fb819e30bc6148045006203349619123013a14a461c83e5186d034614483d901a230cc11684f91872110c6148c2d05120f6423181f709f22c345878c2b043e072461f8c370a6203ec83787730ed615c43038fe503b2283a07dc85f10a60e9c0ec40d1882a0342079c28923ba03ec61b40d1985a0a241ec80cf185e30a40688c2b040603cc6138117097e2edc1d3888b07f214a407e84ff186e0c3461d40fd85120e9c1fd803b1116033c61783cb0b2201a45338c3881e730a461680d11856080c14480cf185e4ddc28085bf176e07640e380f3186e0f341b78c39187647ec27383410cb6189c0a4878281e715dc2988229141e0dc450640d181e630dc14483d901f6309c0688c3b0baa3a6a07dc289019e30bc61481c126ee30e48308bb681a330a410880cf185e0a2408b80d118723e4c5db8045019a0172079c28907b218ac8ee8bb7184e0334274811701e6108461d40f385120f643158bb7019e30bc61482c51bc630e2078c3c91876037618d8950819f0a241d080cf01e230e494a80dd019e2b6414440f1819e11dc11640cf851203c45db8c290396033c07d81d901e6173c8c940fb87560a2206ec0f1176e309c0668c2903960a241d08559187603cc31380dd134d033e0788bb718660a241d08c29186e14c406780fb0ab230ec9c686270cae06a456440fb8a62072c14483a100624a6c61380cd0992017a067cc37185214c40788bb703960a241d08c2b03b2081c0b780f30b9230e47f380cf0f9503ce14483a10ab24f6c61d40f1961a0a2417b83a90c0e46d417b83a5111614d4194840307ae1bac5c78667010a05ac16840d189ae4aca05fc001057102c60fb8199006e0b840b183270e161c1c384874b1d9a1cc40f5930b07ce0b34044814113d203c204bc477000502460869282811f3864182407f8ace1c9422c93c080d719444a340679ea60c82024c1c904b100861e98282801f159c443400d80760dfc3018a3300d50006010800d052600041448049048e13a400782490615003e14982470006007c144800f25ee0bea007c28902760a5c10691610e0e3b34385874b022a13a423780330192429436784c5076a0224007814113510126010800d0526000414480490642044c09d8209067e01ec38587090eae1cc4064921b02ea439c26e8141051a0bec3bc825706050126010800d00020a24149813b00920c2c07d80331f0e032438187070e12373c76687311ffe3f1c87382fb08220a342319244809300840068001051204ac149813b019204344548f07247e03641618291058e230c45e8253048222fa000c021001a04ec024824705da0004185806720ee0a5a033c2ed052604ec1b280c9011d018e3958ffe80030084006829300c60bec1768049048e04ec05d8303003e0a5c00088110575000622d81471a8e312400087b880c70124123803900e20c5c480846300c60c849be80670606156c2b88e7f09be29da033c049048e008400680bb0525018e010800d052603f409d82ed04060cfc16780c9006e0a04046876d05e9)))) (q (q (q (ReplayFast.packedGroup 6 0x2f445e18459025202bc0098bd323ba2f24280812f0d2e0e1c0f28bcb0ca20824269412f87922f6418d891e808f004c5e991dd17920f640948aff15fa118c8f48bcb008e2f0c167805517ae41b41e4819b110101560198408808f01cc09784b080271284009804707720f6c1eb8bd7179a01545e88507024a476c82a8fa51c5a461421192d317b10156094804707ae2f341ed8bd7023610547d3404782522bfc57e801300aa11a47fa8bd102c2011c1f14161802601542348aff15fa3fd423883bf00e62f5c5e8812909424c5c20a81ed0cf616745ec840d22f643bc346862715bd015657f8afd002601cc1e2856b00aa04bc5e89317025104be283826c80ab04a40f981fd17922f2c0a781b880272f0c0978bcb025204640098bc908b600cc84580550e0504fe33985cf0a0e0dac1fe83b927320dc40d940138252174c8c98bcd079e04fc5e8816100262f5a0b0c1290f862f1c1c88bd8827f45cc5eb9303178d04be0978051027e2f2457f8bd10ba6022c155413f82522f0c26882488273141c424412f825e00dc01880af178e00dc01883b117ad04be09c812f025104e62b583c907b609341e28bc703b2072442b412f87b60f242b58add025e2bf45e8867d163d04be0578bc7025e2f6433a882b215104be5e381710e1237c42b583c91d5a19444158596825300dc5db41178a7e08c42b48335001627da087c94b12720fd44ad410b9be6469a082c519213d040e016919f0aaa3392061c02d264e42ec66640bd9bc6325a04ac03700c233e203fc2cf00fd024e65c875d195d01e68b98ad9012601e43e3857b010f14a476182d880f301e4043409399c602546574087810e324c5eb927726e633ea043c1310eba11444d792ae80f31f447238ebc80b7128428391db20aa049402d838300f2332466b91d90612276c599866b08321a9486d858f1a06136c21186b7155501e628391db20aa182c03983db107645cc7ca8a1f107a2ce40498eba80b7013c1ed91731f2a13c465f404f95b2338a01cc223183900de03c81af00e215ac1e2804f08e23e541e48461007a01e40d780710ad60f14027847108e60f2456e80370072028c53b90f705363fca027c04f0a4a01e202acdcf1d69013e94b8079079200dc027816300b601547d88f9f010e2f1c6418cb5195632b40638bb2810f058c0ac8087021e0a044e380bd21c208ea05ec16301ad021e0b18159190e334c07c814713910156027816300b6056494b8079006e0f8c10d80c301ae015405e8bcb190e334c06384e480b74a5c03c8489027101566418cb519562504656404fa52e01e40d780710ad60f141e4803700b60f8c2cb80c320ae013c02a405b810e016a02acbc51902326c6518c97230201541408874810f01e40d780710ad60f14232846707922b7401e8ff31cde2c9a02dc079035e01c42b583c500b6193406f808680b74a5c03c81af00e215ac1e283c91dca016c043d29700f200dc01c80a3007a43dc04380d7178a320464d8ca3192e4604065882900a901e601c8cb91e3a00e401b8bd700f23dac66481c7020501e601c803717ae041465380c700f2335c72a91451ee24464142828b0522178c0fb8ec5027a086c66481c7067e25ca082c079144a11fa081c039006e2f5c093813319261aac67a4079807232e403c8cd7144a0d948878ca719ea049c0158c9280f300e465c828100f2332410d933a80f300e465c803717ae071c126828103b2236201bc03901463d5c7da909503da087407b83eb199232e466b80370502066423f810300f20b340e481a30e763a3c17a82f90682194417785cf1a05040e1f5803901463d5c10e829f1f6a3b0c30383a718ba44a42c885e903160974517407981463b0c2ca807881870f242b5821d1ee23e7c2cb40a3803e0c0a01ccf6b0071023e0388030804300845e940398106087401c8103195632f40518bc9061e030c6618c85059e023c99440a3820632ac01c8037033208741378cbd02c607b403a804b082a032c08e81cb0566028a081c03902c601d40258039043a040c9de81168207025c01c821d0206173c75283d7007a041472f84a50251040e01c821d0216025c01e83a11cbe040c082410b82161d3c0ec8591150d045e08b8cac821700e41878097053e0874082810b022f1294641410b843a025c14f810500720c3c1d3836b020704bc118838d0216322201cc097020600e409f83a7022d04fe04b829f192e0e3464e4105820a32b2097ccbb071a3392094c38d1911045e01c8103012e168414f8245022e32bc1188ec30b2208ca08bc0970206087434780391f6a0a7c082833f022e39146e0825d00d9045e1408906820b0e34666406988ee01d415740398206025c14f821d00720e9c7618069012e32ac14f8cbf0a7e09bc23f890c82071684122821d0206325c6558cad178e0cfc11888fb03aa10c2081c10303b22f240e58c99043a09bc23f80c701ae25c2081c1c9046216841228250812f168404b80f3848e3c741768001057204a4097813306160a4c0f3832080c303ac17680eb020604ec0798061048e010615c8a3d0526031c01e8f7706420a0402080d7115901860758060820703cc075835b057103ae0758163017603cc24f40ff8d56322207ed3250d0d03ae075803d1cbe325c07980eb007a397c5e280fd264a0d6c64c40fd81e603ac01e8e5f178a) (ReplayFast.packedGroup 6 0xc00f8dab0051019600082b900aa00c40218109005a11dc001801f03b60a5c38a87091df1015604b830307c201c49de93df05da0c2c92c832108fe4d82021c0a100aa00c40328043014201540188a1b006e0f6413a8d9880ab010c05180a104fa015450d8cbd016604640698cc9016f4ba465540a380aa014405080430a060c5c051829714360c8408c80270e161c0c3a58dcf016e0c0c1f085470ef21e6c18540b781460a5c050804314360c8408c92e905d9028e05081a9014502ce02a804304fa02cc6634055817201540508043016e286c9bb8bd51796009c385873d073e2f1a069c7c3008502e602a80a10086286c0e6857f03e6335408c815a816f02840218a1b0642015414b8119041a00040ad82b880ab028423180431f4a47a409280b30616028c02a832081670dbc02140a18086091c1ec80b3006202dc0508cc2816f010c13e82468167091c01b8ea519e617240758cf48143091c021937717a207cc0508cf3016628e49ab81568143091c9bb8bd1005a010c87883a11f0a337467a8e5d070e3f0c37c8cd1191a3a3484540438086091c67b83d90a0202846f6819b1986014c0e68cb303b20d6c67a83c901b902ce12383a1233e3372050c043048e4ddc5e880a119e6080428083d907f20e8466e876f1986070467a906119650286021824707b233dc0478031006e33cc1108c8d27be02dc668868524b2157426c40438086027e51e803080cb0c5c48080f305d60c0a021c09f0142054405980b900ca0804021406589fa027c0e083d90166028403a846300ca05540ef80d322de2b648f341558716034e098822680cb027c1ec907304c2097c27e805d016601cc00c801d13b601940cb81cf02aa208464a8cd917b2032c0694155892a0642021c4fd00ba1fcc27e88630382440c40580432346219c21d83a1104a2182021c3d909fa118c24b80431726077c56c90da8173054410080b300e6028403a8809044a04c419140b3813e16fc05c809f07b213f423180b3098621349da40b389fa02e404f805d07420f6423183c50ae245cc0a880a11cc201d40598201044a063c74b90db02aa0a743b94155943e0a8a059c4fd0262010c059829d104902e6050809f09fa16fc1d083d908c609fc05c824f03450546050809f02aa05a466381f307b2118c1e28d0116aa01d427e81810f262d8c2b881830b5e4544261815119220b7c059813103aa33541128a8a8167118c1ec8e610165060e23184fd0f2605a466381f300ea060c24c8497008641541808cd5044a1f3c648418396aa1daa0c0c5d9276905a61ec8463078a158c27e81c119fe4ddc56c8bd519c202e4196824f0d1613aa0aac0a11a02027c00c8155198e070467f856926ee2b645c48bd522fe338431380cb065a210c419868b030245420aac0a103e6027c9bb8bd522fe056a059ce4b0806400a050c09f23d205a405983d909fa37b405081550306282c1888d031992335c0f98c930d4a0b3c19781b8830702848f481830366335a0c1c09f09fa0f646f691e902d202cc05083cd030506ce27e83cc830707f46818cc919260d04167887d10ba389c83941558142027c8f4816901660f6427e8ded22a205540d981b70306335a0dbc3c90699060e6818cc919260d0440782cf030621f20d9c0a1013e47a40b480b307b213f46f684631416340c6648cd703e6324c16781070372075492789e482d30f640df816906664542050d1e9013e0f6427e8ded0b4209140d98311036e02840df823f02a245420dbc3d908c606cc1e291e909fa37b465e8cd903e608c40db8a5314a216141c58a5500ba075435d86bf150106de59e846307b239842c3858b0b1a12ba050c0b3013e0f6427e8ded036e028464a41b783fa02cc04f83d908c613f46f685a1048a06cc1e281b7059e041c0dc81d5255e16344e841d587b2118c0c1907322a20cbc48b41b988c613f404f83d90372297c52e86bf14c2161453141b9813e0f6423183c50b0e4ed20dbc1fd07b2118c1e285a109fa37b46428231068206dc1258587149906de1ec8463078a13f40db85851a7a16343698a7c836f2c8c23184fd07b2398481f8fd6836747a41ec84fd1bda118c03981b3036e07f40e781d5190a08c41a081b910de21644368e1f07120e2c439828705ce21a20eac1fd1bda0b3c0dc885d10fe075443e82e90b2641ca0eac6bf1102387c44141cf85ae38a48a841b984620d044358e1710d906de65e823100ba189c43841b380e6325466c80a180aa332a04fc09f01420a5c0d4c901062e06cc0d4830a836713f403981e320aa40fc13c41a9a3d20c840d2c2cf011a07f400082b901960bb49828f7505b9028604f8001057200b414684fd08c62f9c190813100d6126a04fc0a306060a5c10083e100020ae40168901062e13f4065854706163af4195808d0e0e3b3404f83ef0822010c050832083473a5c27582a10d49066e11183cd19e9063e5c9836082f3195c0bac4e7085d05c65ec8bd30d1a2f5a08ec03719aa0474679416f8236056a0b5cb030fe105861eb8ce507b233f421185a10661018e03180eb17ad04be2bb80bf17aa07642e78bc9178e2f6431381c9068e23a436b88dc80c700dc5ea4047828e018a009c01302522f4c8ee8bc9008e2f440978fc317ae046c0b0412f80262f4c8ee812f17ae04a40578bc902c30ec45e3412f808e)) (q (ReplayFast.packedGroup 6 0x4c5e2811300ee00e471884530e161c247238df12402469c208806504e614a48838bcc80ef2f4c5eb85cf0a0a016495f8bcc80b30f5c8c6402180ee2f6401083d917a6138c1a183db00c60e4401c8bd707ae2f3429f817107720b84140805900f60a9c7cf8f71092e0fcc9cc407b95320fcc55040598d4649442f185ef05161524547402180562f64031820f17ae01ec5e481d9039201645e2800b004101665ec8bc90682058c089805911a901ee2e98013178a01ec5e9817117ae058c2078bc300e6103406b80c9138901ee5ec806300162f141a184f50c4e01ec01c84f900ba2bb203dce310cb6052438540658e961cf40cc932a80c70014018405980562f5c002803100c6021c5e4802b01262f1403281ed00f600e427791610e121cc402c868d02f62f0c039840d021d01ee0318087179200ac2c38093178a01940f6807b0e121cc47ca8bc302f60162032cbc507e62f4c27180648127308c002843f1781021e031800b025e2f1203fc073096101964909163118d018e032918900ca002c5e2802b1792001427c803900c62f0431383470126021c03f4093801604445e2407f955e458c4ff40638056019427c803900162f145e4811500c60d1c03f40878dae3b8203fc1f11dc1018e5e4802b00c6308a03bc01317890196015807700ca308a03bc02b02e2052a032cbc900c708d4605402b879200ac3e0831b00c500ae009802a80c73c345ec402b978a06bc2b58bd307960f3426e80630a223e540154063825206bc1d792f717a101662278c208087468c0b24005800a02fc5e38bc900c6066401b8bd503f60f6c2e683fd099e020c10b82d91796472439a873b1bea37c484080ab059e2f447f58bc280572f4c05f8159086e13ea002c0370a7a016402190d3178a02fc0158c0718060324274841503ea3c740938bc3054a023490f80050fc61ecc602874b0f8237846044043a1a62f140158c071806302c08884150cae12cc802402b849a00dc1f8802b049a4af40ec804301ca2f12015c043178a019478e812700562f0a032c03700b309348d84043806e14f201fc02908ee000c1ec803f008601545e6404388ee18ac001403f88ee000c014804300b22f340b6803e80b311dc0148003008600dc01880591d8620ac657405988ee0ea2021cbc9075232fa014c02900a611dc00580030086015465581cb007d01560d88002808700dc018802d193a413c383880d1d9a4dfc622402980a600dc005824d039a00c423b8003007e00a464e403f87423e42014d143209d002e014804326ee002c018803704424f7c78e808301ee07b401f8bd5178601fc5e5403f801600c478e80f727be088401b8055008600fc6638c85197a1984260403f8052002c0188221006e010c0e6805901d600fa02cc6ab192100fe014800b0062020c0f68f1d01ee4f7c1108037008600fc3e08cff192601fc66b403f806e00fc66a8cd902f2321a01fc037007e32440f08c94807f01fc04d8d00801700fc014800b26ee004c7788042807f00a49bb800b0026016401f80651f0a338a032c02907b2140400583a107ee035402a90f10ab200fc74a842716c24ddc0ec801300b20734021847710aa3f341bc8a2d2722152c79e913480b300a49bb800b00260154280804300b232fc1d08cab03b243c40e5835280b30154014800b007e33249bb801300862b148fd403f80524ddc0058013005a0154280804307be3f0c1d0803f197e321484b8707101a3ef4655403f8052002c28083df07423f0c9bb80130086073477880fe801700a403280ef015e00a403280ef00ee14049bb80550086002c5e48c85005a00fc2e490a7035a0e8484b8cbf0e0e1c240228058807f05e4665400b806601dc021802900ca03bc9bb800b099a1f045ec400b80ee083403d8707101a1c2c379873d00ee0834014806501de010c0e6919f147208ac0058c89020617241e185e0801700a4032807707b20e849ab83a1039a394c005803f045e0e6c29d855f0c4e32ea03bc0290a020194021937700aa331c5ea8087005a01dc383880d1cba33841d093571a02156489840878236010a032c08700ca01546638f8519fd021e03280550086021c66487f10e0e3b3404981db1925024e0328055010e33243f887071d9a010c0498cd7019610545808cb8810f01940218087041a05ba049c02900e612c41ec8501210e010c23b91c50976006c87b80b4810f010c02a811b016d0196014937717aa2f5c2b2802926ee01545e4820d0086046c043888680ab00a428083d90086477402a827d03820fe49bb83a117aa2f5c0318bcd01ea00c41e880e71785015602a805300524774126850107b2010c0b18065006209d42958221012603c4648409388ee024c075811d1a02335404dc65b02e9024e23b8cff19ae1c6c72c84c080cb015401491dd0a020f64021802d04fa07041fc83a101ea10a4032809319fe335c68184e70135024e22c80c31a02338466a81431f2e47ea032cc91192642ec6434055805210e4018802d008614041aa80c123ba0f6413e81c107f20e8402a8d01192233fc67091fb0a7e04243be87831d1a1bcc03e8307196d015601483d90a020fe41d081c104fa10e4018804306aa030402a8c93191241846414055805a1164084805527aa1eac3da80931c8e46fa02acd03264e3392014c06506160154018804308ee) (ReplayFast.packedGroup 6 0x8dc11c84250691029e03e824708d2026c043814f0d520bec14684db06ba021c181809b00fa091c17d868d06aa2bbc2478926814b103471693448147021c181809700620a5c050c32b05da025c9748030813702fc0438303012e00c403e824700020a4c050832101360c2c09584a28137038404d40a1810e0c0c17d8097006202841858293022602fc01685691fa63d32050c07d048e11a414980870606025c01882fb017e031c17685690161026e0438303012e0a4c05f8031005a0bec428830a80830104176409380fa24a41234087817e0bb40e5801f052e131c39e86ff1d8d010603e82470002010203ec0bf0002000c00f829700fa00c40438293209e1c2c39e808b898e0bb2043c0010006007c14b800b05f601f4040d38f006101f603e93df052601f405f88a7014e0c2a03ec32105da0004001801f052e151405f407b9fda20d47734077823638ba03ac6010c5d01961118cf480c70014158800880c30ee424b83712731017e6f18cba80b7276c0988355146a064c8628aee80ab00a4001800900aa00c401b80bb00d233ca02ac00b00060024002802d00b6328402a803519b90156001805b00ea002402a8cf30aca0c7a02ac05f00b6015202fc00300b600240028f851985016e00584a10012001402f806100b6018c7c28cbe80c700b401a405b80be016c004800500c612840058061005a00d46704063800a0024250800b0052017c030802d006a32bc0e581f91dba1be4746873708164ae42548ccc80c332746f1804e80b70024002805f0562016a02fc3950051016e4f68cae8053002400180f3006200a414b89ed05d900d68fd86f71dd100a600182470016035c0058293000a033448083170ffe4d8c1ee8385205e0bb41ae81cb117228dc4554003806a00a465a8029006a013c23b80030016127a015c52905c500a60158031005227b4004404f996a002c64b4043999a2f9c6724029805200d60158038805300d40028009005600c423b8003008600a402788f5198a3f5465191fb0efa3a342e98cb51c62334c10c835504cd013e00591fb0efa3a3482780bc805300a466f4043805600c400480050706010c0278f851989013e0148004808711dc1d58002806b32dc015803519f200e697b8030806b00140158031005a002c652904d0e0e2034904402b9e3a00dc0048061006a0484648800b012a00140158cd500c200dc9818cb6806b0024002802b0012018401b8ca519aa025c23b8005007a00d46638081064a32dc04a8ce12672038a01ac0c70a3500ae0308037025a049c6488061006e3294063847703b61c5407e86fd1d42331a004c005001200c40098cf5005e1054065802b006a335c0968127194e069c649403581ee00dc67f86610982324c0908ca709d2082c65c402b80123c740184013800a0024018803719fe0c0c0098cc9212632e466b8211147a090c653939719c5004e00480310026008651e8ca68027058c06b8005019600240188cb90026335c23f81a08027001465c81c702c6035c12680cb0606004c64983a309e6340a009c009006204cc0b180d7000a032c07c81d912c900260028009199200ac0098ca7019a008467a802d0606043445180d70e061c1c3848dcf101a1cc47748ce307ae0e841ce8d0309ea05fc0bb83430282335c23c83030742329c44b8cfb077a3ffc649846909ee0b5490a402b800a004c65380cd0606008467a800919922d745ac85d3197200ac66b867d0b3e022c7eb85291ea6072c67d81f91a76324a015c30306b20b9402283a119c5004e0108cf500123324002802b001633ec18185071bda0f5c009402b801633ec00283030012008467a8cc9009e46643c287010efa3a3467f850716b239e401381c319ae0d544ed81311e7a064c05680db0522207c02d8276804300246648005004233fc0158ca7001633ec01a8a4719c500d60058cfb09a20c0c67f83a12536340c0a28cb880570c0c0168fd519c60f5c1d08415209a1c246f88115060640142228d0304b633ea010c009199200140158cd7023e008418185d3005a002c67d919308a61344671836d079e46642d9877c8057002466482190606174c00280210016048c1aa91e119f6464c0da845309a2338c7a5836d079e46640a0877d143242349464021805a329c066904d0e0e203402f81cb197100261818005006a33ec01c8ca7001233fc015850b004100ae0048cff0072329c01a8cfb0056335c02192f719e9010e68183030a0e04e40988acb0cfa4a3c1dc83c1192610340808042807300d467d8005019a00e40b58cfe80730c0c0168fd919c60f5c26e80cd1d421be437f86fd1d1a1e9c39887a5209e33d41d78d03068e03140be4035800a0c0c00583d9194e033401a86f90dfa3a3439887f119fe2dac08690e71a0500d60058edf194d00ae00281190412056a010c5cf00b2004e9c58ce2801312dc002c005006200245ea8567204a2f1a004cbc7017e00240158bd6801300245e5812900262f1405f80210ba608640fc80d701922622009c013017d008611a8bc8801302fc031820f0042173c00487c3178a0b145e98035178610dc3f04035822606bc2b58afd066e3e542cb8bd10ca2042c71840098042173c031820f006a2f5c01c800b178a13fc089807d0e061c1c02c877b1d9a2f347d18da10012029201ccbd70042018c107803517a6))) (q (q (ReplayFast.packedGroup 6 0x36f42a18fe50022008427884f7004e325c6528c99015e084c0ad4027a1f60012010c00121720022009c00107b60fe2008c0310002141c8b9927b1aaa144a004c001001e002457180050022035c065847d00010026008800f0026002465180271939002600980050012004400780cd01ae01a4018802d006a000466f84dd08f5004e0098011193a03240078cdf09ba000430383a7001201a4018810d004212440149169134100a60008011002632741d380090c0e003c66f84dd00d200c408691851d8644a4010849107fe42bc91f80290c4e2aec67285570baa377c5144029993a337c26e8abe804327cc66f80010a0a468c67286270d1a210c50181c513fd004e00780010c0e46141d38ec30012004489480131f52328a009c00900d200c429f80010c0e106c1d3810d03a2032422e89a3092228cc55d843b15990026008800f000200246538cfb15c6181c1d38ce3230a0f3c21184dd095a324c8048031021a2acc24889f0802300040088013001206ac67140138022004c6578ad90001004e0008ad90022004c11a8cbe802300cc0108013001e11dc0b1804b0a7e0e0c0008507002223d400286071d86461489481d1157610f421d89a322d22b32008c011005100ce0108001074e00a6158800480430e0c0098001001e002467d8607230a000400483a70846058c01080310dd633241c984db1a0604fc25e81f304522992009c0010a0e003c00983a700764a6c5c4802919f614cc68140298066000456c80131d8644a40078607230a0e9c01480411f5233e2020c029002600cc0208a3d006200ec00083a725362e248c38ec30dd6181c283853f00861254024818704c601b2024c565078e14a4024868b0b4e1f4c0b982011fcd0126000929b056e0582021c001074e4a6c3758ec30a0e38145c04041947a00c42b2800100a60934028816725be080403c40338002004c1d3929b005228f40188ad90a0e003c6708cdf19c6339402184db0c4e1a3402d4013805228f4018800115b2141c007801300c6338401980410086339409883550326431413d404186be175402040338002003c024835f08020ee40194049947a00c40008ad90a0e010c098835513b602b416540419ece1b9c1508291067649ca019c0010a0e00cc337807514660652019c0010a0e476c24b916902a642fa014c00115b2141c00785d31bda04fc8c383bb074e01849e88005002638b419c805f19c9009e9c58004803f0814024401180a6000419e8cc8801f007c0008011074e002c06b800f000a033400084f908c60f6473091bb0f8222d43ff80d500ba39fc45c84411165007e000937300a900468818000801f00041ec84f908c639840058477164e003c0478031009600dc01e8ca71cfe392c87b8010801f002c0008033001e4dcc00280552206035c06585cd07423274022806f0df23a3477f8ca51062282a007c00b000213e464c81f3003e003c002910302b60e848dd87c1079a149c057400f8016000459384f90c0e3b0c1d38419083614a41ef8447194a02bc007401f8016000402a8ca7010a045c64e4011826646ec27c846307b220ec29640018002007c01840018022002c0498321007a01c4000802907c201f412382931ffa0c2c92c82cf008204ec1b38914803f00440058293000200a400f829711461c2c39e808b017d004603e8247017e0bec043830301360044013806b051a1a3404480cb00ce136c04681bf05a502364a588bb091e163c0c6892681130bb405f80cb010e0c0c17d806b051a1a3401380110136025c018807d048e07e404483550262086433e83190c660af44c7408985da0bec035828d09b602fc06580270822026c0438303012e00c403e824706420a9c08c828116024c0c38b830b0e960494253896913ba0b340c282fc80d7009c03e82470022026c0438303012e00c448083170ce614248ed830b00d6069420c84e1064101ae03e8247002219cc04d850923b6019e0438303012e04ec185808d006202bc0138411017e032c0cf402780fa091c008809b010e0c0c17d82ed004e2b2c82a832126060c2a013c06705da009c03e82470022026c043830305f61424146868d00d60864190828126060c2c2348125093a23bc71689e280d7021c18182fb00fa091c04d8509051a1a3403380bf0196004403580a10111019e00880870606025c018807d048e0cac08c80668143142409881890316124c190898f037e04f2044c9d5106e0292035c08706060bb404b81f90061009e013813b010e0c0c04b81f30061009e09d80110136021c1818097006201f412380bf1cda1c2c3ec8027279603dc0ad402785f604ec043830307a60a3434682708023021c181809700620a5c05f802d00222c6c09d4011810e0c0c14b8097006201ac190802700222f9c146401180fa091c04d850920aa0c2c05f80870606025c018802d020e07bc3818dcf05f6116c1e9856523fa00447594027810e0c0c04b8031064201f4123809b017e00b42088be70232009c065828d0e0e142476683ef112a02244cc830a80d701f412380870606025c0188297013601ac59980a080d701f412380870606025c0188297017e00b405180a700d616d2053c0bf013601f412380cb010e11a40a786a90262053418182fb051a1a341aa82e1049a058c16d831d1eb6029c71c858f055a307c4c8899d136e) (ReplayFast.packedGroup 6 0x4e441b883a1138626fc71d85531381003600680050002000c1ec8007228d003602980030016127c0004007801a0004001800700aa17240058ca9000a035c06584e708f500360018001000e01542e6800d0b92332c1e484d5198d00360888007000a031c0178007000a00040018055079217240068d010a1e1d32006c0070002000c02a85c9001a40dc65d400da5260ad43a6803108221cb453b8e9902e600aa003c0030016000400380370ba60f24018800d1932329c01f81f307063a2438587d901f5003606a80070002174c1e485cf001a00dc001800b00120e9c3038ec30b0601fc09b800f1672057422f400f882200dc018907b0e161c243ab8df1006e00c401f83832252003c22e8d02801f13bc1a3921f003e320a006c0f7022a003a003c00100123aba001c009000633c40038065019600040068031271633741d08cb307ae33d44f681cb1d2a33cc763841f0df21bf474687a5089a33dc1348ca103a60242003c0090006000400880130062001c2028cdc800f33c40008007000a46643c287011cf2072c65940138012000c0088cf319e22d3c0008013000a3e4c3038ec3074e330c06f93910a520ca48da8cdd0ace108c10680010af63c0c3e58ab70f1e172404c8cf6802700240018cf100264e2c66e40138012000c0658053000233c41d080131942035c26e84791349004e00083a1273a33dc2ac9124802300041ed8009000633c45a780370ad60f2401880111986004c1f5800502b602bc086938b00e60cdc6508cdd002e165a009c0370062081465940118012000c000803700623e4c0028cb30396004c00a81d30021005601b8031079200041ed800900ee0fa4057401380023e4c7638004802300047c986ed0009000e0018011000a004c01b8031005a1054065811b002a4c5c7448cb50e0e072c02b4015802600440028001006e005401883c90ad60f6c0f692cb20e216649ac90b90a41005601b8031023610541e4856b00020f6c00a81ed20e2166432882f309820cdc09a8c8e802f03b402c401582364c5c0ad8cc480270044002802f0196000400a83a1002e337c67c80450025005e002802f062a33840408005002e32fc81b8cae802f020c6578217082619846664015802a4bdc0188d650012005497b803112ba1d3a00ac011000a0054017800119be33e400b90b91989005e81b8cb4802b0c5467c8045005e032c009c09d196900460008ec3074e14a400880130796001c67c8f030061004e00980370071004e0008f93000e00c498b820103e6331a003c56107a9000e000800900062b8c01d81dd000e33ec001801100022b8c66f801319f2025401880011e0a3b0a009c095006200440008ec30a520e9c65a823d19a6025401883b103f2331410c8a66800f004c00380010006181c0048ec30c1e10742038ae3230a4e4401d83a7002a023c01881bb006e3ea467040158006134422981050001004e0038cff006e00c40de8cb8800f114c00080030c0e2b8c208800719c60db41e780111e363cda008c0f70236003e7da8030800f000407580310236000407580310aca0f4c001860708223cdc7f887b5000e391c77c400d806e000467a80bb19e500260048001002a00141d392950022003c303918500260074761800d1f2612d40478073004a00640578023092a124485780170d92208200ac0150026023c0398048802b014c009808f00e6004400780090002032c057801522e613b401440158022004c0398c89001e337c06b8f13193a051c41140138012000400a8ec3000a004c2678033019611ea009c001002a3b0c0088021000a010400780d70026337c6708c9d0196137407489b88027000400480151d8600440108005008200f40098031001e035c023804b0702006c0138049006200041ed84691f2a3da424c812b2596089c1518601019e4a22025c005008e00041ed8373053614e4024c04502bd011e5a98e4f165100f60008ec3000a0104007800907b600f453b829b008e3c747fe80f7091a2c94594923d16a5011e208800107b62d1466f8c9d0a7202a46444041813e00040049173001e00a40e68ec70df23a343f88ce1271633e2014ccc5271632fa00ac0210022000401485070a0a37f400a8607000a01046fe8011007a0dd40188047224a3392023c0451fa2010e64b8ca9042a3292020c0290002004400780090a0a37f400a837b07ea181c00280330042010401a85b903d100d601a8ce4808333f401ac0cb0a1900560008009001e00cc282850707b6106420d918506e2123c2428377078a15cc2b892d1002a190c5a98b29084603244cf4015800200241ed800f051e0a6406a8b5f053600541b4807a8067141c1ed80d70c0e0aa4321829d051e0362014c011001e002400083db005217342e48dfd07f20e9c1b8800500664c1c1c789b1039a331465f87d5199500ce000800907b60fe41b8800f005217246fe8021002216e421a402980120344000402180220004004800f00420f32013c19d000100861e4856b07b61414243401180020e8400483cb0021005e039800f195233f464a9179008d004600083a1001e00241ed80171aca004200bc017073600842a180191d05005e00b804d06fa3d6c7988543072d00865b0839907360d3c2a183b2802300c4000800905ee001400783a1252a15641ed837906f6162400b83990736)) (q (ReplayFast.packedGroup 3 0x1f0467b40138d5a13d4313855d137a0fd44e140118012001c00680050006002c06b800f0062000465080c700aa4d5c67b855d0c69003e00480070006002c650800d000a003c7dd8cdc801f0024003800d000a000c00580d700023284063805507424d5c67b85590c69003600380090002014c0328003074e4d5c8b28cf6800f000400183d9000e451c001800d001e00c4002802f00aa002c20a84a1002232947e182c5009e320465481f909ce0c4a008c11b000a032c017841510963be2007c003001600340008007000a032c06b8055082a002401b800f1932441485c855d006a0114021400f839a25e44d689a50592) (ReplayFast.packedGroup 0 0x480070006002c650800d000a031c02a8001001e00c406b80110026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29337 : (runProg 6 (evenMask 217) (s29337,get4 s29337 0) p29337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h21 h36 h38 h44 h52 h56 h71 h72 h74 h82 h85 h98 h102 h108 h116
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3978 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1105 21),(R Z5188 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2086,(R Z6798 u82 82),Z2086,Z2086⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4498 u56 56),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u10 Z1324 10),Z5539,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2354 u38 38),(R (R Z7053 u7 7) u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3206⟩,⟨⟨(R u10 Z676 10),(R (R Z4821 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1536,Z5966,Z1536,Z1536⟩,⟨Z2470,(R (R Z7171 u7 7) u71 71),Z2470,Z2470⟩,Z3359⟩,⟨⟨Z804,Z4955,Z804,Z804⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6378 u82 82),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7652,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4046 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5352,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u44 Z2172 44),Z6877,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z481 10),Z4670,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1388 91),(R Z5649 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,(R (R Z7076 u7 7) u71 71),Z2382,Z2382⟩,Z3257⟩,⟨⟨Z699,(R (R Z4852 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1560 27),Z6100,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z7347,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3446⟩,⟨⟨Z901,(R Z5014 u36 36),Z901,Z901⟩,⟨(R u98 Z1845 98),Z6598,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2806,Z7774,Z2806,Z2806⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4174 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5400,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 Z2235 44),Z6921,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R Z4755 u8 8) u72 72),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u91 Z1425 91),(R Z5772 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,(R (R Z7110 u7 7) u71 71),Z2427,Z2427⟩,Z3283⟩,⟨⟨Z724,(R (R Z4880 u8 8) u72 72),Z724,Z724⟩,⟨Z1621,(R (R Z6134 u7 7) u71 71),Z1621,Z1621⟩,⟨Z2607,(R Z7403 u82 82),Z2607,Z2607⟩,Z3498⟩,⟨⟨Z985,(R Z5047 u56 56),Z985,Z985⟩,⟨(R u101 Z1902 101),Z6730,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2858,Z3763⟩⟩,⟨⟨⟨Z176,Z4338,Z176,Z176⟩,⟨Z1242,(R Z5450 u56 56),Z1242,Z1242⟩,⟨Z2299,Z6973,Z2299,Z2299⟩,Z3178⟩,⟨⟨Z618,(R (R Z4792 u8 8) u72 72),Z618,Z618⟩,⟨Z1500,(R Z5819 u56 56),Z1500,Z1500⟩,⟨Z2444,(R (R Z7142 u7 7) u71 71),Z2444,Z2444⟩,Z3312⟩,⟨⟨(R Z776 u71 71),(R (R Z4903 u8 8) u72 72),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1653,(R Z6238 u82 82),Z1653,Z1653⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),(R Z7510 u82 82),(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,Z3578⟩,⟨⟨(R u21 Z1053 21),Z5124,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1998 101),Z6771,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2929 57),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3990 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1109,Z5206,Z1109,Z1109⟩,⟨(R u121 Z2102 121),(R Z6804 u82 82),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z406,Z4542,Z406,Z406⟩,⟨(R (R Z1357 u74 74) u82 82),Z5572,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2359,(R (R Z7059 u7 7) u71 71),Z2359,Z2359⟩,Z3210⟩,⟨⟨Z680,(R (R Z4831 u8 8) u72 72),Z680,Z680⟩,⟨Z1541,Z6006,Z1541,Z1541⟩,⟨Z2477,Z7301,Z2477,Z2477⟩,Z3376⟩,⟨⟨Z816,(R Z4962 u56 56),Z816,Z816⟩,⟨(R Z1788 u36 36),(R Z6398 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2784,Z7658,Z2784,Z2784⟩,Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4075,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1147 u82 82),(R Z5375 u36 36),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2209,(R (R (R Z6887 u7 7) u71 71) u82 82),Z2209,Z2209⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u27 Z524 27),(R (R Z4733 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1392 91),(R Z5716 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,(R (R Z7081 u7 7) u71 71),Z2401,Z2401⟩,Z3262⟩,⟨⟨Z706,(R (R Z4857 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1580 91),(R (R Z6112 u7 7) u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z7367,Z2541,Z2541⟩,Z3465⟩,⟨⟨Z908,Z5021,Z908,Z908⟩,⟨(R (R Z1869 u108 108) u116 116),Z6618,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2829 u56 56),Z7785,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4222,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u71 71),(R Z5412 u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6935,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1429 91),(R Z5776 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2432,(R (R Z7116 u7 7) u71 71),Z2432,Z2432⟩,Z3292⟩,⟨⟨(R Z749 u7 7),(R (R Z4887 u8 8) u72 72),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1627,(R (R Z6138 u7 7) u71 71),Z1627,Z1627⟩,⟨(R Z2641 u116 116),Z7453,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3522⟩,⟨⟨(R u52 Z1002 52),(R Z5069 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1959 37),(R (R Z6736 u7 7) u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2893,Z3811⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4370,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1252 u72 72),Z5474,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2311 101),Z6983,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3193⟩,⟨⟨(R Z642 u5 5),(R (R Z4796 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1509,(R Z5832 u56 56),Z1509,Z1509⟩,⟨(R u44 Z2448 44),(R (R Z7147 u7 7) u71 71),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3316⟩,⟨⟨Z781,Z4908,Z781,Z781⟩,⟨Z1657,Z6276,Z1657,Z1657⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7531 u82 82),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3598⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5137,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6778,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2934 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,(R Z5323 u56 56),Z1113,Z1113⟩,⟨Z2117,Z6824,Z2117,Z2117⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z447 65),Z4594,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1379 91),(R Z5612 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,(R (R Z7065 u7 7) u71 71),Z2368,Z2368⟩,Z3234⟩,⟨⟨(R u10 Z684 10),(R (R Z4835 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1548,Z6044,Z1548,Z1548⟩,⟨(R Z2484 u108 108),(R Z7314 u82 82),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3413⟩,⟨⟨Z826,Z4978,Z826,Z826⟩,⟨Z1800,Z6464,Z1800,Z1800⟩,⟨Z2792,Z7673,Z2792,Z2792⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4106 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1152 21),(R Z5379 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2220 u108 108),(R (R Z6893 u7 7) u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),(R Z5748 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,(R (R (R Z7087 u7 7) u71 71) u82 82),Z2411,Z2411⟩,Z3267⟩,⟨⟨Z713,(R (R (R Z4863 u8 8) u36 36) u72 72),Z713,Z713⟩,⟨(R u91 Z1590 91),(R (R (R Z6116 u7 7) u71 71) u82 82),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2554 52),Z7372,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3472⟩,⟨⟨Z959,Z5029,Z959,Z959⟩,⟨(R u37 Z1882 37),Z6670,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2837,Z7807,Z2837,Z2837⟩,Z3746⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4250,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1203,Z5424,Z1203,Z1203⟩,⟨Z2276,Z6941,Z2276,Z2276⟩,Z3158⟩,⟨⟨Z596,(R (R Z4777 u8 8) u72 72),Z596,Z596⟩,⟨Z1470,(R (R Z5783 u36 36) u56 56),Z1470,Z1470⟩,⟨(R u44 Z2436 44),(R (R Z7122 u7 7) u71 71),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3302⟩,⟨⟨Z754,(R (R Z4892 u8 8) u72 72),Z754,Z754⟩,⟨Z1640,(R (R Z6150 u7 7) u71 71),Z1640,Z1640⟩,⟨Z2646,Z7474,Z2646,Z2646⟩,Z3545⟩,⟨⟨Z1021,Z5090,Z1021,Z1021⟩,⟨(R u37 Z1970 37),(R (R Z6742 u7 7) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2900,Z3817⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4410,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5484 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),Z7003,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3197⟩,⟨⟨Z668,(R (R Z4800 u8 8) u72 72),Z668,Z668⟩,⟨Z1516,(R Z5853 u56 56),Z1516,Z1516⟩,⟨(R u44 Z2452 44),(R (R Z7158 u7 7) u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3323⟩,⟨⟨Z789,Z4939,Z789,Z789⟩,⟨(R u98 Z1752 98),Z6307,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 Z2738 101),(R Z7537 u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩,⟨⟨(R u21 Z1097 21),(R Z5149 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2043,Z6785,Z2043,Z2043⟩,(R u121 Z2940 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4026 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1136,Z5333,Z1136,Z1136⟩,⟨(R u98 Z2148 98),Z6869,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z472 10),(R Z4658 u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1383 91),Z5637,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2377 u102 102),(R (R Z7070 u7 7) u71 71),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3246⟩,⟨⟨(R u10 Z688 10),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1552,Z6068,Z1552,Z1552⟩,⟨(R u57 Z2497 57),Z7337,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3420⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5000,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1813 u97 97),Z6570,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2802 u102 102),Z7702,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4138,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1163 21),Z5390,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u44 Z2227 44),(R (R Z6899 u7 7) u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z557 91),(R (R Z4748 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),(R Z5765 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2416,(R (R (R Z7093 u7 7) u71 71) u82 82),Z2416,Z2416⟩,Z3274⟩,⟨⟨(R Z720 u74 74),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1597 91),(R (R Z6124 u7 7) u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2589 u82 82) u116 116),Z7390,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3491⟩,⟨⟨(R u91 Z973 91),Z5036,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),(R Z6717 u82 82),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2854,Z7817,Z2854,Z2854⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4314,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5438,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2285 37),(R Z6951 u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3173⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4786 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1495 u85 85),Z5793,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2440 44),(R (R Z7127 u7 7) u71 71),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3307⟩,⟨⟨(R Z772 u71 71),(R (R (R Z4899 u8 8) u56 56) u72 72),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1648,(R (R Z6162 u7 7) u71 71),Z1648,Z1648⟩,⟨(R u52 Z2662 52),(R Z7504 u82 82),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3566⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5116,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 Z1986 101),(R (R Z6747 u7 7) u71 71),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R Z2907 u116 116),Z3824⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4455 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5500,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2341,Z7010,Z2341,Z2341⟩,Z3201⟩,⟨⟨(R u10 Z672 10),(R (R Z4810 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1525,(R Z5870 u56 56),Z1525,Z1525⟩,⟨Z2463,(R (R Z7164 u7 7) u71 71),Z2463,Z2463⟩,Z3352⟩,⟨⟨Z800,(R Z4948 u56 56),Z800,Z800⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6358 u82 82),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7544 u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3620⟩,⟨⟨(R u21 Z1101 21),Z5169,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2059 u72 72) u102 102),Z6792,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,(R u121 Z2944 121),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3982 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,Z5191,Z1106,Z1106⟩,⟨(R u121 Z2093 121),(R Z6800 u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4506,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1329,(R Z5545 u36 36),Z1329,Z1329⟩,⟨(R Z2355 u38 38),(R (R (R Z7054 u7 7) u71 71) u82 82),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3207⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1537,(R Z5974 u82 82),Z1537,Z1537⟩,⟨Z2471,(R (R Z7172 u7 7) u71 71),Z2471,Z2471⟩,Z3372⟩,⟨⟨Z806,Z4957,Z806,Z806⟩,⟨Z1765,(R Z6382 u82 82),Z1765,Z1765⟩,⟨Z2780,Z7654,Z2780,Z2780⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4054,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5367,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u44 Z2175 44),Z6883,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z482 10),(R Z4710 u56 56),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1389 91),(R Z5689 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2388,(R (R Z7077 u7 7) u71 71),Z2388,Z2388⟩,Z3258⟩,⟨⟨Z700,(R (R Z4853 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1564 27),(R (R Z6106 u7 7) u71 71),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z7351,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3447⟩,⟨⟨Z904,(R Z5016 u36 36),Z904,Z904⟩,⟨(R u98 Z1848 98),Z6606,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2817,Z7775,Z2817,Z2817⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4178,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1196 u85 85),Z5402,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2236 44),Z6924,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z570,(R (R Z4757 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1426 91),(R Z5773 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2429,(R (R Z7112 u7 7) u71 71),Z2429,Z2429⟩,(R Z3285 u56 56)⟩,⟨⟨Z725,(R (R Z4883 u8 8) u72 72),Z725,Z725⟩,⟨Z1622,(R (R Z6135 u7 7) u71 71),Z1622,Z1622⟩,⟨Z2632,(R Z7406 u82 82),Z2632,Z2632⟩,Z3517⟩,⟨⟨Z989,(R Z5051 u56 56),Z989,Z989⟩,⟨(R u101 Z1903 101),(R (R Z6732 u7 7) u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2887,Z3795⟩⟩,⟨⟨⟨Z187,Z4342,Z187,Z187⟩,⟨Z1245,Z5452,Z1245,Z1245⟩,⟨(R u101 Z2304 101),Z6974,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3180⟩,⟨⟨Z628,(R (R Z4793 u8 8) u72 72),Z628,Z628⟩,⟨Z1501,Z5820,Z1501,Z1501⟩,⟨Z2445,(R (R Z7143 u7 7) u71 71),Z2445,Z2445⟩,Z3313⟩,⟨⟨Z777,Z4904,Z777,Z777⟩,⟨Z1654,Z6246,Z1654,Z1654⟩,⟨Z2700,(R Z7513 u82 82),Z2700,Z2700⟩,Z3579⟩,⟨⟨(R u21 Z1057 21),Z5126,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2011,Z6774,Z2011,Z2011⟩,(R u121 Z2931 121),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3998 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1110,Z5316,Z1110,Z1110⟩,⟨(R u121 Z2106 121),(R Z6805 u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4546,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R (R Z1358 u74 74) u82 82),Z5574,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2361,(R (R Z7060 u7 7) u71 71),Z2361,Z2361⟩,Z3211⟩,⟨⟨Z681,(R (R Z4832 u8 8) u72 72),Z681,Z681⟩,⟨Z1542,Z6018,Z1542,Z1542⟩,⟨Z2481,(R Z7308 u82 82),Z2481,Z2481⟩,Z3378⟩,⟨⟨Z819,Z4963,Z819,Z819⟩,⟨(R Z1789 u36 36),Z6450,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2786,Z7661,Z2786,Z2786⟩,Z3665⟩⟩,⟨⟨⟨Z35,Z4078,Z35,Z35⟩,⟨Z1148,(R Z5376 u36 36),Z1148,Z1148⟩,⟨Z2214,(R (R Z6889 u7 7) u71 71),Z2214,Z2214⟩,(R Z3100 u116 116)⟩,⟨⟨(R u91 Z541 91),(R (R Z4735 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1393 91),Z5725,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2403,(R (R (R Z7083 u7 7) u71 71) u82 82),Z2403,Z2403⟩,Z3263⟩,⟨⟨Z707,(R (R Z4858 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1584 91),(R (R (R Z6113 u7 7) u71 71) u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2542 52),Z7368,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3469⟩,⟨⟨Z909,Z5022,Z909,Z909⟩,⟨(R u37 Z1878 37),Z6622,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2830 u56 56),Z7789,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4226,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5416,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6937,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4765 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1430 91),(R (R Z5779 u36 36) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2433,(R (R Z7117 u7 7) u71 71),Z2433,Z2433⟩,Z3294⟩,⟨⟨(R Z750 u7 7),(R (R Z4888 u8 8) u72 72),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1628,(R (R Z6139 u7 7) u71 71),Z1628,Z1628⟩,⟨(R Z2642 u116 116),Z7459,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3524⟩,⟨⟨(R u52 Z1005 52),Z5073,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1960 37),(R (R Z6737 u7 7) u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2894,Z3813⟩⟩,⟨⟨⟨Z191,Z4374,Z191,Z191⟩,⟨(R Z1253 u72 72),Z5476,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2313 101),Z6986,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3194⟩,⟨⟨(R Z643 u5 5),(R (R Z4797 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1511,(R Z5833 u56 56),Z1511,Z1511⟩,⟨Z2449,(R (R Z7149 u7 7) u71 71),Z2449,Z2449⟩,Z3317⟩,⟨⟨Z783,Z4910,Z783,Z783⟩,⟨Z1658,Z6292,Z1658,Z1658⟩,⟨(R u101 Z2729 101),(R Z7533 u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3599⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5140,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6779 u82 82),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2936 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4014 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z5327,Z1114,Z1114⟩,⟨(R u10 Z2124 10),Z6837,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z450 65),Z4610,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),Z5625,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,(R (R Z7066 u7 7) u71 71),Z2371,Z2371⟩,Z3239⟩,⟨⟨Z685,(R (R Z4836 u8 8) u72 72),Z685,Z685⟩,⟨Z1549,(R Z6046 u82 82),Z1549,Z1549⟩,⟨Z2485,(R Z7315 u82 82),Z2485,Z2485⟩,Z3415⟩,⟨⟨(R Z827 u72 72),Z4979,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1801,Z6470,Z1801,Z1801⟩,⟨Z2794,Z7675,Z2794,Z2794⟩,Z3683⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4110,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1155,Z5382,Z1155,Z1155⟩,⟨(R Z2221 u108 108),(R (R Z6895 u7 7) u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),(R (R Z4742 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),(R Z5761 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2412,(R (R (R Z7089 u7 7) u71 71) u82 82),Z2412,Z2412⟩,Z3268⟩,⟨⟨Z717,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z717,Z717⟩,⟨(R u91 Z1591 91),(R (R Z6121 u7 7) u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2559,Z7375,Z2559,Z2559⟩,Z3475⟩,⟨⟨(R u91 Z964 91),(R Z5032 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1883 37),Z6678,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2839,Z7809,Z2839,Z2839⟩,Z3747⟩⟩,⟨⟨⟨Z141,Z4254,Z141,Z141⟩,⟨Z1206,(R Z5427 u56 56),Z1206,Z1206⟩,⟨(R u37 Z2278 37),Z6945,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3166⟩,⟨⟨Z608,(R (R (R Z4780 u8 8) u56 56) u72 72),Z608,Z608⟩,⟨Z1476,(R Z5786 u36 36),Z1476,Z1476⟩,⟨Z2437,(R (R Z7123 u7 7) u71 71),Z2437,Z2437⟩,Z3303⟩,⟨⟨Z757,(R (R (R Z4894 u8 8) u56 56) u72 72),Z757,Z757⟩,⟨Z1642,(R (R Z6152 u7 7) u71 71),Z1642,Z1642⟩,⟨(R u52 Z2649 52),Z7477,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3546⟩,⟨⟨Z1032,Z5097,Z1032,Z1032⟩,⟨(R u37 Z1972 37),(R (R Z6743 u7 7) u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2901,Z3820⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4414,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5489,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),Z7004,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3198⟩,⟨⟨Z669,(R (R Z4804 u8 8) u72 72),Z669,Z669⟩,⟨Z1518,(R Z5857 u56 56),Z1518,Z1518⟩,⟨(R u44 Z2453 44),(R (R Z7160 u7 7) u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3326⟩,⟨⟨Z796,Z4941,Z796,Z796⟩,⟨(R u98 Z1753 98),Z6318,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u101 Z2740 101),(R Z7538 u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3614⟩,⟨⟨(R u21 Z1098 21),(R Z5150 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2045,Z6788,Z2045,Z2045⟩,(R u121 Z2941 121),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,Z5334,Z1137,Z1137⟩,⟨(R u98 Z2160 98),Z6871,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u10 Z475 10),(R Z4659 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1384 91),(R Z5643 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2379 u102 102),(R (R Z7071 u7 7) u71 71),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3247⟩,⟨⟨(R u10 Z689 10),(R (R Z4846 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1554 27),Z6070,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),Z7338,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z5005,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R Z1814 u97 97),Z6572,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2803 u102 102),Z7703,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3692⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4142,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1173 u7 7),(R Z5393 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2229 44),(R (R Z6900 u7 7) u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z558 91),(R (R Z4750 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R Z5769 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,(R (R (R Z7094 u7 7) u71 71) u82 82),Z2418,Z2418⟩,Z3276⟩,⟨⟨Z721,(R (R (R Z4872 u8 8) u56 56) u72 72),Z721,Z721⟩,⟨(R u91 Z1598 91),(R (R Z6125 u7 7) u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z7391,Z2594,Z2594⟩,Z3493⟩,⟨⟨(R u91 Z977 91),(R Z5038 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),Z6719,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2855,Z7836,Z2855,Z2855⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4318,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1236,(R Z5439 u56 56),Z1236,Z1236⟩,⟨(R u37 Z2291 37),(R Z6953 u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3174⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4787 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1496,(R Z5798 u56 56),Z1496,Z1496⟩,⟨(R u44 Z2441 44),(R (R Z7137 u7 7) u71 71),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3309⟩,⟨⟨Z773,(R (R (R Z4900 u8 8) u56 56) u72 72),Z773,Z773⟩,⟨Z1650,(R (R Z6163 u7 7) u71 71),Z1650,Z1650⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R Z7506 u82 82),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3572⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5119,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 Z1987 101),(R Z6765 u82 82),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R Z2908 u116 116),Z3825⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4458,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1307,(R Z5503 u56 56),Z1307,Z1307⟩,⟨(R Z2350 u38 38),Z7011,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3203⟩,⟨⟨Z673,(R (R Z4815 u8 8) u72 72),Z673,Z673⟩,⟨Z1526,(R Z5871 u56 56),Z1526,Z1526⟩,⟨Z2464,(R (R Z7165 u7 7) u71 71),Z2464,Z2464⟩,Z3353⟩,⟨⟨(R Z801 u8 8),Z4949,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z6366 u82 82),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7554 u82 82),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3642⟩,⟨⟨(R u21 Z1102 21),(R Z5174 u56 56),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2060 u72 72) u102 102),(R Z6794 u82 82),(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,(R u121 Z2945 121),Z3888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3986 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1107,Z5196,Z1107,Z1107⟩,⟨(R u121 Z2096 121),(R Z6801 u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4526,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R Z1354 u74 74) u82 82),(R Z5546 u36 36),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2356,(R (R Z7056 u7 7) u71 71),Z2356,Z2356⟩,Z3208⟩,⟨⟨(R u10 Z678 10),(R (R Z4826 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1538,Z5982,Z1538,Z1538⟩,⟨Z2475,Z7296,Z2475,Z2475⟩,Z3373⟩,⟨⟨Z810,Z4959,Z810,Z810⟩,⟨(R Z1786 u36 36),(R Z6390 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2781,Z7655,Z2781,Z2781⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u85 85),(R Z5369 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2177 44),(R (R Z6885 u7 7) u71 71),(R u44 Z2177 44),(R u44 Z2177 44)⟩,(R u52 (R u44 Z3066 44) 52)⟩,⟨⟨(R u10 Z484 10),(R Z4714 u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1390 91),Z5705,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2389,(R (R Z7079 u7 7) u71 71),Z2389,Z2389⟩,Z3259⟩,⟨⟨Z701,(R (R (R Z4855 u8 8) u56 56) u72 72),Z701,Z701⟩,⟨(R u27 Z1565 27),(R (R Z6108 u7 7) u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2532 121),Z7362,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3449⟩,⟨⟨Z905,(R (R Z5017 u36 36) u56 56),Z905,Z905⟩,⟨Z1851,Z6610,Z1851,Z1851⟩,⟨Z2824,Z7782,Z2824,Z2824⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4182,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z5404 u56 56),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 Z2239 44),Z6926,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u44 Z574 44),(R (R Z4760 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1427 91),(R Z5774 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2430,(R (R Z7113 u7 7) u71 71),Z2430,Z2430⟩,(R Z3289 u56 56)⟩,⟨⟨Z727,(R (R (R Z4885 u8 8) u56 56) u72 72),Z727,Z727⟩,⟨Z1623,(R (R Z6136 u7 7) u71 71),Z1623,Z1623⟩,⟨Z2633,Z7426,Z2633,Z2633⟩,Z3519⟩,⟨⟨Z990,(R Z5053 u56 56),Z990,Z990⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z6733 u7 7) u71 71),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,Z2888,Z3799⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4354 u56 56),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1248 u72 72),(R Z5465 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2307 101),Z6976,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3187⟩,⟨⟨(R Z639 u5 5),(R (R Z4794 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1504,Z5822,Z1504,Z1504⟩,⟨(R u44 Z2446 44),(R (R Z7144 u7 7) u71 71),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3314⟩,⟨⟨Z778,Z4905,Z778,Z778⟩,⟨Z1655,Z6262,Z1655,Z1655⟩,⟨(R u37 Z2703 37),(R Z7519 u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3591⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5131,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6776,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2932 121),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4002 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1111,Z5318,Z1111,Z1111⟩,⟨(R u121 Z2109 121),Z6821,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4562 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1377 27),(R Z5577 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2362,(R (R Z7062 u7 7) u71 71),Z2362,Z2362⟩,Z3219⟩,⟨⟨(R u10 Z682 10),(R (R Z4833 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1546,(R (R Z6030 u7 7) u71 71),Z1546,Z1546⟩,⟨(R Z2482 u108 108),(R Z7309 u82 82),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3380⟩,⟨⟨Z822,Z4964,Z822,Z822⟩,⟨Z1797,Z6458,Z1797,Z1797⟩,⟨Z2788,Z7662,Z2788,Z2788⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1149 21),(R Z5377 u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2217 u108 108),(R (R Z6890 u7 7) u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z544 91),(R (R Z4738 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,Z5736,Z1394,Z1394⟩,⟨Z2404,(R (R (R Z7084 u7 7) u71 71) u82 82),Z2404,Z2404⟩,Z3264⟩,⟨⟨Z711,(R (R (R Z4860 u8 8) u36 36) u72 72),Z711,Z711⟩,⟨(R u91 Z1585 91),(R (R (R Z6114 u7 7) u71 71) u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2548,Z7369,Z2548,Z2548⟩,Z3470⟩,⟨⟨(R u27 Z941 27),(R Z5025 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),Z6624,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2833,Z7796,Z2833,Z2833⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4242,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,Z5420,Z1201,Z1201⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6938,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4766 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1447,(R Z5780 u36 36),Z1447,Z1447⟩,⟨Z2434,(R (R Z7119 u7 7) u71 71),Z2434,Z2434⟩,Z3298⟩,⟨⟨Z751,(R (R Z4889 u8 8) u72 72),Z751,Z751⟩,⟨Z1629,(R (R Z6140 u7 7) u71 71),Z1629,Z1629⟩,⟨(R Z2644 u116 116),Z7462,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3525⟩,⟨⟨(R u52 Z1008 52),Z5076,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1961 37),(R (R Z6739 u7 7) u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2895,Z3814⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4378,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5477 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),Z6990,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3195⟩,⟨⟨Z665,(R (R Z4798 u8 8) u72 72),Z665,Z665⟩,⟨Z1512,(R Z5847 u56 56),Z1512,Z1512⟩,⟨Z2450,(R (R Z7150 u7 7) u71 71),Z2450,Z2450⟩,Z3319⟩,⟨⟨Z784,Z4914,Z784,Z784⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6294 u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2732 101),(R Z7534 u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3601⟩,⟨⟨Z1095,Z5141,Z1095,Z1095⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6781,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2938 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4018 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1115,Z5328,Z1115,Z1115⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6853,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z455 u74 74),Z4622,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1381 91),(R Z5628 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,(R (R Z7067 u7 7) u71 71),Z2374,Z2374⟩,Z3240⟩,⟨⟨Z686,(R (R Z4838 u8 8) u72 72),Z686,Z686⟩,⟨Z1550,Z6054,Z1550,Z1550⟩,⟨(R Z2486 u108 108),(R Z7317 u82 82),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3417⟩,⟨⟨(R Z828 u72 72),Z4995,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1811,Z6482,Z1811,Z1811⟩,⟨Z2797,Z7676,Z2797,Z2797⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1157,Z5383,Z1157,Z1157⟩,⟨(R u44 Z2224 44),(R (R Z6896 u7 7) u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4744 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),(R Z5763 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,(R (R (R Z7090 u7 7) u71 71) u82 82),Z2414,Z2414⟩,Z3270⟩,⟨⟨(R Z718 u74 74),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1592 91),(R (R Z6122 u7 7) u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2573 98),Z7376,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3488⟩,⟨⟨(R u91 Z967 91),Z5033,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),Z6706,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2840,Z7810,Z2840,Z2840⟩,Z3749⟩⟩,⟨⟨⟨Z149,(R Z4274 u36 36),Z149,Z149⟩,⟨(R (R Z1224 u8 8) u56 56),Z5429,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2281 37),(R Z6947 u82 82),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3167⟩,⟨⟨(R Z612 u74 74),(R (R Z4784 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1483,Z5789,Z1483,Z1483⟩,⟨Z2438,(R (R Z7125 u7 7) u71 71),Z2438,Z2438⟩,Z3304⟩,⟨⟨Z760,(R (R Z4895 u8 8) u72 72),Z760,Z760⟩,⟨Z1646,(R (R Z6158 u7 7) u71 71),Z1646,Z1646⟩,⟨(R u52 Z2651 52),(R Z7501 u82 82),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3547⟩,⟨⟨(R Z1036 u82 82),Z5101,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1983 u7 7),(R (R Z6745 u7 7) u71 71),(R Z1983 u7 7),(R Z1983 u7 7)⟩,Z2905,Z3821⟩⟩,⟨⟨⟨Z247,Z4423,Z247,Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5490 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,Z7006,Z2325,Z2325⟩,Z3199⟩,⟨⟨Z670,(R (R Z4807 u8 8) u72 72),Z670,Z670⟩,⟨Z1521,(R Z5863 u56 56),Z1521,Z1521⟩,⟨(R u44 Z2454 44),(R (R Z7161 u7 7) u71 71),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3341⟩,⟨⟨(R Z798 u8 8),(R Z4942 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u98 Z1754 98),Z6326,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2748 u85 85),(R Z7540 u82 82),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3618⟩,⟨⟨(R u21 Z1099 21),(R Z5152 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2054,Z6790,Z2054,Z2054⟩,(R u121 Z2942 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4038 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,Z5337,Z1141,Z1141⟩,⟨(R (R Z2166 u74 74) u108 108),Z6872,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 Z478 10),Z4662,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1385 91),Z5644,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2380 u102 102),(R (R Z7073 u7 7) u71 71),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3251⟩,⟨⟨(R u10 Z690 10),(R (R Z4847 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1558 27),Z6084,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2519 121),Z7341,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3443⟩,⟨⟨Z896,Z5011,Z896,Z896⟩,⟨(R Z1815 u97 97),Z6578,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2804 u102 102),Z7770,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3694⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4146,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1181,Z5394,Z1181,Z1181⟩,⟨(R u44 Z2230 44),Z6917,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z560,(R (R Z4752 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1423 91),(R (R Z5770 u36 36) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2420,(R (R Z7107 u7 7) u71 71),Z2420,Z2420⟩,Z3277⟩,⟨⟨(R Z722 u74 74),(R (R Z4873 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1606,(R (R Z6126 u7 7) u71 71),Z1606,Z1606⟩,⟨(R u52 Z2597 52),Z7396,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3495⟩,⟨⟨(R u91 Z980 91),Z5039,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1897 101),Z6722,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2856,Z3756⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4322,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1238,Z5443,Z1238,Z1238⟩,⟨(R u37 Z2294 37),(R Z6956 u82 82),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3175⟩,⟨⟨(R Z616 u108 108),(R (R Z4788 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1498 u85 85),Z5799,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2442 44),(R (R Z7139 u7 7) u71 71),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3310⟩,⟨⟨(R Z774 u71 71),(R (R Z4901 u8 8) u72 72),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1651,(R (R Z6164 u7 7) u71 71),Z1651,Z1651⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R Z7507 u82 82),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3574⟩,⟨⟨(R Z1040 u116 116),Z5120,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1995 101),Z6767,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2910 u116 116),Z3833⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4470,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u10 Z1319 10),(R Z5505 u56 56),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R Z2351 u38 38),Z7014,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3204⟩,⟨⟨Z674,(R (R (R Z4816 u8 8) u36 36) u72 72),Z674,Z674⟩,⟨Z1530,(R (R Z5958 u7 7) u71 71),Z1530,Z1530⟩,⟨Z2465,(R (R Z7166 u7 7) u71 71),Z2465,Z2465⟩,Z3355⟩,⟨⟨(R Z802 u8 8),Z4951,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6368 u82 82),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7559 u82 82),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3644⟩,⟨⟨(R u21 Z1103 21),Z5184,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z2061 u72 72) u102 102),(R Z6795 u82 82),(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,(R u57 Z2947 57),Z3891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3987 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,Z5205,Z1108,Z1108⟩,⟨(R u121 Z2100 121),(R Z6803 u82 82),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z298 u102 102),(R Z4538 u56 56),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1356 u74 74),(R Z5548 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2358,(R (R Z7057 u7 7) u71 71),Z2358,Z2358⟩,Z3209⟩,⟨⟨Z679,(R (R Z4827 u8 8) u72 72),Z679,Z679⟩,⟨Z1540,Z5998,Z1540,Z1540⟩,⟨Z2476,Z7299,Z2476,Z2476⟩,Z3375⟩,⟨⟨Z815,Z4961,Z815,Z815⟩,⟨(R Z1787 u36 36),(R Z6394 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2783,Z7657,Z2783,Z2783⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z5374 u36 36),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2207,(R (R Z6886 u7 7) u71 71),Z2207,Z2207⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨(R u10 Z485 10),Z4722,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1391 91),(R Z5714 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2392,(R (R Z7080 u7 7) u71 71),Z2392,Z2392⟩,Z3260⟩,⟨⟨Z705,(R (R Z4856 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1571 27),(R (R Z6110 u7 7) u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2537 u97 97),Z7365,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3463⟩,⟨⟨Z906,(R Z5018 u36 36),Z906,Z906⟩,⟨(R u98 Z1857 98),Z6612,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2827 u56 56),Z7784,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4210,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z5408 u56 56),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 Z2242 44),Z6934,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z576 10),(R (R Z4761 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1428 91),(R (R Z5775 u36 36) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2431,(R (R Z7115 u7 7) u71 71),Z2431,Z2431⟩,(R Z3290 u56 56)⟩,⟨⟨Z728,(R (R Z4886 u8 8) u72 72),Z728,Z728⟩,⟨Z1626,(R (R Z6137 u7 7) u71 71),Z1626,Z1626⟩,⟨Z2639,Z7438,Z2639,Z2639⟩,Z3521⟩,⟨⟨Z1001,Z5060,Z1001,Z1001⟩,⟨Z1958,(R (R (R Z6734 u7 7) u71 71) u82 82),Z1958,Z1958⟩,Z2889,Z3810⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4358,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1251 u72 72),(R Z5468 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2310 101),Z6979,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3192⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4795 u8 8) u56 56) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1507,(R Z5824 u56 56),Z1507,Z1507⟩,⟨(R u44 Z2447 44),(R (R Z7146 u7 7) u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3315⟩,⟨⟨Z780,Z4906,Z780,Z780⟩,⟨Z1656,Z6264,Z1656,Z1656⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7520 u82 82),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3596⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5135,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6777,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2933 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4006 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1112,Z5321,Z1112,Z1112⟩,⟨(R Z2112 u97 97),Z6823,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4574 u36 36) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),Z5603,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2367,(R (R Z7063 u7 7) u71 71),Z2367,Z2367⟩,Z3233⟩,⟨⟨(R u10 Z683 10),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1547,(R (R Z6032 u7 7) u71 71),Z1547,Z1547⟩,⟨(R Z2483 u108 108),(R Z7311 u82 82),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3412⟩,⟨⟨(R Z824 u72 72),Z4965,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1799,Z6462,Z1799,Z1799⟩,⟨Z2790,Z7665,Z2790,Z2790⟩,Z3668⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4094,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 Z1150 21),(R (R Z5378 u36 36) u56 56),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z2219 u108 108),(R (R Z6892 u7 7) u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u91 Z546 91),(R (R Z4740 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),(R Z5747 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2409,(R (R (R Z7086 u7 7) u71 71) u82 82),Z2409,Z2409⟩,Z3265⟩,⟨⟨Z712,(R (R (R Z4861 u8 8) u36 36) u72 72),Z712,Z712⟩,⟨(R u91 Z1586 91),(R (R (R Z6115 u7 7) u71 71) u82 82),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2552 52),Z7371,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3471⟩,⟨⟨(R u27 Z947 27),Z5026,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1880 37),Z6626,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2834,Z7803,Z2834,Z2834⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4246,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1202,(R Z5421 u36 36),Z1202,Z1202⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6940,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3155⟩,⟨⟨(R u44 Z585 44),(R (R Z4773 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u21 Z1455 21),(R Z5781 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2435,(R (R Z7120 u7 7) u71 71),Z2435,Z2435⟩,Z3299⟩,⟨⟨Z753,(R (R Z4891 u8 8) u72 72),Z753,Z753⟩,⟨Z1635,(R (R Z6146 u7 7) u71 71),Z1635,Z1635⟩,⟨(R Z2645 u116 116),Z7467,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3539⟩,⟨⟨(R u52 Z1009 52),(R Z5084 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1969 37),(R (R Z6740 u7 7) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2899,Z3816⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4406 u56 56),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5478,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),Z7001,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3196⟩,⟨⟨Z666,(R (R Z4799 u8 8) u72 72),Z666,Z666⟩,⟨Z1513,Z5851,Z1513,Z1513⟩,⟨Z2451,(R (R Z7151 u7 7) u71 71),Z2451,Z2451⟩,Z3321⟩,⟨⟨Z787,Z4938,Z787,Z787⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6305,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2734 101),(R Z7536 u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3602⟩,⟨⟨(R u21 Z1096 21),Z5146,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6782,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2939 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4022 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1135,(R Z5330 u36 36),Z1135,Z1135⟩,⟨(R u10 Z2136 10),Z6854,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z471 10),Z4646,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1382 91),(R Z5634 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2376 u102 102),(R (R (R Z7068 u7 7) u71 71) u82 82),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3245⟩,⟨⟨Z687,(R (R Z4843 u8 8) u72 72),Z687,Z687⟩,⟨Z1551,Z6056,Z1551,Z1551⟩,⟨(R Z2487 u108 108),Z7335,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3418⟩,⟨⟨(R Z829 u72 72),Z4999,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1812 u97 97),Z6498,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2800 u102 102),Z7699,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3690⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4130,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1161 21),Z5387,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u44 Z2226 44),(R (R Z6898 u7 7) u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),(R (R Z5764 u36 36) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,(R (R (R Z7092 u7 7) u71 71) u82 82),Z2415,Z2415⟩,Z3271⟩,⟨⟨(R Z719 u74 74),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1596 91),(R (R Z6123 u7 7) u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u98 Z2584 98),Z7385,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3489⟩,⟨⟨(R u91 Z971 91),Z5035,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6713 u7 7) u71 71),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2853,Z7811,Z2853,Z2853⟩,Z3750⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4298 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5436,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2284 37),(R Z6950 u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3172⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4785 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1494 u85 85),(R Z5792 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2439,(R (R Z7126 u7 7) u71 71),Z2439,Z2439⟩,Z3306⟩,⟨⟨(R Z771 u71 71),(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1647,(R (R Z6161 u7 7) u71 71),Z1647,Z1647⟩,⟨(R u52 Z2656 52),(R Z7503 u82 82),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3550⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z5111 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u101 Z1985 101),(R (R Z6746 u7 7) u71 71),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R Z2906 u116 116),Z3823⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4430 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5491,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,Z7008,Z2329,Z2329⟩,Z3200⟩,⟨⟨Z671,(R (R (R Z4809 u8 8) u56 56) u72 72),Z671,Z671⟩,⟨Z1524,(R Z5869 u56 56),Z1524,Z1524⟩,⟨Z2455,(R (R Z7162 u7 7) u71 71),Z2455,Z2455⟩,Z3351⟩,⟨⟨(R Z799 u8 8),Z4947,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u98 Z1758 98),(R Z6354 u82 82),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2753,(R Z7541 u82 82),Z2753,Z2753⟩,Z3619⟩,⟨⟨(R u21 Z1100 21),(R Z5161 u56 56),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2058 u102 102),Z6791,(R Z2058 u102 102),(R Z2058 u102 102)⟩,(R u121 Z2943 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4042 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5339,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2170,Z6873,Z2170,Z2170⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z480 10),Z4666,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1387 91),(R Z5647 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2381 u102 102),(R (R Z7074 u7 7) u71 71),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3252⟩,⟨⟨Z691,(R (R (R Z4849 u8 8) u36 36) u72 72),Z691,Z691⟩,⟨(R u27 Z1559 27),Z6090,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),Z7344,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3445⟩,⟨⟨Z898,(R Z5013 u36 36),Z898,Z898⟩,⟨(R Z1817 u97 97),Z6584,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2805 u102 102),Z7771,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R Z4150 u36 36),Z88,Z88⟩,⟨Z1183,(R Z5399 u56 56),Z1183,Z1183⟩,⟨(R u44 Z2233 44),Z6920,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3136 121)⟩,⟨⟨Z565,(R (R Z4754 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1424 91),(R Z5771 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2421,(R (R Z7109 u7 7) u71 71),Z2421,Z2421⟩,Z3280⟩,⟨⟨(R Z723 u74 74),(R (R (R Z4879 u8 8) u56 56) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1620,(R (R Z6127 u7 7) u71 71),Z1620,Z1620⟩,⟨(R u52 Z2600 52),Z7397,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3496⟩,⟨⟨(R u91 Z982 91),(R Z5043 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1901 101),Z6723,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2857,Z3757⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4330 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1240,Z5447,Z1240,Z1240⟩,⟨(R u37 Z2296 37),(R Z6957 u82 82),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3176⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1499 u85 85),Z5815,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2443,(R (R Z7140 u7 7) u71 71),Z2443,Z2443⟩,Z3311⟩,⟨⟨(R Z775 u71 71),(R (R Z4902 u8 8) u72 72),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1652,(R (R Z6166 u7 7) u71 71),Z1652,Z1652⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R Z7509 u82 82),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,Z3575⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z5123 u56 56),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z1996 101),Z6768,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2911 u116 116),Z3835⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4486,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u10 Z1321 10),(R Z5538 u56 56),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R Z2353 u38 38),Z7030,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3205⟩,⟨⟨Z675,(R (R Z4820 u8 8) u72 72),Z675,Z675⟩,⟨Z1535,(R (R Z5960 u7 7) u71 71),Z1535,Z1535⟩,⟨Z2469,(R (R Z7170 u7 7) u71 71),Z2469,Z2469⟩,Z3357⟩,⟨⟨(R Z803 u8 8),Z4954,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6370 u82 82),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2778 u38 38),Z7640,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3645⟩,⟨⟨(R u21 Z1104 21),(R Z5187 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2063 u72 72) u102 102),(R Z6797 u82 82),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,(R u57 Z2953 57),(R (R Z3974 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29337 ok29337)
