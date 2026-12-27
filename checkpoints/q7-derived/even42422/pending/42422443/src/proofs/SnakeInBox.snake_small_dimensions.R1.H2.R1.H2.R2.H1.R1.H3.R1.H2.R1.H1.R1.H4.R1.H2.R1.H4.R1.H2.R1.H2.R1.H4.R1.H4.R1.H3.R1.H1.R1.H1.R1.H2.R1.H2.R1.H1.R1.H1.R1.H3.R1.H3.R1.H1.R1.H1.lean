import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28060 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309953) (lf 1062970465587003462) (lf 155655)) (node (lf 59926672416781) (lf 136355549569144) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 1062947927477813256) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 129749620097036) (lf 8121131093) (lf 8121131093))) (node (node (lf 9961593105863866925062) (lf 131954482839580) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 417827) (lf 123158725263456) (lf 417827) (lf 417827)) (node (lf 12839366271999406669852) (lf 999897533902471194) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 69827243532351) (lf 738668409583337486) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 1269787) (lf 878300895061114926) (lf 1269787) (lf 1269787)) (node (lf 12550840477) (lf 1080981568782778396) (lf 12550840477) (lf 12550840477)) (node (lf 15906676963) (lf 107764152582212) (lf 15906676963) (lf 15906676963)) (node (lf 3440927) (lf 13153894432) (lf 3440927) (lf 3440927))) (node (node (lf 1351717) (lf 131954483134528) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1135039059036438572) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639370194860933164) (lf 792708304429383688) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3473749) (lf 1062939680603734052) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 107215269789760) (lf 129750962896976) (lf 1597579)) (node (lf 97318524477583) (lf 109961632940060) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711868629) (lf 1466380) (lf 16711868629) (lf 16711868629)) (node (lf 16443416757) (lf 655372) (lf 16443416757) (lf 16443416757))) (node (node (lf 1204243) (lf 1008893187278503966) (lf 1204243) (lf 1204243)) (node (lf 516153) (lf 131956697333860) (lf 516153) (lf 516153)) (node (lf 69825364418591) (lf 5369126944) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023611969) (lf 999877188910628878) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 51129505521677) (lf 1116999921649516590) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671697354908) (lf 9150359766565317345310) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 61029808136231) (lf 130849266253875) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408175) (lf 1062957271447273504) (lf 3408175) (lf 3408175))) (node (node (lf 8412526040113757855906) (lf 16107765771) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794255) (lf 1080987068756918336) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 9127460872) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3318163) (lf 14764703814) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 138551552508028) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622121) (lf 109962438246440) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950489) (lf 130853897093132) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 5369282572) (lf 2056315) (lf 2056315))) (node (node (lf 954862087519273106) (lf 878307491728326696) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 2023591) (lf 8264852999531353325596) (lf 2023591) (lf 2023591)) (node (lf 9371954918370892693662) (lf 990890335318802468) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3514795) (lf 96767358402586) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550765582) (lf 1116999922052169780) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953575599) (lf 9298167911833444024360) (lf 12953575599) (lf 12953575599)) (node (lf 16712081637) (lf 1112511168515915868) (lf 16712081637) (lf 16712081637)) (node (lf 3473719) (lf 120954869743648) (lf 3473719) (lf 3473719))) (node (node (lf 11745419399) (lf 1135023667417153620) (lf 11745419399) (lf 11745419399)) (node (lf 5436465167) (lf 8412724220483030745172) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762366017742) (lf 74775381278728) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3244397) (lf 882802289357127728) (lf 3244397) (lf 3244397)))) (node (node (node (lf 7379382255801213173892) (lf 1008913529116033048) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766673) (lf 1008901983707070510) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853203) (lf 999897533097164814) (lf 14832853203) (lf 14832853203)) (node (lf 70926889607261) (lf 1071978764487606284) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 14429708439) (lf 878300894926897196) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 9150359765465805717532) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 16577691740) (lf 6913040483) (lf 6913040483)) (node (lf 3260687) (lf 1062934181703188506) (lf 3260687) (lf 3260687))) (node (node (lf 35736342749209) (lf 1116999922454822970) (lf 35736342749209) (lf 35736342749209)) (node (lf 565315) (lf 8412670155297269645356) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 990866690986311688) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 8117450188125295378468) (lf 3342661) (lf 3342661))) (node (node (lf 97318121824393) (lf 1117015862219309152) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107603027) (lf 1144052859924365436) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 882790193923571724) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3424633) (lf 999906875724578884) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 9518817198302440800262) (lf 86871083409438) (lf 122054381387846) (lf 9518817198302440800262)) (node (lf 130304007577765) (lf 139654084452478) (lf 130304007577765) (lf 130304007577765)) (node (lf 2007253) (lf 135799215603724) (lf 2007253) (lf 2007253)) (node (lf 8389566517) (lf 792723697592205324) (lf 8389566517) (lf 8389566517))) (node (node (lf 113810124972175) (lf 1144021518205829148) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466531) (lf 1008922874427998292) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 135800692178976) (lf 139103322218653) (lf 139103322218653)) (node (lf 140204578824383) (lf 120955809267726) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 85231410240267290920763402) (lf 878307492130979886) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953493677) (lf 9371954881531346681884) (lf 12953493677) (lf 12953493677)) (node (lf 125909316706469) (lf 999906881429028932) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277089) (lf 14898937888) (lf 3277089) (lf 3277089))) (node (node (lf 29140078370853) (lf 1135014321366990912) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495625) (lf 9372080991117006307372) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091627) (lf 999873890375434248) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424599) (lf 120958090969136) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 116561319952468) (lf 1071986462277091436) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 1116978479159509020) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101255833) (lf 107764152565772) (lf 15101255833) (lf 15101255833)) (node (lf 974935) (lf 15972810764) (lf 974935) (lf 974935))) (node (node (lf 1269907) (lf 1134993976845107230) (lf 1269907) (lf 1269907)) (node (lf 1515699) (lf 138554572406908) (lf 1515699) (lf 1515699)) (node (lf 140202833862875) (lf 129750358917152) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926620958785) (lf 990869989521752078) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 14832345243) (lf 837768496066019380) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 1080987066475216926) (lf 1564735) (lf 1564735)) (node (lf 15504007335) (lf 135804450734160) (lf 15504007335) (lf 15504007335)) (node (lf 3178801) (lf 120952453644320) (lf 3178801) (lf 3178801))) (node (node (lf 8412526040113757855876) (lf 136352865214584) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925315) (lf 1026937276695609428) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 7231916385199915925512) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391845) (lf 1048646) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10134610055) (lf 756688309610414104) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474381430824) (lf 810742500590780460) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1117015867253227672) (lf 16576937996) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615675) (lf 130849266253836) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 1008913530189774888) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 6862945485923151052828) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329693) (lf 12013928496) (lf 70925010329693) (lf 70925010329693)) (node (lf 3211529) (lf 129752707727386) (lf 3211529) (lf 3211529))) (node (node (lf 122606218076303) (lf 1144021519816441908) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 8412553061706957799468) (lf 17114325179) (lf 17114325179)) (node (lf 16711983273) (lf 1071977669606621276) (lf 16711983273) (lf 16711983273)) (node (lf 3391803) (lf 96768029491236) (lf 3391803) (lf 3391803))) (node (node (lf 1384489) (lf 131955758227542) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 1135039061720793172) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 693632409685573644) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3285391) (lf 990888681219342384) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7379454317793767399556) (lf 1134990678310223896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132504104607913) (lf 109963243552820) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846151899) (lf 806234503587856410) (lf 16846151899) (lf 16846151899)) (node (lf 14020088513050675347548) (lf 130850474541068) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18143619768329) (lf 1008900883859898412) (lf 18143619768329) (lf 18143619768329)) (node (lf 9150449853405299277976) (lf 1080966175619760156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15369789603) (lf 15972810803) (lf 15369789603) (lf 15369789603)) (node (lf 3522835) (lf 8707854079378573721626) (lf 3522835) (lf 3522835))) (node (node (lf 53328528777241) (lf 109964048818240) (lf 53328528777241) (lf 53328528777241)) (node (lf 1859779) (lf 8265105209906579554348) (lf 1859779) (lf 1859779)) (node (lf 8255299691) (lf 74775380721672) (lf 8255299691) (lf 8255299691)) (node (lf 3342663) (lf 999889283538534436) (lf 3342663) (lf 3342663))) (node (node (lf 97318121808009) (lf 1144037459983581280) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430134419) (lf 98415417589768) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 999883785980035084) (lf 2007219) (lf 2007219)) (node (lf 3187075) (lf 999906875724660804) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 94567664803884) (lf 999920069864292432) (lf 1335429)) (node (lf 1433647) (lf 1144050657881211000) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 12012748812) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 990882084149297164) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842271574581174410) (lf 783713205909569566) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11363716797751741530148) (lf 1008923973939626070) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9298167940976811344028) (lf 2023456) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1148555360443547838) (lf 8707655914397899292686) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6862900449933387776138) (lf 1008901983371526190) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980123821) (lf 1144046257217454108) (lf 16980123821) (lf 16980123821)) (node (lf 16443547845) (lf 5369282611) (lf 16443547845) (lf 16443547845)) (node (lf 3375401) (lf 882802288551657504) (lf 3375401) (lf 3375401))) (node (node (lf 10773132750418941878306) (lf 116561655914580) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 876635) (lf 9298113871936450363438) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 90169080578056) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391835) (lf 13153910852) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1351813) (lf 125353990381668) (lf 1351813) (lf 1351813)) (node (lf 1071961176731410598) (lf 954849992085504030) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101239497) (lf 16576544780) (lf 15101239497) (lf 15101239497)) (node (lf 2023639) (lf 990888681219162124) (lf 2023639) (lf 2023639))) (node (node (lf 12147957907) (lf 774711504212951080) (lf 12147957907) (lf 12147957907)) (node (lf 2023609) (lf 1144052853481914492) (lf 2023609) (lf 2023609)) (node (lf 140202833862815) (lf 11006271524) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162371) (lf 738675003700281370) (lf 3162371) (lf 3162371))) (node (node (lf 18144022454287) (lf 1008905281906409524) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523358271) (lf 1080958479843557416) (lf 8523358271) (lf 8523358271)) (node (lf 16711999717) (lf 129750358917200) (lf 16711999717) (lf 16711999717)) (node (lf 3391797) (lf 120952453726240) (lf 3391797) (lf 3391797))) (node (node (lf 6912548903) (lf 139651400097918) (lf 6912548903) (lf 6912548903)) (node (lf 8634058124478226382986) (lf 131956429357152) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503584176538449985582) (lf 8117450172732132589576) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3359079) (lf 15972810832) (lf 3359079) (lf 3359079)))) (node (node (node (lf 145137145552902) (lf 810731505138958360) (lf 145137145552902) (lf 145137145552902)) (node (lf 132503030849709) (lf 963864887921655852) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 12013649934) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 129749620490252) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 131952670761000) (lf 5838659603) (lf 5838659603)) (node (lf 4362543129) (lf 9150341751067296202780) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329633) (lf 573491) (lf 70925010329633) (lf 70925010329633)) (node (lf 3195149) (lf 8707655920994969059354) (lf 3195149) (lf 3195149))) (node (node (lf 999886538786652302) (lf 954865384912748602) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 9371783753541599313964) (lf 1581121) (lf 1581121)) (node (lf 16174882985) (lf 1071978764487606323) (lf 16174882985) (lf 16174882985)) (node (lf 3522875) (lf 120957285662756) (lf 3522875) (lf 3522875))) (node (node (lf 31338833158153) (lf 1144031962425442390) (lf 31338833158153) (lf 31338833158153)) (node (lf 14966972559) (lf 9298185957018279116896) (lf 14966972559) (lf 14966972559)) (node (lf 16175194289) (lf 882783596853706764) (lf 16175194289) (lf 16175194289)) (node (lf 3391859) (lf 990888681219424304) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1171595) (lf 878294296783290396) (lf 1171595) (lf 1171595)) (node (lf 8855301943827497320616) (lf 1135009370343440442) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1810525) (lf 84667093377050) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 9529720846) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598984) (lf 131954482970668) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819325083) (lf 8265006121918684200988) (lf 12819325083) (lf 12819325083)) (node (lf 59930162520133) (lf 1112496871911751728) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473689) (lf 792723697592205344) (lf 3473689) (lf 3473689))) (node (node (lf 10625756967207516225564) (lf 963877535526600768) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 178127595151426) (lf 8412724198492798189612) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846266603) (lf 8117206978352254140424) (lf 16846266603) (lf 16846266603)) (node (lf 3211601) (lf 990882084149657636) (lf 3211601) (lf 3211601))) (node (node (lf 101716705222793) (lf 1135032463510175844) (lf 101716705222793) (lf 101716705222793)) (node (lf 64327672045637) (lf 12013600776) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056371) (lf 90162369658892) (lf 2056371) (lf 2056371)) (node (lf 3416479) (lf 990899678751719492) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 107214464483380) (lf 1062971565098647632) (lf 1335431)) (node (lf 61027123585039) (lf 711654512695427100) (lf 61027123585039) (lf 61027123585039)) (node (lf 14967038103) (lf 98417296834572) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 90168543707148) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731948680) (lf 878307491057238046) (lf 9731948680) (lf 9731948680)) (node (lf 1515701) (lf 131956428898400) (lf 1515701) (lf 1515701)) (node (lf 1826911) (lf 135802839924768) (lf 1826911) (lf 1826911)) (node (lf 70927023841377) (lf 8117450176030667472910) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1286173) (lf 1035935128356700206) (lf 1286173) (lf 1286173)) (node (lf 16980025501) (lf 7822194193255813709854) (lf 16980025501) (lf 16980025501)) (node (lf 130307497435301) (lf 120954265763910) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506473) (lf 107756837699616) (lf 3506473) (lf 3506473))) (node (node (lf 99517413531813) (lf 123158725681248) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794253) (lf 1144024268595511348) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167084) (lf 8117306057544056471560) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342685) (lf 129755526299716) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1006706695) (lf 16107724944) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664227982) (lf 1116979578671136798) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295834777) (lf 122057803939852) (lf 14295834777) (lf 14295834777)) (node (lf 1693419988264583224) (lf 999906875724562444) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14295670937) (lf 878300894658461736) (lf 14295670937) (lf 14295670937)) (node (lf 1564839) (lf 8265006119719660945432) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194702) (lf 90165322604580) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326211) (lf 90170288537626) (lf 3326211) (lf 3326211))) (node (node (lf 34636831121423) (lf 1035926879670681652) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228243487) (lf 1008916278968844328) (lf 4228243487) (lf 4228243487)) (node (lf 16175128745) (lf 135805658841168) (lf 16175128745) (lf 16175128745)) (node (lf 3522869) (lf 8590589984) (lf 3522869) (lf 3522869))) (node (node (lf 11342766215) (lf 131955624009812) (lf 11342766215) (lf 11342766215)) (node (lf 129757137707204) (lf 1144039663100477540) (lf 129757137707204) (lf 129757137707204)) (node (lf 132507192058031) (lf 990866690986868744) (lf 132507192058031) (lf 132507192058031)) (node (lf 3506535) (lf 130856648556636) (lf 3506535) (lf 3506535)))) (node (node (node (lf 92919001391241) (lf 109964250251288) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751783057) (lf 131952939237420) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241869851) (lf 98415820718094) (lf 6241869851) (lf 6241869851)) (node (lf 17114816731) (lf 1062970465587003404) (lf 17114816731) (lf 17114816731))) (node (node (lf 10268893319) (lf 1135014319756378152) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 7822194192156302082076) (lf 8120639513) (lf 8120639513)) (node (lf 70925010214945) (lf 974928) (lf 70925010214945) (lf 70925010214945)) (node (lf 3326221) (lf 990876586591436826) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140077751713934) (lf 1035930178205564986) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238511067168) (lf 1026930677746794540) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1080990369708572840) (lf 9126903816) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3547567) (lf 792723699739787300) (lf 3547567) (lf 3547567))) (node (node (lf 10920724719606218145800) (lf 1035951072684589152) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 22549241934) (lf 1144046261780856928) (lf 22549241934) (lf 22549241934)) (node (lf 958547) (lf 78073915621388) (lf 958547) (lf 958547)) (node (lf 3539315) (lf 8707854091473201627184) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1206988891270258698) (lf 954870333855924252) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8855301943827363070096) (lf 1116998270368809024) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 68725987057749) (lf 135800021450778) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054703836) (lf 1062927584633028622) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416393353) (lf 1135014320024813612) (lf 12416393353) (lf 12416393353)) (node (lf 12953542829) (lf 8412670146501176623132) (lf 12953542829) (lf 12953542829)) (node (lf 64328208785445) (lf 990888683031461936) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195163) (lf 990882084149297184) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 1026927930309902400) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 9371954890327439704108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792478821) (lf 693629114774667272) (lf 68726792478821) (lf 68726792478821)) (node (lf 3342673) (lf 90168544067620) (lf 3342673) (lf 3342673))) (node (node (lf 6789194545579406164104) (lf 1135033559263707238) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1745107) (lf 74774777298952) (lf 1745107) (lf 1745107)) (node (lf 9224480056518695862450) (lf 4697882636) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3539325) (lf 129749620490310) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 548871) (lf 83572548526104) (lf 1071977664975962182) (lf 548871)) (node (lf 59926403915789) (lf 138554572365948) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810645) (lf 1112518859460280328) (lf 1810645) (lf 1810645)) (node (lf 8121131061) (lf 130849265942540) (lf 8121131061) (lf 8121131061))) (node (node (lf 9961593105864873598986) (lf 1116999920441557020) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 417811) (lf 16107765904) (lf 417811) (lf 417811)) (node (lf 12839492374438441861148) (lf 1062947928685772826) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138711704186634616894) (lf 107761669537806) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 17044376608787) (lf 837765197531136046) (lf 17044376608787) (lf 17044376608787)) (node (lf 16980074677) (lf 9371909845535072895004) (lf 16980074677) (lf 16980074677)) (node (lf 15369789637) (lf 135802839941188) (lf 15369789637) (lf 15369789637)) (node (lf 3490079) (lf 573472) (lf 3490079) (lf 3490079))) (node (node (lf 24741763391523) (lf 1116998270033264704) (lf 24741763391523) (lf 24741763391523)) (node (lf 98531217821735768159698950) (lf 1144046258291195948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441399517228) (lf 74771488571400) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3490133) (lf 107763951239216) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 13422952459) (lf 130850474541136) (lf 1335443)) (node (lf 131403519221927) (lf 954848892573876252) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150809) (lf 974860) (lf 14430150809) (lf 14430150809)) (node (lf 991351) (lf 14764703756) (lf 991351) (lf 991351))) (node (node (lf 5570256915) (lf 131951999672350) (lf 5570256915) (lf 5570256915)) (node (lf 466983) (lf 1135032460087623780) (lf 466983) (lf 466983)) (node (lf 105784551419033653416149022) (lf 16576544800) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590881) (lf 1062927584633339918) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1279072873855819802) (lf 1135002772938129454) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1135012671697289372) (lf 9297933719155262193694) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 13208400242012121219110) (lf 12013535302) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440943) (lf 1071964470836232224) (lf 3440943) (lf 3440943))) (node (node (lf 8412490009117514285188) (lf 16107765899) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925327) (lf 1117024661869101120) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999)) (node (lf 3342687) (lf 14898937926) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9597689991) (lf 139647641542782) (lf 9597689991) (lf 9597689991)) (node (lf 35737416605737) (lf 1008898685172187176) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711753881) (lf 130849870561292) (lf 16711753881) (lf 16711753881)) (node (lf 8523849851) (lf 120952453644300) (lf 8523849851) (lf 8523849851))) (node (node (lf 954862087250788484) (lf 109964250382376) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 9076653869361316282518) (lf 1080950782456741916) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371950412022486253726) (lf 990882085961695268) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3547567) (lf 107762474844186) (lf 3547567) (lf 3547567))) (node (node (lf 87421577519247) (lf 1135006071473012788) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 1117024660258488360) (lf 12953575583) (lf 12953575583)) (node (lf 16175112393) (lf 1062970470351863900) (lf 16175112393) (lf 16175112393)) (node (lf 3506487) (lf 122054381387808) (lf 3506487) (lf 3506487))) (node (node (lf 15503581351) (lf 1008923973604081750) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 1080987070099095636) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 8707854069482969071624) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3260781) (lf 8117450194722365145136) (lf 3260781) (lf 3260781)))) (node (node (node (lf 7379454313395251101828) (lf 131951597019160) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132504104607917) (lf 1116988374764159022) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846135515) (lf 1112518859862933518) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 122054381387788) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642887) (lf 864785695783780396) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 9297933718055750565916) (lf 12953526425) (lf 12953526425)) (node (lf 7181492323) (lf 14898937907) (lf 7181492323) (lf 7181492323)) (node (lf 3326223) (lf 1071941381092147226) (lf 3326223) (lf 3326223))) (node (node (lf 53328528793625) (lf 1135009370007896122) (lf 53328528793625) (lf 53328528793625)) (node (lf 581699) (lf 9150539918246993887276) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 999873890375270408) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 8707745998485074772004) (lf 3162439) (lf 3162439))) (node (node (lf 11879653543) (lf 1117015865977405536) (lf 11879653543) (lf 11879653543)) (node (lf 5704933395) (lf 2023475) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 84667093172236) (lf 2023669) (lf 2023669)) (node (lf 3449251) (lf 1071964470836248644) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 107212988088350) (lf 1071986461069115462) (lf 1106053)) (node (lf 15906250925) (lf 1135043454868357240) (lf 15906250925) (lf 15906250925)) (node (lf 14832804037) (lf 98416625664012) (lf 14832804037) (lf 14832804037)) (node (lf 7852564565) (lf 882795691481792524) (lf 7852564565) (lf 7852564565))) (node (node (lf 6420178585566483398790) (lf 756691608145297438) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466515) (lf 1026937272937513044) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 417824) (lf 139103053717661) (lf 139103053717661)) (node (lf 140203773386943) (lf 129751902421006) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590831888008332066826) (lf 109962840858670) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953493661) (lf 9298185919634883772444) (lf 12953493661) (lf 12953493661)) (node (lf 16443613413) (lf 1062957276212330564) (lf 16443613413) (lf 16443613413)) (node (lf 3326241) (lf 15838576672) (lf 3326241) (lf 3326241))) (node (node (lf 55528357437477) (lf 1144019867797536832) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646729) (lf 9150422825756193669166) (lf 1646729) (lf 1646729)) (node (lf 139104396091621) (lf 1062924286098145288) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473751) (lf 122057602613296) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122437) (lf 117657408987222) (lf 1122437) (lf 1122437)) (node (lf 131403384938639) (lf 1134992877669023772) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868617) (lf 135802839924748) (lf 16711868617) (lf 16711868617)) (node (lf 2040055) (lf 1048588) (lf 2040055) (lf 2040055))) (node (node (lf 1728659) (lf 1135014319085289502) (lf 1728659) (lf 1728659)) (node (lf 1564857) (lf 139654084034686) (lf 1564857) (lf 1564857)) (node (lf 140202833862871) (lf 130849266098208) (lf 140202833862871) (lf 140202833862871)) (node (lf 116061638510497148659564608) (lf 1062927584633421838) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 1810589) (lf 864790093830291508) (lf 1810589) (lf 1810589)) (node (lf 4362592315) (lf 6862963506918730334248) (lf 4362592315) (lf 4362592315)) (node (lf 16040911015) (lf 122052099571763) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 122052099489824) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 138551888011388) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 131955624050772) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 792708306576998408) (lf 69826438291503) (lf 69826438291503)) (node (lf 3424613) (lf 14764703824) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11208351879) (lf 878294296514854936) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474381414440) (lf 837764098355052588) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117010369560772760) (lf 806229005224329230) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523833403) (lf 8590508044) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080579607) (lf 1026927928699289640) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 7822176177757792567324) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051105) (lf 16577331248) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227913) (lf 130852219371546) (lf 3227913) (lf 3227913))) (node (node (lf 122606218043535) (lf 864793392365174842) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 1080966176693501996) (lf 12819226783) (lf 12819226783)) (node (lf 15369576617) (lf 1112519964609069148) (lf 15369576617) (lf 15369576617)) (node (lf 3440955) (lf 107763145932836) (lf 3440955) (lf 3440955))) (node (node (lf 22542605918217) (lf 1117010368419266646) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989263) (lf 9298276022413756923988) (lf 6375989263) (lf 6375989263)) (node (lf 9372022478413690945710) (lf 78067473170444) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3309935) (lf 999895880608301104) (lf 3309935) (lf 3309935)))) (node (node (node (lf 106507) (lf 1135014318682636312) (lf 106507) (lf 106507)) (node (lf 132503030800529) (lf 1008908580776837178) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967070875) (lf 10335182874) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180253) (lf 84671925010446) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31338296188937) (lf 1008913530458210348) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 16577839214) (lf 15504007331) (lf 15504007331)) (node (lf 3375385) (lf 8781641055673546145818) (lf 3375385) (lf 3375385))) (node (node (lf 53330676293657) (lf 109964250579008) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 8412679162496524402732) (lf 1613893) (lf 1613893)) (node (lf 13355992209000642732130) (lf 639585916024897544) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3162443) (lf 1062939679261245476) (lf 3162443) (lf 3162443))) (node (node (lf 11879653541) (lf 1144037463741677664) (lf 11879653541) (lf 11879653541)) (node (lf 8043744303020015894674) (lf 74774776741896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 1062934181702746124) (lf 2023651) (lf 2023651)) (node (lf 3219847) (lf 1071964470836330564) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 107213927612460) (lf 1062970465587003472) (lf 1597573)) (node (lf 26941189316623) (lf 1144052853146370172) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104422856248672278) (lf 7986216972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114405) (lf 999889283538255884) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842271574514024582) (lf 878297595452440606) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1387172460663054386) (lf 1144031962760986710) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 9298167940976811278492) (lf 96760446189600) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1148553160883421374) (lf 8781442890692871716878) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8043492070650799079562) (lf 1008913530592428078) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980123805) (lf 9298275991627431346204) (lf 16980123805) (lf 16980123805)) (node (lf 16443547813) (lf 16576544838) (lf 16443547813) (lf 16443547813)) (node (lf 3408169) (lf 96762392346656) (lf 3408169) (lf 3408169))) (node (node (lf 10773348923201055662114) (lf 117661167083606) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12175328519692063621130) (lf 1080987067548958766) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507057627309) (lf 6493992579054663139336) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195229) (lf 13153992772) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1613957) (lf 125357412974692) (lf 1613957) (lf 1613957)) (node (lf 1071953480082833550) (lf 963857191340261406) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711950549) (lf 120958292295692) (lf 16711950549) (lf 16711950549)) (node (lf 2039929) (lf 1062946276330831884) (lf 2039929) (lf 2039929))) (node (node (lf 12147990681) (lf 878296496611885096) (lf 12147990681) (lf 12147990681)) (node (lf 1564851) (lf 7084252369413516525592) (lf 1564851) (lf 1564851)) (node (lf 140202699612319) (lf 12013830180) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195139) (lf 10335027226) (lf 3195139) (lf 3195139))) (node (node (lf 52229017165851) (lf 1008913530995081268) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341807) (lf 9297933724652820332584) (lf 4228341807) (lf 4228341807)) (node (lf 15504023721) (lf 135805524607056) (lf 15504023721) (lf 15504023721)) (node (lf 3424565) (lf 122052099571744) (lf 3424565) (lf 3424565))) (node (node (lf 6912598055) (lf 1008922874092453972) (lf 6912598055) (lf 6912598055)) (node (lf 14832738501) (lf 1135030264822464608) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735787) (lf 74772159971336) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408231) (lf 1048656) (lf 3408231) (lf 3408231)))) (node (node (node (lf 145138219294726) (lf 837753102903230488) (lf 145138219294726) (lf 145138219294726)) (node (lf 106114751783081) (lf 1008900884195442732) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376104027) (lf 16577052686) (lf 6376104027) (lf 6376104027)) (node (lf 16980599003) (lf 130849266335756) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838725143) (lf 131954482937896) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 9297915703657241051164) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313297) (lf 1466438) (lf 70925010313297) (lf 70925010313297)) (node (lf 3244301) (lf 882790194729222170) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459926) (lf 963872584167505978) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 70922862583841) (lf 8265006130714777223212) (lf 70922862583841) (lf 70922862583841)) (node (lf 16711753897) (lf 639585914816921608) (lf 16711753897) (lf 16711753897)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935))) (node (node (lf 10920724719606218145828) (lf 1026943869671735392) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040714383) (lf 1080990369439334496) (lf 16040714383) (lf 16040714383)) (node (lf 16175177905) (lf 990869989521211404) (lf 16175177905) (lf 16175177905)) (node (lf 3424627) (lf 999895880608383024) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1269899) (lf 864776899690758172) (lf 1269899) (lf 1269899)) (node (lf 8855234388183685070992) (lf 1144016569598197818) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 68725987057755) (lf 98416626024474) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549869) (lf 882783596853854222) (lf 16980549869) (lf 16980549869))) (node (node (lf 10268893321) (lf 1116987274916986924) (lf 10268893321) (lf 10268893321)) (node (lf 16845856923) (lf 1026930676673052700) (lf 16845856923) (lf 16845856923)) (node (lf 55531981545509) (lf 135801497763888) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490073) (lf 882795691481792544) (lf 3490073) (lf 3490073))) (node (node (lf 10625756967207516225560) (lf 1008911878976176192) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 125908377247941) (lf 1080987067414741036) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943843) (lf 8707502788712033533960) (lf 16040943843) (lf 16040943843)) (node (lf 3244369) (lf 999889283538616356) (lf 3244369) (lf 3244369))) (node (node (lf 12416589993) (lf 1144039662764933220) (lf 12416589993) (lf 12416589993)) (node (lf 1531287651155091538) (lf 74771488727048) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1859795) (lf 262156) (lf 1859795) (lf 1859795)) (node (lf 3441021) (lf 8781713136357328388164) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 102264246198330) (lf 1071978764487606352) (lf 1597575)) (node (lf 11142112670088899641358) (lf 756690508969213980) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1108007568553951382) (lf 90167939727372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 11811553292) (lf 16980549813) (lf 16980549813))) (node (node (lf 96766755192968) (lf 109961767116830) (lf 96766755192968) (lf 96766755192968)) (node (lf 1482917) (lf 1117015862554853472) (lf 1482917) (lf 1482917)) (node (lf 69825498701911) (lf 4698038304) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841345) (lf 8707745986390446866446) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 18143888236557) (lf 131953073414190) (lf 18143888236557) (lf 18143888236557)) (node (lf 16979959965) (lf 7895981169550786134046) (lf 16979959965) (lf 16979959965)) (node (lf 9003074083391570215076) (lf 135804450734150) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522857) (lf 107757508788256) (lf 3522857) (lf 3522857))) (node (node (lf 125905692598437) (lf 125357748478052) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925325) (lf 1144024268998164538) (lf 1925325) (lf 1925325)) (node (lf 8855504637150434525356) (lf 96766150443016) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3162463) (lf 130855037943876) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2617319431) (lf 136349106659448) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 1134993977180651550) (lf 1450033) (lf 1450033)) (node (lf 16711852185) (lf 129754385448972) (lf 16711852185) (lf 16711852185)) (node (lf 1693423836756623416) (lf 1062957271447273484) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14295670941) (lf 837761898996252712) (lf 14295670941) (lf 14295670941)) (node (lf 1564823) (lf 1144024266716463128) (lf 1564823) (lf 1564823)) (node (lf 8265145767599913156766) (lf 98417297195044) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3416479) (lf 6493992588950267789338) (lf 3416479) (lf 3416479))) (node (node (lf 52229017165839) (lf 1035935128759353396) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341871) (lf 1144024267790204968) (lf 8523341871) (lf 8523341871)) (node (lf 16711999689) (lf 8590590003) (lf 16711999689) (lf 16711999689)) (node (lf 3359031) (lf 999920069864292384) (lf 3359031) (lf 3359031))) (node (node (lf 15503532199) (lf 1117009265149542484) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 1144040762612105318) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735759) (lf 999873890375827464) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539303) (lf 14764998748) (lf 3539303) (lf 3539303)))) (node (node (node (lf 110511187435657) (lf 954846693215076376) (lf 110511187435657) (lf 110511187435657)) (node (lf 132504104607919) (lf 1116987275252531244) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 135799216062478) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 1071977664975962124) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546515) (lf 1144006673658003496) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 8264916049926136627228) (lf 12953526453) (lf 12953526453)) (node (lf 15101321437) (lf 2023504) (lf 15101321437) (lf 15101321437)) (node (lf 3162383) (lf 84670985846810) (lf 3162383) (lf 3162383))) (node (node (lf 18144022470681) (lf 131953878720570) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575601) (lf 1144024268058640428) (lf 12953575601) (lf 12953575601)) (node (lf 1117019166727536808) (lf 792708304429219848) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3178821) (lf 8117360116132747804708) (lf 3178821) (lf 3178821))) (node (node (lf 10920724719606218129416) (lf 131956428505099) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 184724396580942) (lf 9298276029010826690656) (lf 184724396580942) (lf 184724396580942)) (node (lf 958515) (lf 738675003700232204) (lf 958515) (lf 958515)) (node (lf 3252619) (lf 1062946277673500720) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171471) (lf 963877533110681628) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1135012668878323776) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 990876586591281178) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089087) (lf 90169483231246) (lf 2089087) (lf 2089087))) (node (node (lf 1253513) (lf 1144008872681259052) (lf 1253513) (lf 1253513)) (node (lf 12953542813) (lf 1080980469271134236) (lf 12953542813) (lf 12953542813)) (node (lf 13134604257418382426180) (lf 1062946276330856496) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375389) (lf 1062939679260966944) (lf 3375389) (lf 3375389))) (node (node (lf 15235063971) (lf 1035933476740448320) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 9150611975841031946284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930565189677) (lf 8707556831907562078216) (lf 59930565189677) (lf 59930565189677)) (node (lf 3375445) (lf 8707854084876131860516) (lf 3375445) (lf 3375445))) (node (node (lf 1417261) (lf 1135033563021803622) (lf 1417261) (lf 1417261)) (node (lf 14832804051) (lf 135798813491208) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 5368971276) (lf 2007157) (lf 2007157)) (node (lf 3359103) (lf 130849266335814) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286739) (lf 107212585435160) (lf 120954869743686) (lf 286739)) (node (lf 1351139265060642852) (lf 138554572824700) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 16443416773) (lf 1071931485487259656) (lf 16443416773) (lf 16443416773)) (node (lf 8389566565) (lf 8590196748) (lf 8389566565) (lf 8389566565))) (node (node (lf 87420906365063) (lf 1134992877333479452) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482931) (lf 136352864796792) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 1071941381091909658) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457101795695841518534718) (lf 9530032142) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 32437673631771) (lf 878304193596047406) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550774941) (lf 8412724189696705167388) (lf 12550774941) (lf 12550774941)) (node (lf 15369789605) (lf 107764152664132) (lf 15369789605) (lf 15369789605)) (node (lf 3178785) (lf 655392) (lf 3178785) (lf 3178785))) (node (node (lf 55528088969251) (lf 1116999922857476160) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646789) (lf 9298276000423524368428) (lf 1646789) (lf 1646789)) (node (lf 1639378441399468076) (lf 74772159660040) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3359063) (lf 11811733552) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 13422952587) (lf 999920072146010204) (lf 1597587)) (node (lf 105015240155279) (lf 1008892088102420508) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101255881) (lf 2023436) (lf 15101255881) (lf 15101255881)) (node (lf 1040503) (lf 14898937868) (lf 1040503) (lf 1040503))) (node (node (lf 10109185075051814371347) (lf 131954482855966) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 417815) (lf 1117019161089736806) (lf 417815) (lf 417815)) (node (lf 105785658228184424664121374) (lf 135804450734112) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590849) (lf 1071934784022298638) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1286299) (lf 1135014320159031342) (lf 1286299) (lf 1286299)) (node (lf 1135009372759752860) (lf 9371720695450234617886) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 13208400238163494748198) (lf 16576938054) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457327) (lf 107760730013728) (lf 3457327) (lf 3457327))) (node (node (lf 8412526037914533249156) (lf 16107765955) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695883) (lf 1135039060378615872) (lf 1695883) (lf 1695883)) (node (lf 69826438324327) (lf 129751499767816) (lf 69826438324327) (lf 69826438324327)) (node (lf 3514795) (lf 15838576710) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 139651064135806) (lf 10134560903) (lf 10134560903)) (node (lf 1369121227842879528) (lf 1116985076229275688) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1117015867253227720) (lf 135805658841100) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389615723) (lf 122052099489804) (lf 8389615723) (lf 8389615723))) (node (node (lf 954862087519223940) (lf 954870334661230632) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1515577) (lf 9371657643955939688476) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 135800692932644) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 10335420442) (lf 3383707) (lf 3383707))) (node (node (lf 122606218076311) (lf 1135014320561684532) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114341567) (lf 8264925065921484406828) (lf 17114341567) (lf 17114341567)) (node (lf 16175112361) (lf 1112518865097424988) (lf 16175112361) (lf 16175112361)) (node (lf 3522871) (lf 129750962896928) (lf 3522871) (lf 3522871))) (node (node (lf 15503515783) (lf 1008923977362178134) (lf 15503515783) (lf 15503515783)) (node (lf 7449731143) (lf 9150593983432754987092) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 990866693402886152) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309933) (lf 8707746005082144538672) (lf 3309933) (lf 3309933)))) (node (node (node (lf 7379454317793297612932) (lf 131954482806808) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030833297) (lf 1144009972528431150) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853147) (lf 1071955127135223822) (lf 14832853147) (lf 14832853147)) (node (lf 14020102025499227619436) (lf 1071986461069115404) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7895918115861830975622) (lf 878307491996762156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 9371720694350722990108) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 14899634270) (lf 15504023779) (lf 15504023779)) (node (lf 3358995) (lf 84670985928730) (lf 3358995) (lf 3358995))) (node (node (lf 53330676293663) (lf 1135014320964337722) (lf 53330676293663) (lf 53330676293663)) (node (lf 1614019) (lf 9298113870836938735660) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 1062924286097981448) (lf 8255283307) (lf 8255283307)) (node (lf 3211591) (lf 90165322760228) (lf 3211591) (lf 3211591))) (node (node (lf 11342766217) (lf 1135030260728823904) (lf 11342766217) (lf 11342766217)) (node (lf 6107619411) (lf 135804450734131) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 84667764260876) (lf 2056437) (lf 2056437)) (node (lf 3473785) (lf 107760730030148) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 92368641548328) (lf 129750962896966) (lf 1138821)) (node (lf 15906218149) (lf 1135043458626453624) (lf 15906218149) (lf 15906218149)) (node (lf 16443482325) (lf 135800021008396) (lf 16443482325) (lf 16443482325)) (node (lf 7852564533) (lf 90164651393036) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600770206283894702214) (lf 878294296917508126) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 1117009265485086804) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344076) (lf 1466400) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1148555360443678942) (lf 9530507278) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 85232590957989897477251082) (lf 109964250431534) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16980123829) (lf 1117024659453181980) (lf 16980123829) (lf 16980123829)) (node (lf 15906676933) (lf 1112519962998456388) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 15972810784) (lf 3227941) (lf 3227941))) (node (node (lf 55528894308389) (lf 1144021520621748288) (lf 55528894308389) (lf 55528894308389)) (node (lf 745551) (lf 1144024268192858158) (lf 745551) (lf 745551)) (node (lf 132507057823949) (lf 1071931485487104008) (lf 132507057823949) (lf 132507057823949)) (node (lf 3490135) (lf 129754184122416) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 123154967126112) (lf 11074084997) (lf 11074084997)) (node (lf 131404458745999) (lf 774706006990356510) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430052505) (lf 12013060108) (lf 14430052505) (lf 14430052505)) (node (lf 2089207) (lf 882802288551657484) (lf 2089207) (lf 2089207))) (node (node (lf 10403111059) (lf 1144001176099864606) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 1135043455203901560) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 130849870561312) (lf 123710025162911) (lf 123710025162911)) (node (lf 14167680482238421270592) (lf 8707854072781503954958) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1302559) (lf 878307492533633076) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 7822194198753371848744) (lf 4362592303) (lf 4362592303)) (node (lf 1108016365720846502) (lf 129749620490291) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309873) (lf 129749620408352) (lf 3309873) (lf 3309873))) (node (node (lf 2751782947) (lf 138551888470140) (lf 2751782947) (lf 2751782947)) (node (lf 1794187) (lf 1144030867007455316) (lf 1794187) (lf 1794187)) (node (lf 13503584176538450182222) (lf 8117360100739585015816) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3457381) (lf 14898937936) (lf 3457381) (lf 3457381)))) (node (node (node (lf 747680011046158471) (lf 774702708119928856) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 106114751783085) (lf 109962706681900) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867253129368) (lf 78068748386318) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8255135803) (lf 120952453726220) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 1035920282600914984) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 8264898035527627112476) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329681) (lf 13154803780) (lf 70925010329681) (lf 70925010329681)) (node (lf 3326217) (lf 792718201510559770) (lf 3326217) (lf 3326217))) (node (node (lf 122608365592719) (lf 878307492936286266) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 9150422824656682041388) (lf 17114325167) (lf 17114325167)) (node (lf 16712081609) (lf 120958292590684) (lf 16712081609) (lf 16712081609)) (node (lf 3473723) (lf 11006427172) (lf 3473723) (lf 3473723))) (node (node (lf 26940786663433) (lf 1135024763170685014) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731087) (lf 1080987070233313366) (lf 7449731087) (lf 7449731087)) (node (lf 16175194349) (lf 738668406630367244) (lf 16175194349) (lf 16175194349)) (node (lf 3482023) (lf 1062946276331012144) (lf 3482023) (lf 3482023)))) (node (node (node (lf 122891) (lf 1144021517937393688) (lf 122891) (lf 122891)) (node (lf 132504104607889) (lf 131953878761530) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569883) (lf 12013748250) (lf 14698569883) (lf 14698569883)) (node (lf 16980599021) (lf 8707556835206096961550) (lf 16980599021) (lf 16980599021))) (node (node (lf 1261038684137005078) (lf 1026927928967725100) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1414197357364863026) (lf 9297996768450533867548) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 8634112179769926238370) (lf 1466496) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408153) (lf 990876589007536154) (lf 3408153) (lf 3408153))) (node (node (lf 10625756950164884652056) (lf 954868683447631936) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1459221260487139394) (lf 9150548925446248644652) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235)) (node (lf 3195211) (lf 1071946878650204196) (lf 3195211) (lf 3195211))) (node (node (lf 12416524453) (lf 131956697292900) (lf 12416524453) (lf 12416524453)) (node (lf 1744981) (lf 135798812934152) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 1071941381091704844) (lf 2056419) (lf 2056419)) (node (lf 3375485) (lf 8707854102468317904964) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 95667176431662) (lf 1071977664975962192) (lf 1138823)) (node (lf 61026184060943) (lf 1144052856904466556) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104419007622332438) (lf 16576151564) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114357) (lf 1062939679260966924) (lf 16712114357) (lf 16712114357))) (node (node (lf 97316511015049) (lf 878300893987373086) (lf 97316511015049) (lf 97316511015049)) (node (lf 11363716797751741530148) (lf 1026943870007279712) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9298154428528259072156) (lf 107756703342624) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9408965512754617893054) (lf 882783596988366862) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8043618171440365453450) (lf 1026927929101942830) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12148121757) (lf 9372080982320913285148) (lf 12148121757) (lf 12148121757)) (node (lf 15369543845) (lf 120952453644339) (lf 15369543845) (lf 15369543845)) (node (lf 3424553) (lf 990888681219162144) (lf 3424553) (lf 3424553))) (node (node (lf 10773348927599370608674) (lf 117661167542358) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1695949) (lf 9298167915131978907694) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 7231862342004387381256) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277149) (lf 120959433146436) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221798021) (lf 126456924602470) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176731410574) (lf 1008893187614048286) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15101239449) (lf 135804450734092) (lf 15101239449) (lf 15101239449)) (node (lf 1693423836756623476) (lf 1071953475719790604) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14295474329) (lf 783718703467708456) (lf 14295474329) (lf 14295474329)) (node (lf 1466535) (lf 8264843990133075312664) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 882803944261713956) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227907) (lf 882790193923620890) (lf 3227907) (lf 3227907))) (node (node (lf 18144022421519) (lf 1026919680415924276) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228341791) (lf 9371720700947792756776) (lf 4228341791) (lf 4228341791)) (node (lf 16712081639) (lf 130849266335795) (lf 16712081639) (lf 16712081639)) (node (lf 3473717) (lf 129749620490272) (lf 3473717) (lf 3473717))) (node (node (lf 11342766243) (lf 1026937272601968724) (lf 11342766243) (lf 11342766243)) (node (lf 15906480325) (lf 1144037464077221984) (lf 15906480325) (lf 15906480325)) (node (lf 132507192090799) (lf 1062924286098456584) (lf 132507192090799) (lf 132507192090799)) (node (lf 3424615) (lf 122060555403356) (lf 3424615) (lf 3424615)))) (node (node (node (lf 145138219417609) (lf 864774700667502616) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318524493969) (lf 1026915282704957484) (lf 97318524493969) (lf 97318524493969)) (node (lf 6241869907) (lf 882803942785318926) (lf 6241869907) (lf 6241869907)) (node (lf 16980598971) (lf 8590589964) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893331) (lf 1116999921246863400) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 9371702679952213475356) (lf 3825541145) (lf 3825541145)) (node (lf 53332555735073) (lf 655411) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260685) (lf 8117450182627737239578) (lf 3260685) (lf 3260685))) (node (node (lf 999903581552459918) (lf 1008908580441292858) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70922862534689) (lf 1080969475228434476) (lf 70922862534689) (lf 70922862534689)) (node (lf 1117024664420122824) (lf 693629111150673928) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3408193) (lf 130852890460196) (lf 3408193) (lf 3408193))) (node (node (lf 10920688686960707141640) (lf 1026943873429831776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 184724396580942) (lf 1117024664016584800) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507124990128) (lf 1062927584632881164) (lf 132507124990128) (lf 132507124990128)) (node (lf 3473779) (lf 1062946276331094064) (lf 3473779) (lf 3473779)))) (node (node (node (lf 147336437276682) (lf 878307490923020316) (lf 147336437276682) (lf 147336437276682)) (node (lf 8855301943827497320592) (lf 1008911879311720512) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 68725718605909) (lf 135800021368858) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549853) (lf 78070023454734) (lf 16980549853) (lf 16980549853))) (node (node (lf 1253527) (lf 1116999921515298860) (lf 1253527) (lf 1253527)) (node (lf 1126004372998078618) (lf 131954818383900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 64328745918533) (lf 135801497845808) (lf 64328745918533) (lf 64328745918533)) (node (lf 3522841) (lf 90164651393056) (lf 3522841) (lf 3522841))) (node (node (lf 10625756967207516209176) (lf 1008913531800387648) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8412670172896167502018) (lf 9150593961442522431532) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846282987) (lf 84671522357256) (lf 16846282987) (lf 16846282987)) (node (lf 3260753) (lf 1062939679261327396) (lf 3260753) (lf 3260753))) (node (node (lf 11879653513) (lf 131956831510630) (lf 11879653513) (lf 11879653513)) (node (lf 14832804051) (lf 98415418064904) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 96760244731916) (lf 1859763) (lf 1859763)) (node (lf 3473789) (lf 120952453726278) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 107214867136570) (lf 122054381387856) (lf 1204363)) (node (lf 11142328850567662002214) (lf 774704907478728732) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15101255893) (lf 135800692178956) (lf 15101255893) (lf 15101255893)) (node (lf 16443547861) (lf 13153894412) (lf 16443547861) (lf 16443547861))) (node (node (lf 11812348046) (lf 954849991749959710) (lf 11812348046) (lf 11812348046)) (node (lf 16443154597) (lf 1135030261064368224) (lf 16443154597) (lf 16443154597)) (node (lf 53332690001951) (lf 12013060128) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808609) (lf 8781532962685419290638) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 51129505521691) (lf 131954482987054) (lf 51129505521691) (lf 51129505521691)) (node (lf 864793395117523100) (lf 8264916051025648255006) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1892455) (lf 122057803939910) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 990899676335603744) (lf 3440941) (lf 3440941))) (node (node (lf 125906229469349) (lf 125357748936804) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679499) (lf 1080987068354265146) (lf 1679499) (lf 1679499)) (node (lf 9298240007368015970476) (lf 107761266884616) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3211615) (lf 13154385988) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4764803079) (lf 136352529252472) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365801) (lf 1144001176435408926) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950537) (lf 135805524606988) (lf 16711950537) (lf 16711950537)) (node (lf 2040053) (lf 1071964470836232204) (lf 2040053) (lf 2040053))) (node (node (lf 810733705035399300) (lf 878304193193394216) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 2023615) (lf 1080987066072563736) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161194654) (lf 90167940087844) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3449251) (lf 738675005982015514) (lf 3449251) (lf 3449251))) (node (node (lf 52228882915343) (lf 131953476067380) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 8265096200508301541416) (lf 8523341855) (lf 8523341855)) (node (lf 16711999657) (lf 16576938064) (lf 16711999657) (lf 16711999657)) (node (lf 3408183) (lf 1062970465587003424) (lf 3408183) (lf 3408183))) (node (node (lf 11745419427) (lf 1117009268907638868) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 139654084493438) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 1062924286098538504) (lf 140203907735727) (lf 140203907735727)) (node (lf 3441003) (lf 130856782774366) (lf 3441003) (lf 3441003)))) (node (node (node (lf 110512261177481) (lf 963853892469833752) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030849681) (lf 1135001673762045996) (lf 132503030849681) (lf 132503030849681)) (node (lf 104576584825608357357961242) (lf 78070694699022) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034554964132026) (lf 120954869743628) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429642899) (lf 1144021519011135528) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 8412490002516081475612) (lf 12416622761) (lf 12416622761)) (node (lf 15101313244) (lf 14764703795) (lf 15101313244) (lf 15101313244)) (node (lf 3211535) (lf 990876586591518746) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749213) (lf 131954483085370) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953526449) (lf 7896161321232462676012) (lf 12953526449) (lf 12953526449)) (node (lf 1117024664419893416) (lf 882780298318807048) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3195205) (lf 8707655926492527198244) (lf 3195205) (lf 3195205))) (node (node (lf 92919941079177) (lf 131956428857440) (lf 92919941079177) (lf 92919941079177)) (node (lf 22549364817) (lf 1135043461646352504) (lf 22549364817) (lf 22549364817)) (node (lf 1007699) (lf 10334978060) (lf 1007699) (lf 1007699)) (node (lf 3375481) (lf 107757508804676) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9961448981879698046982) (lf 1008892087766876188) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 434227) (lf 1144019868133081152) (lf 434227) (lf 434227)) (node (lf 68725987057693) (lf 990890334647713818) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023824959) (lf 6493992582353198022670) (lf 70927023824959) (lf 70927023824959))) (node (node (lf 1515673) (lf 1144021519279570988) (lf 1515673) (lf 1515673)) (node (lf 16980123835) (lf 9298113862040845713436) (lf 16980123835) (lf 16980123835)) (node (lf 13134604257418382426148) (lf 1062946277069520944) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490077) (lf 90168543707168) (lf 3490077) (lf 3490077))) (node (node (lf 15235080355) (lf 1035935129564659776) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 9298185928430976794668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792429613) (lf 738665108095631368) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391829) (lf 990882086565675044) (lf 3391829) (lf 3391829))) (node (node (lf 26941055082509) (lf 1144040762276560998) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916741) (lf 990890333439754248) (lf 14295916741) (lf 14295916741)) (node (lf 8389599349) (lf 120952453333004) (lf 8389599349) (lf 8389599349)) (node (lf 3383707) (lf 8590590022) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548883) (lf 107212853870620) (lf 1071978764487606342) (lf 548883)) (node (lf 11879686309) (lf 139654083993726) (lf 11879686309) (lf 11879686309)) (node (lf 1745093) (lf 98415820259340) (lf 1745093) (lf 1745093)) (node (lf 8389566549) (lf 11006148620) (lf 8389566549) (lf 8389566549))) (node (node (lf 96217938927759) (lf 1135014318951071772) (lf 96217938927759) (lf 96217938927759)) (node (lf 1532083) (lf 138551888052348) (lf 1532083) (lf 1532083)) (node (lf 139103322218709) (lf 98417296834592) (lf 139103322218709) (lf 139103322218709)) (node (lf 140204578824415) (lf 9530114062) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 50029859659795) (lf 864786795295408174) (lf 50029859659795) (lf 50029859659795)) (node (lf 16980074669) (lf 1080987066340999196) (lf 16980074669) (lf 16980074669)) (node (lf 130307497681093) (lf 990899682174271556) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211553) (lf 14764703776) (lf 3211553) (lf 3211553))) (node (node (lf 55528357404707) (lf 1135012668542779456) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490495625) (lf 9372062976718496792620) (lf 13490495625) (lf 13490495625)) (node (lf 132507057873125) (lf 990866690986475528) (lf 132507057873125) (lf 132507057873125)) (node (lf 3408215) (lf 11811815472) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597603) (lf 13423370384) (lf 1062970466929311836) (lf 1597603)) (node (lf 131404458762415) (lf 1026906486611935260) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711950551) (lf 135801497583628) (lf 16711950551) (lf 16711950551)) (node (lf 974951) (lf 15838576652) (lf 974951) (lf 974951))) (node (node (lf 1237139) (lf 1116999920575774750) (lf 1237139) (lf 1237139)) (node (lf 93696104730989123072213014) (lf 136355549151352) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195735) (lf 129749620252704) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889394241) (lf 78073916080142) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 14832345243) (lf 1144021519413788718) (lf 14832345243) (lf 14832345243)) (node (lf 1135012671294636188) (lf 1144024267119116318) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 16040911075) (lf 120952453726259) (lf 16040911075) (lf 16040911075)) (node (lf 3522863) (lf 5369282592) (lf 3522863) (lf 3522863))) (node (node (lf 8412526040113556504708) (lf 136352864755832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794243) (lf 1144046259633373248) (lf 1794243) (lf 1794243)) (node (lf 61030076833839) (lf 9127854088) (lf 61030076833839) (lf 61030076833839)) (node (lf 3375461) (lf 15972810822) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11208302727) (lf 711652313336627224) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381430828) (lf 783720902826508332) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1008923978503880856) (lf 12013535244) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389615707) (lf 129749620408332) (lf 8389615707) (lf 8389615707))) (node (node (lf 954862087519273092) (lf 1008898684836642856) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4362543157) (lf 6346436651858344083484) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051153) (lf 11811577904) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178761) (lf 120956614574106) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031887) (lf 1144013270727770164) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 7822257251347178405932) (lf 12819325087) (lf 12819325087)) (node (lf 16711983305) (lf 1071977664975962163) (lf 16711983305) (lf 16711983305)) (node (lf 3359035) (lf 130850474541088) (lf 3359035) (lf 3359035))) (node (node (lf 8486285992611741450374) (lf 131955757768790) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302181903) (lf 9298185950421209350228) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762365821102) (lf 1062924287440945160) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3342701) (lf 96762392526896) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7379454317793767399558) (lf 1116999920173121560) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751733905) (lf 837768496401563700) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967070931) (lf 84665818152986) (lf 14967070931) (lf 14967070931)) (node (lf 14020102025499227619420) (lf 129750962896908) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1253401) (lf 109964250415148) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 900815593455075356) (lf 12416524441) (lf 12416524441)) (node (lf 15772459235) (lf 15839158380) (lf 15772459235) (lf 15772459235)) (node (lf 3490067) (lf 8191345245313766752282) (lf 3490067) (lf 3490067))) (node (node (lf 35736342732825) (lf 1144021520219095098) (lf 35736342732825) (lf 35736342732825)) (node (lf 1728707) (lf 9371900847131911159852) (lf 1728707) (lf 1728707)) (node (lf 7449960547) (lf 1071931485486940168) (lf 7449960547) (lf 7449960547)) (node (lf 3227975) (lf 990882084149575716) (lf 3227975) (lf 3227975))) (node (node (lf 101716705222821) (lf 1135030264486920288) (lf 101716705222821) (lf 101716705222821)) (node (lf 14698602707) (lf 74770213339144) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 990876586591076364) (lf 2007251) (lf 2007251)) (node (lf 3506553) (lf 990899676335702084) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 107213659177000) (lf 130850474541126) (lf 1204357)) (node (lf 129754184655012) (lf 1144050654123114616) (lf 129754184655012) (lf 129754184655012)) (node (lf 16443416773) (lf 3422814220) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 90165322481676) (lf 7852433461) (lf 7852433461))) (node (node (lf 7600842263877932630150) (lf 878296495940796446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1387139475112869924) (lf 1135023663994601556) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8265136760400524181660) (lf 974880) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1148555360443678910) (lf 8117360104038119899150) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 85232590957988797898440714) (lf 963877534318641198) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953428125) (lf 1135039057962696732) (lf 12953428125) (lf 12953428125)) (node (lf 15906676901) (lf 107764153057348) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 1048608) (lf 3309861) (lf 3309861))) (node (node (lf 55528894341157) (lf 116561655455828) (lf 55528894341157) (lf 55528894341157)) (node (lf 876623) (lf 8265096203806836424750) (lf 876623) (lf 876623)) (node (lf 132507057823917) (lf 74775380885512) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539287) (lf 11812208688) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221568645) (lf 123158389719136) (lf 13221568645) (lf 13221568645)) (node (lf 855780697969049742) (lf 810734804009386014) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711868569) (lf 16576462860) (lf 16711868569) (lf 16711868569)) (node (lf 2023655) (lf 96761721257996) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 1144021518340046878) (lf 14161240211) (lf 14161240211)) (node (lf 1515671) (lf 1144050654458658936) (lf 1515671) (lf 1515671)) (node (lf 140202833862863) (lf 16576938016) (lf 140202833862863) (lf 140202833862863)) (node (lf 14167680482238152835136) (lf 8781713106670514438158) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 18144022454295) (lf 109964250480692) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362592287) (lf 8264916056523206393896) (lf 4362592287) (lf 4362592287)) (node (lf 16175128805) (lf 129754385449040) (lf 16175128805) (lf 16175128805)) (node (lf 3375413) (lf 8590508064) (lf 3375413) (lf 3375413))) (node (node (lf 3154452519) (lf 139651399639166) (lf 3154452519) (lf 3154452519)) (node (lf 1925259) (lf 1144031966519083094) (lf 1925259) (lf 1925259)) (node (lf 13503516619794991923246) (lf 8707655911099364409352) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539301) (lf 15838576720) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122313) (lf 783709907374686232) (lf 1122313) (lf 1122313)) (node (lf 97318524526737) (lf 954857688666898476) (lf 97318524526737) (lf 97318524526737)) (node (lf 1117015867118911640) (lf 9529876494) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114833147) (lf 122052099571724) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080563219) (lf 1035935127954047016) (lf 2080563219) (lf 2080563219)) (node (lf 4362543145) (lf 1080956280014962716) (lf 4362543145) (lf 4362543145)) (node (lf 53332689952801) (lf 16577495108) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178765) (lf 792718202181648410) (lf 3178765) (lf 3178765))) (node (node (lf 855771350710796430) (lf 109964250529850) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325151) (lf 9297996777246626889772) (lf 17114325151) (lf 17114325151)) (node (lf 16712081577) (lf 135804451029084) (lf 16712081577) (lf 16712081577)) (node (lf 3506491) (lf 11006509092) (lf 3506491) (lf 3506491))) (node (node (lf 26940786647049) (lf 1135024766928781398) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 9150621006130030886998) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 9529573388) (lf 132507192107185) (lf 132507192107185)) (node (lf 3359091) (lf 1071953475719970864) (lf 3359091) (lf 3359091)))) (node (node (node (lf 221195) (lf 878288799225069596) (lf 221195) (lf 221195)) (node (lf 7084346957107568115856) (lf 1116994971833925690) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16846119067) (lf 882803943590625306) (lf 16846119067) (lf 16846119067)) (node (lf 16980599005) (lf 738668406630514702) (lf 16980599005) (lf 16980599005))) (node (node (lf 1261038683667218440) (lf 131952939196460) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11585104751532957909018) (lf 9371783744745506291740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 2023552) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 11006148640) (lf 3424537) (lf 3424537))) (node (node (lf 87046201075363972919820312) (lf 954870336271843392) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 178126521409602) (lf 9371909854331165917228) (lf 178126521409602) (lf 178126521409602)) (node (lf 15906726115) (lf 6493893499862860808200) (lf 15906726115) (lf 15906726115)) (node (lf 3178833) (lf 90168543985700) (lf 3178833) (lf 3178833))) (node (node (lf 11342749833) (lf 1117018065000661092) (lf 11342749833) (lf 11342749833)) (node (lf 51132995625029) (lf 806229004821676040) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056403) (lf 84670985486348) (lf 2056403) (lf 2056403)) (node (lf 3391869) (lf 8781641078763290329156) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 107214061830190) (lf 120954869743696) (lf 1204359)) (node (lf 61026049777679) (lf 774702708455473176) (lf 61026049777679) (lf 61026049777679)) (node (lf 14967038163) (lf 90163376324620) (lf 14967038163) (lf 14967038163)) (node (lf 16980549861) (lf 1071946878649925644) (lf 16980549861) (lf 16980549861))) (node (node (lf 96766755192968) (lf 837756401438113822) (lf 96766755192968) (lf 96766755192968)) (node (lf 1387172460461703204) (lf 1035951069262037088) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9298167940976408625308) (lf 107760126033952) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023841401) (lf 882783597659455502) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8043618172539877081226) (lf 1035923581135798318) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980025517) (lf 6346436652957855711262) (lf 16980025517) (lf 16980025517)) (node (lf 134706081079493) (lf 120958292295750) (lf 134706081079493) (lf 134706081079493)) (node (lf 3457321) (lf 1062946276330831904) (lf 3457321) (lf 3457321))) (node (node (lf 10773348927599370633253) (lf 123158725222496) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1679555) (lf 7084387492795500675124) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 738665111048454152) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293533) (lf 122058944790596) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1105927) (lf 16107307147) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 131951999713310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711852233) (lf 122052099334156) (lf 16711852233) (lf 16711852233)) (node (lf 13872528070710259515448) (lf 990899676335603724) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12147957893) (lf 878297596123529256) (lf 12147957893) (lf 12147957893)) (node (lf 1466519) (lf 9150395792063801491480) (lf 1466519) (lf 1466519)) (node (lf 140202699514015) (lf 1112496871106445348) (lf 140202699514015) (lf 140202699514015)) (node (lf 3252619) (lf 1062934181702795290) (lf 3252619) (lf 3252619))) (node (node (lf 52229017165847) (lf 1026927929504596020) (lf 52229017165847) (lf 52229017165847)) (node (lf 8523341883) (lf 900822191330246696) (lf 8523341883) (lf 8523341883)) (node (lf 16175128777) (lf 130853897093200) (lf 16175128777) (lf 16175128777)) (node (lf 3506485) (lf 130849266335776) (lf 3506485) (lf 3506485))) (node (node (lf 11745435815) (lf 131955623551060) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 1135032463845720164) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735783) (lf 1071931485487415304) (lf 140203907735783) (lf 140203907735783)) (node (lf 3457383) (lf 129757136912476) (lf 3457383) (lf 3457383)))) (node (node (node (lf 84122371432583) (lf 878307490654584856) (lf 84122371432583) (lf 84122371432583)) (node (lf 132503030849705) (lf 1035922481959714860) (lf 132503030849705) (lf 132503030849705)) (node (lf 8255152219) (lf 78070023610382) (lf 8255152219) (lf 8255152219)) (node (lf 17114816747) (lf 999920069864292364) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671562903) (lf 1134999474403246120) (lf 10671562903) (lf 10671562903)) (node (lf 8120639529) (lf 6862963500321660567580) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313249) (lf 1466448) (lf 70925010313249) (lf 70925010313249)) (node (lf 3293453) (lf 84667764621338) (lf 3293453) (lf 3293453))) (node (node (lf 999903581552427150) (lf 1008913531397734458) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 70922862469153) (lf 1008916279237279788) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117024664420122792) (lf 738665108095467528) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3440961) (lf 792723699068698660) (lf 3440961) (lf 3440961))) (node (node (lf 10920724715757726105608) (lf 1035951068926492768) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 184724396580942) (lf 1135039062526099552) (lf 184724396580942) (lf 184724396580942)) (node (lf 958563) (lf 1071934784021839884) (lf 958563) (lf 958563)) (node (lf 3506547) (lf 1071953475720052784) (lf 3506547) (lf 3506547)))) (node (node (node (lf 147337511018506) (lf 954848892238331932) (lf 147337511018506) (lf 147337511018506)) (node (lf 8855301943827497287824) (lf 131954281414720) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 51133398294557) (lf 84667764465690) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980484317) (lf 78070694543374) (lf 16980484317) (lf 16980484317))) (node (node (lf 10268893321) (lf 1135001673426501676) (lf 10268893321) (lf 10268893321)) (node (lf 12953542837) (lf 1144024266984898588) (lf 12953542837) (lf 12953542837)) (node (lf 59930162274341) (lf 990888681219186736) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162395) (lf 90165322481696) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 1026926277485690944) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 9298167914032467279916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941613) (lf 6493947543058389352456) (lf 1941613) (lf 1941613)) (node (lf 3293521) (lf 1071946878650286116) (lf 3293521) (lf 3293521))) (node (node (lf 12416524425) (lf 1117019164512288870) (lf 12416524425) (lf 12416524425)) (node (lf 14295916741) (lf 74772159815688) (lf 14295916741) (lf 14295916741)) (node (lf 1728691) (lf 107756703186956) (lf 1728691) (lf 1728691)) (node (lf 3506557) (lf 122052099571782) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 105562781081664) (lf 1071986461069115472) (lf 1335435)) (node (lf 91277957943850287122137102) (lf 837755302262030364) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430150857) (lf 417804) (lf 14430150857) (lf 14430150857)) (node (lf 16443547829) (lf 573452) (lf 16443547829) (lf 16443547829))) (node (node (lf 11812348040) (lf 963857191004717086) (lf 11812348040) (lf 11812348040)) (node (lf 2007221) (lf 1144037460319125600) (lf 2007221) (lf 2007221)) (node (lf 69825498701855) (lf 16576462880) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808577) (lf 990869989521670158) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 51129237069837) (lf 1116988374428614702) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671697354924) (lf 1080958479172468766) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 61029808365639) (lf 129754385449030) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359023) (lf 999906875724562464) (lf 3359023) (lf 3359023))) (node (node (lf 6641602578041397330052) (lf 126457260564582) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695939) (lf 1008916280579457088) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 9127378952) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3277151) (lf 655430) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1543626759) (lf 138548129915004) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 774711504548495400) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101141145) (lf 130849266098188) (lf 15101141145) (lf 15101141145)) (node (lf 2039993) (lf 107760730013708) (lf 2039993) (lf 2039993))) (node (node (lf 954848893111255172) (lf 864783496760524840) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1368215) (lf 7895918118056491204636) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161129118) (lf 135800692539428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3482023) (lf 738675006653104154) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798358) (lf 131954483036212) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575611) (lf 9298113868637915480104) (lf 12953575611) (lf 12953575611)) (node (lf 15503794345) (lf 999920075568562268) (lf 15503794345) (lf 15503794345)) (node (lf 3424567) (lf 1071977664975962144) (lf 3424567) (lf 3424567))) (node (node (lf 15503515811) (lf 1135023663659057236) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1144052857240010876) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 1071931485487497224) (lf 140203773452463) (lf 140203773452463)) (node (lf 3195245) (lf 882802288686039088) (lf 3195245) (lf 3195245)))) (node (node (node (lf 6198790635083801870468) (lf 1008889888743620632) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390276241) (lf 1144008873016803372) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967087323) (lf 990890333842407438) (lf 14967087323) (lf 14967087323)) (node (lf 2072701) (lf 1062971565098647564) (lf 2072701) (lf 2072701))) (node (node (lf 10671546503) (lf 878297596391964716) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 1080958479038251036) (lf 12416622745) (lf 12416622745)) (node (lf 1859683) (lf 14765416540) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 999883785980477466) (lf 3244303) (lf 3244303))) (node (node (lf 53328528793629) (lf 1116994971498381370) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624272048) (lf 8265096202707324796972) (lf 106115624272048) (lf 106115624272048)) (node (lf 1117024664285675688) (lf 74772159496200) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3227973) (lf 882795691616272420) (lf 3227973) (lf 3227973))) (node (node (lf 11342766245) (lf 131956429316192) (lf 11342766245) (lf 11342766245)) (node (lf 5839167571) (lf 1144050660901109880) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 792718200033984524) (lf 811091) (lf 811091)) (node (lf 3408249) (lf 990899676335620164) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9961593097067773902854) (lf 1008913529384468508) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 483379) (lf 116561655496788) (lf 483379) (lf 483379)) (node (lf 68725718556701) (lf 1112510064575086618) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023726687) (lf 738668408912248846) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12416393353) (lf 810743599766863918) (lf 12416393353) (lf 12416393353)) (node (lf 12550840493) (lf 8265105201110486532124) (lf 12550840493) (lf 12550840493)) (node (lf 13134604253569890156580) (lf 1112519961656279088) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359007) (lf 11811553312) (lf 3359007) (lf 3359007))) (node (node (lf 1017911383462019235) (lf 131954281373760) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027664488512300269574) (lf 1117024660526923820) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517284) (lf 9127067656) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424597) (lf 8781713118765142343716) (lf 3424597) (lf 3424597))) (node (node (lf 59926672416805) (lf 136355549110392) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832804037) (lf 999897532694511624) (lf 14832804037) (lf 14832804037)) (node (lf 8121131109) (lf 122052099178508) (lf 8121131109) (lf 8121131109)) (node (lf 3408255) (lf 999920069864292422) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p28060 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93c351869d10fa22c440890f3062223ea458c8d7062222c2408c87d049e1a8c38f862305ae204447b87b510d2098c8788923035e273487190e901de1bac362873b054e0ccc17c8962a1d309f418490c6a1c701c4027809b107d273606680cb139a0564454481190fa1c7c408831111dd204643e83450c5a193c34790e9049e18cc40884490c32173433c481190fa0d14316864f0d1e1c7c8748071002a003487c90e30c32107c33c80650622173c04d8810a1f30d14316828505b6265a871c01d001a030a43ec24f0d521c7c00e800d217e238c18d90d501791c7e127871f21be21f4864c98b0d5227a243ec24f0e3e42fc874864f09be231c42f897313ba090c16b8623218a24c430d867906060c642c5895510fa274c19581670bfe438a3f0c7e30fc1137e12790bf03f61aa44bf88bf09be431449544df85ae193c3168623075a0e94142861b0cf215dc2c5908f12ee17fc31c87df0d761ea427e84df09c217e44bd85b70d1e1a3449cc34f082e12ea38fd0e9049e43b487a90c90d461c7c18582db12722212864c24f21da432c87490c921ea0c2c16d893910f943de06680cb1386056445050f5a1e627a434b89e4a1e71a8c34e8a1292731ed403989390d4621a40b48f071d66047c6f950f180e2096c86e4939868a24e2877c073047a3e24760811f1c35439600f80150b6e16f40e34939a1ca0d7a3dac9dd0d46280a38fd0c92195175e86285a305ae188c49e85b70b7a24e447f81b1047a0ccc10e871f0e461b1435e87dd0f6a18e42eb8522a1db003400e831321d70c3405e50e9875a0e7420190e78256123a872c26d1059434e189831b21a5438e1ac87570d7a1f8431c50e1923e1f9a86fc69d0d3e25ca86ec5bd0465436e0ec863921b31c5c3e687e4a1af0a4c39886bb0fbe18e286ac30d062e434e47186a911d143460828eb2a19f3bbc78582031be5433685f830f217a432c18590c8a197231c35188d6a1934314863c9310d46250a862c2d70c4609f43018189218718e414890c1a1561f7a85fd0bf13ca1a944b950bf8d461aa44c350bd91d21a8c47b50bb803a00340aac403018905460a882bb02a9426e316909aa17305b485bc6d10fd61c1a85ac5ed0cf105661a78158a16709b404e50b1868a0d7a377c7e30ddd0566039807101c20562857c78b0f6f1f343db50ada15a03b2376c7f10dd91f3e36287cf0bc142b637690ab8fe21cc2854c2af055601cc038814ea14f196c34850a58d8a1cec15347158fc61c52851c7fd0f61265e00f80150d1e1a442de85b70832265a850c0ed213f0a9c82686eaa13b03b41ac86ef0fc61d5a84dc3450c9e0354348509985aa076407886f18e2e1f3437840d5875a0e9403980710042007c00a800d097603540a750978a560b0a84ac30b0185424e316834d0d221a4c2f88223058541ce07282c2932f071c161490b803a003406180bf062a0c2c138424fa0e6093c1d783a51216265c2e889ff0b8a14ec4d1491f8d821bca485c91f12361534485499780e2265c4d3838b013220ea0acc4b502b140ee143903aa0ef0a1c316865b0bf127d67a682031f49265e00a907313ea1534006899700ca42324cbc0210c7a0eb400e842f087611041f58021075e007c29a854109da15343158997212625a41369076a1271a9c35089ab135e193c3479091856617e2847c9770316238a846c071013220924fac9f5211701c4027908e93eb23440d7823b13ea422c846508f813220da846c83700e202624fac43d0a76110c21b842b13ba27d443189b7138e189c16a83df019a076438887170d8a1afc3c286f108261344078508b802a0034844c0fb00c9421e7a48f8d0406386a842c33321071924176503b8cb640ea840c20f06120692127c24f20e741cc840907f107542062a6882520ff01c404e507380e20054006907f20e60274031507380e241ca83fc071071641ce04d8836849f41cc2d185d111a227fc4d1823b0a76151c22189f513da218c31381b105aa40b441b87b1049e1b14477871120fb062c0e9507b8f621ff438850798d4225fa839c071046641cc12e883b20ef1534412507380e208cc4ff89a30c5610f44ee907312fe096441b50758ffa1e12839c6a70d42280c503834d046b193c347423384660ae411a507182f2071a837c465022541b65d18bdd0d362f7a507c40b091d27861a286908f831f043afc7db0ebd087e10f82a70e461f8c39f4983941e278435089828e4b1f34392506b8516036c0dd40d581ae035425d83ad005141a6038808ea0cf07f403b872b848a1b443f5872a8d6f01dc36986b70ebe0dc23cac7c90f2941961b084f706e1418e30b85f8a0c315b41d8470f8f421c3a82fc21520ad417623583b08327064c03bc06b00ed416e0e79059807a014a82bc06d01014156171835ea0a7104c2f0878720a31fc43e847638fd21d8a827c2a70e5e41363fe873aa0970104040504983de018a823c34f0c9e40f2822c6cf20871fa436d46f78fd21bda386c7c50f421b5a0c9c1930da61f6c386504186560bb613f82eca07f0f7c209503d8c5a12c434841bb8c5e06ec161503b86920bd281cc3d3012540de31685bf206b070c296503389c213f2818c2c704fa063c148502f83e6078c1614bcf8c4e18a45e74b8b86560cb45c5502d89c2148a815ca5b047e298a31ac6230c692ade16382d1156d) (q (ReplayFast.packedGroup 6 0x1aec39882910302083c132881e81e3093c35f869d0f6a03c44688a070c5a0d1432788510d1e256c188830d0bae23ba078c24f0d7e1ed440680f102b20c3434e88db128e0c4440a47178c46180481f863910d21e120acc31305c60eb41ce862d21360d14327842302b21a3c1af884d091e173c33c46bf8f6a203412786bf0e2e1ed418686be8e2f231c4988311218a23a235fc24f101a231c16b87b501e2188c42489730c9e2774427885310b618e43f286bf0e2e074c0c0885d126243144748591041e0994416485d875a0e7430d80b301724354247818b0cf2162c4e9485b8c02180c4d980b9126121560e982a7209a1c42429c2410486244487488e8909f01c40d581b1035e275c86e89109093437c86447b581e2093c406884f01ea42fc3da90f5068a2144878862d21960b5c1718623003e00541af823b04c609b485e8325050a02e416188490356071c29786390fca1afc38b81d3031620c2427c24f101a4332426c62d075a0e942f285e90d22265c25d48498bfa18044df484786922142149c27d05251ce613e862321ad0a4e39882928d871b0c39c483f84fa0a4a406c0f1087e03ec846471f8c5a193c34646f3801a007418680c48b2b1fc43be40f1849e03c42ca871f003a003440688db14261a944c5883f0de62042077d0e101dd20fe00e800d017a251c1878815a18a23ea406c24f0b2a1c7c00e800d0d3e1a5c4c388d7101a250c05e830f218a23da406c01d001a2034408c30b017d203621889aa8f63130c26e4595a1da1652379c431135d1656078871f049e1b0421885950d3e26ba360c01d001a176605f831901851656218896881e31c7c00e800d107e1b04127871f107e17642ca8499095612c407886f321da22fa379c24f0e3e20fc2ec85950962126425580f121da228c42a80730de624ac18c830310e6252c39dc15b21a11bce00e800d051a431405e831b11c51bae18980bc81e3188c0388015001a0b4c4518863138e422c0658161106e03c404c86eb00ca1b142188785207e26da2cac64f0c5a2784348868d06520d241a7834d0b46228c468886301960b6431180730de6185c33c859504e21cec4ad891b04fe06bc120821f1d8204f47c5473b920e238c87790c510e60c6449546f38c46256c48d89ed04fe06bc2ff88b08d7b099410745d98c9e1af42ec85fb0bfe180437986790b1626d4218899a8de7431c327862d00e6136c24484870d2225b442d889d10ee0d240b090d112a1176600e800d0bb21b062448487017d176635e90c70c9e18b431185d906520d241a686f30d1a126425586c1109222fc45d88b511160b64408827f02c221f437f873b02820a9c10b8f0c8d83193c31685d90de61a34255834d06920ca435e90c70c460b5c3d886390fba1b1439d86c1108e213c42e81af01a60a9a360c64f0c5a1a3425590c710221b02379c68b09b91b0616b834d0652431c31180710c721f743f386c50d821cec37982a7035e241c448816101e2013c04c88148f6309fc4a58853112e058464545d98d7a431c327862d0c46214434786910b4616dc2de84990956176416c8811101a1ec413e827f1152252c48188970c3609040b086790b9e324a406c8bf117622d444588cd04fe0cac0b087238366428235ed0c70c9e18b43118071068a278487888510d1e126426d84ab0b4616dc2ec82d91022213447f88bb116a233413f833303660a9c39f86bd0e46087411d809d101923fe31689e1095643c41a2885109321a3c2db85d910220b642d187b104f609f483982db11511ec631187b1122e25640d7833311611ec631181b10c721f74362873b0f0a1ec415385230bbe104c4a98335113d22a631188ff125206bc199827f116121a63fe87dc909b17ec2ff86030cf20c342c589348bb3188c4248847109e214c42e82d7035e0ccc13f80d3054e1cec3a186c50d821f743c686390bb2104a41fc84d107d217e311885e907f093c41f8a030d4a25fa41fc71f049e4394485897b11ae21a44e6898705ae090c45489f921c620fc12e8923065a42724fcc9f9139a4262454c161218e22a24fcc071035606c40d789f9124643762db834d047125ee12780710d4a17f445f90f712f608ec11e90dd120d43de038804f0132207a847c0cd01d925ee16b86230c721f9435f871721b6076c0d8908f0a5e25ea86dc2d70c46436a872c24f21ca20fc352881ea1e71f3438b50e980e2094486e50e580e242ce132809c9217238c35288f6909b0d14426890b106e0d14426890b21e22052485c071121642cc48d490b80e209641af82ad045d213638f824f109a439410890e900e210c404e826d121543a60388015001a019404b826d134543961a2885105b2188c41f881b0bfa192419982ed10fa1d1a863c07300e212c40a850738c5a007400a868f0d22265c87284b120e5214603982870cb60bd2426d0c7068a218c878884f109a212411e885104da200a75dcdf31c4604746ee4851909a21240398071003e00341af82db2152067c4288847031239f477881311d75431e00e800d0612258e18780bc91630a9c39d887d8d8a217e3ee863890230334065889e8e3f093c38f8811118e217c47482d710fa43dc45890bf0f6a43c448881af13ca17f485f862306120be4863895504fa0ccc82782929163007400690d521a602f243ed0f513d20c4486f48118e3e) (ReplayFast.packedGroup 6 0x80c27b86b692ef01144bb497f8a3a15624bdc06b00d125de02382c290ab014c02882d510a925ce83d81d28f831f042c046cd8ea61b32034c3d90ee21b4403a406780ce002c034496d854e1784828873c835307b416141a1835200440d0408f80e2012c115808e92d300ac061495f82860b0a4adc4610bf123ee47d83c3078a406a4acc38b00c125560fb82c28e8b0a9c3ac87448df31fac37c49538046030a4a8c4090bf1252e01681ef03511cc61b283b3071200bc39849478d921b463f586d092870d9c1d8493d86ca00d41bc48bf80e622fa49cc975131a1a744c249358cb21a4202fc0430056017a498c4d7090524ae15682309253150c0d247d18fa21782491c0d70696053a48dc01903451c0e3d28702922f1e4c3b847bf8f7e1fac3b8491187da1252485c3ff0919241e36a870902e91e263f18788920706dc118470b8ea61c2a47fc5750ae617e2468c07111a123ee3be8ffb07923fda3bec3bf077a401a376c6ed0ef923de01283b091e7039c05f48ef8d1612fa474c3b111c70da42fc48db8992120a36cc7530db1235e07380508e131f2438447938fd61e4a468c09101262336021809e918f01cc054906e917f02a4235811291770e3c43948b58c6218b426148a98c6218b425c48a38ba2171244dc3bb1136134c26a8f2e91370eec44d8fe509b23c6244ed095017d226e1d983bb1f41225e201812b09212246017806490e721cc03b488b880e02fa43ec28b051200a2439c70d0b051cb63d0872c90d307dc07c806490c700cc1d9873090bb06c4816485b89aa0f723e2c7a10f89130601a837a897b13041d084bc909f0e8c1d584ba909b16ec2d983b0909318b41a490a68d2318b43484847805e0e1c1bd46db80a21b6c3f486c6908737d408f8f1490770eb41ce883788061252418c52b038d20ae3998770904b01dc40fc3d710371b643a987788d971f6c36548158fd61efa1d2c54f089903561d683a501aa0d1425c480d8852130a404c1891e910bbe13f810505dd200e13f82ee8ff71ff43fd478588b604f4085475d85760d7a3a3c6bf00ed1cce3f5875c8e630ffc1bb46f38dee1b3a362c07506de1afe36c87530ec11aee3b387db0dbd005600680150c7703ec03045d78fc61cca117c7fd0e8d0566311863a804308bc37980f1004208bc2a781590bae126435d86bf12d2269c4c7869f05a626bc25589930d83034c38b46bb8d761afe21f86c08d7725a44d3889b0d3e411c4d745d782b21374244807101e20084245822f003a0034412843f017d122e135809c849f186c062422f82b2121c26e8159083a10c424384350c3203c4010854f00e212642a2822f049e211c82385d3013a20ec418882b1012200c40d86230bfe033419a82d90c721f7436287470f0a175c176424f81e200840ac841d074a153c1d684c32152093c134826b103e20ec34f8842849f01c404e883b10861a7c245881e845f0e941d7854f075a01c433c864f098614e411785d50b960d2c127422f84d226bc4b4869f134d00860ac86bb12fe00842198435083a27fc43189c705b21a7c0668a07208e228c0b086bf063224f4301822e8d7f1864243864f0cf218b421a83af073a007400683f90d7e02f2010c159003a00340108489017e10fc4d140218042056435d897f136e1b0418c8441127a27fc163860f0e7100860ac86bb12fe0ebc1d6839d0042007400680bf018a110421482850c3627fc1f5869f140e18b432786790bf20c5c280859a8d771aec379c3130de51aee189801d001a10d487542938d760a4a35fc3170b360a1426fc5010bf1105606983df08290956860883e845f42b441f415982b21afc26f83a501e2056435f87310c56184429e8021075e007c2a484ed00e220542e2834d036e08bc12a88368d7f0564078883704ce41fa2fdc27d0c0621222eec3f50bf1175e2ee841289170d0c1af424f836e08ba0acc01d001a122c30c861b02b20c4c062415981e2153c0ac85d120fe1afa0acc0f10aa2153c24586190bae178c22782e70c3617ec2f28545003e003434782b90692203413f81590636069c07d81f904d620b441d90d3049e1aa44bb818f1255093e12788498c460b34861448b80420ebc00f80f10a8a14e4276854f10920ac417082dd0bae122c40a484981e2153c42482bd0c5a175c134835e909303c42a2854f003e003442688490bae09a418881a7109e214e0fc885185720d7a427c31304d200342a883a50a9e0eb400e835f05760d0c25f884f07f20312427c41b01f61132424c84d00420ebc00f80f10a8a14e4276864f102a17342458679062642ea40ac64f0d1e2124848448b80e203c440a864f00420ebc00f85450a7213b42a785d10b9a19e4427848b07ea41dc18e820f03de026c35f484f875a0e7400f800d091e41fc18d882d034e207c354902b210e23ca426c021075e007c07885450a7213b42a783ad073a0a1418683190bae193c2fc88490b9a19e41fa848e9093193c1d683a50e3e24e43474815869a16f40db8238901b257c4a586a912a91ed61a685c48e6327744ff86a912fd1afe41d882d0d52207a2ebc8491305137e4ee9079140d0a4621d80bc849f24c4354892a82b3007400680c481e31ed4127880d01e2212435f86a9117e25fc1d6839d02b224ac18c90d509be100c247415985ae188c13e8603218a18e447187df0b22))) (q (q (ReplayFast.packedGroup 6 0x115622b845506fe0144066913691e70fb4479513786de0dc41bf838107e2138482950f7870a43da89ac38510c544ce10a8082a0bf0f3482f44858cc6135c2425131859a18da897c65b06921a3a874c3470229145e09d84cb21d1141e28385170bf144b664990e322571b8c3cc5129878e04c43f844eb837e13ac0bf41e189ee449202fc043012a264c0f0805ea24f136c24640f9825a217202fc0f900bd44962b18580a247115c401495583ca2552890c0ff01ee0b0a474c66b213a23a288fc3c90e7d264e046899320d14476115822d0585446e1fd909ca233117c88bc4db091d44560a5814d0585264e1a589929927132c6495113824e44460548114a21f280c364510d86ee0de42818f18a2170b0c31f855ea21303f40bc82c2a20f04cc22d810aa20b08b446851038092012c161495f828e257a3b5c3f30f061daa3c0c3df09c20fcc27e87ad0f0144060d889730f7943fe1ef841307e616543c350fd876a275a87dc5d3013943e601983b521ef101c1bb478f8e8a1e3c20987a508aa120287ac01903490766852871103b1277647f89dca1e3171c29785caa1df03f407a82c2a1db03ac3a2878ea1d3438c0b686e18e121b823f4c0fb0fd142260159088a1cb049c3f450e3879604ec03f50e18152437e01590d78806435a86ec02b21af03ec05f50d5882e0faa869c041078e4346098811b219b01fc865d04500e943261db840d8ce2103424a50c78ada277603989dca117422c2fc50c380720142853d0a700e942fe0fe8076a17b41344e350bb817a188405f50ad80ee429e35f8370a09b413436e509d8ae2426e2b785f8a1330e04108851d0b8942564ad85f90ae20ec23cec3930f3942461b283b5076142360e48052911700cc445493d876a24f2845c0ab07d541fe01181a2927b146449e46bb88220dfa063c3810d76271a060c0c7001e030283dc1fb00ed41e623685f8a0e713840d885230c161ecc3cd84fc92870edc2cb86710cd6256c4a185f8a0df00c40d18023017d417628e83808c8b191403a50078ada0824803505183fa416c4a38076a09b1b4403b504b8e661b2c509ca1300ed191636986cb00a115ae32287430ad540fe36e86d100f140e601a851906f91a561a4865b0d29137e28584de8e8313f43d68740a06b0e541d1859aa0631edc39e502d80661434815c38506f1401e2e7859a939b0f344e64f8b8ada17342cd49ff93fe3cbe2b8856f1e330fdc20285f89e2b11640874c9388a612025e7c761156f1b6403a4a13a0b2062c1b84a0f8a1e068a503c5d30a1e166a4ebc02f080e275a501c6d100e927fe1da85d30a1a166a4fcd04300fd27b600b806093c317cc28d49dd879e41724ebc38706ed274e3318582939b00e482f450582f614124c5c7a90f650e0e208838291f7084404948ef8a561712434c52720ed001e37b84590216001c39f485d8152044a400c3b30066262a3fed02f04ed1fc601c807e8fdf080403b45058a0a149c27647eb8072415a3f4c0a9017d1f8e0f780648fb708544e34785827a1e14000c00100fd1f6601180bc83e3158c10a85b083c307840f882c28faf00e4367904320ad1b1603586c48fab0eec4bd47d387760f6235bc3610d6d1f4601588688f9b0f3c47744158c5210523c2c06f0f091ef6313885c8f57189c81645258c4e1492291c6270a450dbe1b0836e86db0d841b6437186c20dc2209c62908251e96314903e8c6f188c31b46398c4618e2341c6250d051a16312868487070d8c1c1410980de0422087c06f021d0436037810c87030d8c1c0410b80de042a041c06d01050a5e13e8296851f09f4147429584fa0a5203ec06d00f901fe036807e86ff0d8c1bf407580d601d203cc06b00f11df647d875987761df2359c7590d651d463ac87508e4f1d64393471b8eb21c6a37ac7590de91d0e3f187428dd31f8c374477f8fc61eaa3a9c7e30efd1ae63a986b88dc71d4c37143938fd60e4a004c7eb00111b9e3d286e68f1b1e943c647838f4a1e0a37ec7a50df91eb63e687ac8f531fc43e8445d8fe211723d0c7f10fdd1e6e3f887a88e931fc43a440a58ffa029237fc7fd0dfd1e463d088008d6b1f6c35a47678fb61d9a39fc7e90e7d1ac63f486b08edb1fa43cd45e18fb217823b5c7d70bc11d0e3e985e08e831f542f0456b8f7a15aa22ec79108b90e4e3b683928e7f1dac1c942a78e860a9a39ec741054d1ba639f82a68dcb1cf415340a58dca0292373c6e701491ace37480a480131acc00446b98d72002235ac6b500111ac63588008938f0f1c036904a908f0d9442342358c5a08d2260c365098126de31689e0936b01cc837411180e6044208ac0730229045e0398116811701c404549af80e240e2049c07101251a36316868c93570b4c55b42f5850e0bd234ac62d0d291a3e316868e822701cc08943eb86ce0faa1bbc36506ed1a4e3168692934f18bc81a452d8c5e14b24d1c60d206113b61b484ec86eb0d941ba437d86ca0df21bdc36506f50de61b2837882ff0a240bf409180e20242046c0710119106e318841a811f0f4c047486386ca218a4cdc623179d1f261f6848e8f3f1f243cf495b88c6256a4cbc3b3141d264e11082c28f971e843e5498f8a0614442fc498b86ca0ffc1be498787a608a42e24081808201b41b186c90dba1d94028805300fe02041bf80cd0672260e0d788548d6f) (ReplayFast.packedGroup 6 0x34469448c9b22de1b443b892691a213c56141827f1e294a261b0806d0082458e141828122c601d23dac7b50b81493e016924ea45b00c491652878cbe1612942c28104fa06523e4c36f0f9201d2463c3610d891ae61e0836100da0a0c140803907b21ae43bc4507824e231a231c4630a0d4a0e1dd921c83c307fc0f0512788be449a940c465025212521c1c51d070612ea833c21520cd49fe2968558a4fb448403250d781f6435a93dd1571036490293cc7e10e9549de0588028a4db0ef493652758072438a939c4530905238e1b388e2a4e3073c918513b842244ea937c36308a60f0c39f502b806640aa1bac50d06e940e61da9038a2b30f048ac9156a4db133c1eb44a382760f2c2658453094549ae0548116a4d30f048ab511f879601fa2e4c453223d170e2e483a30b85499e0548110a4cb1a4c42483450645498e32486668c1b183441f5261893a483292fc47b23fd18de16b863682b30b5c0ac525d8c960bb292dd0750fd949661179082a4af0a6c0d35255835e074a929c609107d248e0398071124549461018f4ea49f07a40d1524d8c92200a925c34d0d251a0e34d86430d0549261e089f993f201d2923c6370cce1e863d087dea48b1254921c4ef07da0db284cc64b0d05279601c910f00a526fe27790a693670f1c84c487790ee279423f89b2913f1fec38848858cee167243bc87708f611f44df487790ee11e4442482d8936127c44f46e3905e20b4014463b805618ea251c6e30945452617382c2a1af00ac8a490d6a483048403c523f848a0b3c123523d8cea17e291dc1cf03fa092a8f3c3cb23cd1ca63948244a4730ea42e54917922e120a91bc3a9005148d601f813500fd45ae07d8066923745ac02846538452194a3d1c00b12351b8e3d186e300fd48ce1e0803907b2455402952318fa6455482c522f8e5601e2916c29b033d48ae09288bea453029c07980c2a44f131c1de83da91370f6444d83dca2f70eec8bd5179873245e2912c02f06f5488e1668294a44306c4292c4e10a49228e1e982291145487e1df83da91ef01cc23782f311ed46e61e391b08e83158c2b48740a133010482187632132415a085c459023a042a8d8c763208601048d8807f082246e22c4c3b70756162424a521d807a0e0290dc65f0afd1f2608c87c8a433080445d52178a1e166255bc1210f33120c55b8798a42b02bc1f5400d801a0dda909c6f300e9484681782c3241f0d7413841e786ba079c13c520d81a61e92905c7850d9d48260a48116a40f0eec8ea520580720f0402891998d964662850c03907821b3c36990430d96415c03f805300a2032c19c81af05aa42828b6d16d00a1480e01e805092a700c44a981a6a403074c86cd0d90c7147fe1ef83f2a0f71b4483d51fd8ee20f6a8fdc6d10ee20f724b6c4e112d947e608d8074a3ef034c87f51f58d961dcc1ee51f38c721e6c3ef48f791ee045287ac00b21e947c61df83d8a3df00c406191ed804606928f5c3c7236147a61e083d6a3cf04f43f851e587660dd28f1c12b018147863008636890f121c30c8678a3bf12c41a78692a3bb188c16c80cb0dd1476e01c916b00a50556142828b02a9476624e90fe8e4f1c9c3dd46db80721b6c82b51d78ede0f623c2c6f720860f2c3c251d58da21dc41ec51d38a02256a06ec0dd005101f601c807ca3a30f041ec51cf90560f62898c6032261473611787eca3971d1c1b751c987560e848e3c62f0c5a17028e2c03900a5470e01880bca383410c4e351bf86ee146a8dec563077e1cfa4fcc03913f21b3a8ddc2010b0546e609684baa36f047c22c810aa36b114c1de8392a3671b4c368875f0ee20dbc1eb83ed098a124224bc041070112462488399092d46c6020837e80bf050c02f498380721fac03f805300a20ce4065823d130546be14c80bca35b00f41bf51ab90560dba8d4c11f00e9194e1e990688b4315040d145998b320e6c2d041bd805221f40de82c28ca3194432983b0a34f193c33c51a58c0618e28d1c64b10054686303847f0ccd467e1a685bd046946762db8692a3370e3c8ccc77307b1465e1e083d922b6415a8cac56d0b39464e327869091b7114c46d51838da61b443af906523060dc28c8c45f079e0ec28c7c20300ed46362e783d30b89462e8a987d287ab134c1ea5189808201fa8c3c3eb2139213e42784b9069e1a3a8c2c0e921fd460e01e86c90eca0144029838105aa44028c0c75f22ff1dcc3e9498b93161ef222ac03d08a611528bed0f30e6943a6874885ca2eb074c8ba84fca2f700f41b086c90eca1dc4028837f07ae03a4267816900ea1b1436990ff0ebe182c1b851798756166a8bbc1d3206645d63cd8712a2e70fd4200909ca2e345bc40d9156a2df048403a516da2aa0f5a8b5c9f90d8d45a622c8480a137426c3158556a13716842cd86512135459e2868800a2cb07ac1048278a2c71ad436951618a1a3e2a8afc9f90edd457626a8131078245641eb515b8dc61de28acc76f20861fc28abc4d507ad45563668778a2a71d9c3b95151903601d28a7c5810e1a01da8a6c81b00ed452e22c83928e53410c3944083879604ec0415149802e01928a3c46b02ad45162b685c6917f052445f51438742022442e495981f625628a0c0e7018544fe20380c2a27b0ccc10f513b839209ca89cc4f706d944de02083c700fd23ce1b788f300a1)) (q (ReplayFast.packedGroup 6 0x49f2072c0f3014e03928cdc95f0a0d1f0683284f703fe1d7c8cd87c0a543158c3e051e38536478a6dfcd9703c236fa240c459023a1202056c0d7015a26d294fc22d029a26ba94ec3d1253a2344116822b22414a760f78043029a021c8829120a5370d5c2688170a53300ac07d92978152049405f529580de11648ab91bda37a1dba0d4c1df03514a4e003876ea52302b408b528d8086256207fc043005a01940f7804301fe08ac882c52b20e103fe07f912112be4412945c7490dc94a160548125238532160378c84a4d711ac935521183920d5c12551b3805a083a8b1d113091e19d44ad511389261244200895aa12b1194889507f844a02441a18274a0f3003c83f4f4388b2047c2414eb1829236de4d78017022d35461cc83ab0b39264e02589928b130edc2cc85890b3d351e1df83bb1b6d34ee1058d358cee1662695d14d07b1349e6c784d31b0d348625884b5089133a6024814b0832029c07a80e498af0edc33b8c5719b9338e26384d31e8533761058884998f0edc84a4c938242324a658c395251932861e291ac991747649364c8588b61cfa63dc29b12a6068407381c900a931de2e9921698e30efc1dd900298d711642298ede821b116c099810c98cf120c1c683d6989f13540874325850a0a1c1924b9785160a1c08a46f381b6035c8e142a59df2047c758410f899e13648124109854a313c379867700be0edc0fd80770d9e1bdc141827f04fa33546458c6718d6046c084810f071a1b443b891b307ae0c54182830f02ca2e5a633d28118bb0fb48e5405f854a017c62740f9824a03e2626c0a9024a00c414d80c491b711bc83c405f91b613bc626805e98af0eac249405f80be331a626d2850a1e32c246dc8db0de60edc33b859f0256100c2c446f38de63352602c399117f0eac2cf46f399ba1bcc45f8c6722de1b443b88c70917f049445f8c8b22de1b443b8922719c5236e2cc86770cbe301469d8d2719421bcc8b7812118ee1b540928795117e236c6954c058cbe4a2c645916f0242135436a91710f2a2f961c6848280bf017c9494be3903e01d2536c013004e067a084c28304fe046c909810880bf174c02f497b87a2024a488c3950746167a13dc3f50929037e31880e10585017e645805f04f601ac06f83b70cee22142cc83a3075615c42b784ef0a16244401b808d025a34d45f185dd0929037e13d805f01be0d84035897b14da458c01b808d074631724bdc27b00be25ec06fc22907a615b48e386530b8e09cc04880df069e40ba02fcc8b2522017c0358c7b190a2f941db8677110a16641d183ab09de024c01b891097cb0d840358a6d22c600dc04983a118ae348401e8c0494db09ec6268a6d024211bc8bc846d17ca137a642cc7b025a32141db8677110a16641d584ef19d234d6141827f023204a403a86cf0dee04246354ce98926125426283ed06da1d7c3b98ce9243e3352642cc7b12f704b4141827f242201d436786d10dee1dc4084897b1a6a351c6428149244e3542908c12119b931ee948827b06c201ac1e9856d231a471c2e3852b110a31ec4d78017006e01248b19211023229b41a4811098f709ec096834f18f6050c9084c7b850609fc53680750d9e1b4437b8771021231ec63b8c71a45231c2948c229010e322c62e83ab19d2315c33b859909de33541df927e98bb31742cd859d0a02142c33b866d19d225ec13d812114da31345f2907898bb0e641db8ce918af31344bdc97b19a931366268a6c92f70efc4bd4c4d82322172536c121023631ea533c6b10d8d017e2e9805e85eb47643e9405f80be19dc1db82a500d616742cc83ab09de244401b8c4f0cee0edc2ce857107462f8c04a9069011a0d2c13d827f03ea09e41ae899302860bd4536405fa52233742e9805f054a31348b786d10ee231749148c5680bf025437981f514ce16741d1805ea5230e5466e929125270a9462752918de6017a947c29b0341017e04a8043011a41a41a5827b18d62f8c02f4a6784fe09f413c82fd061a299a886c3852219001e0378006a4cb1c7c932525f8c1e497a914c3bb22ad0f561df83d4a00f08248034877823221da911c5ff0c7145962e99164a31b08a48c64a078412281a052c28301491b9e14186e68d670a0c3594683805648a2198c3310d05125e1e38496a1330cdc84c51a58c06488a87bc03321ed468e16691a4a1ab0cdc8d1446788ce43523e0c7c106e114162b98504a51b0e8c2ce528b8cee3372488c36105060a0435891630eb60464488836c94fb2abc53e86a5156149fe8ec83d8910b0edc44251d990560dc2803c3b703ea174c016850f200e068c0bc918982f633461c5927e854b33441528cd491e7049c87046df81ae055a35ac357048d08de1a082368bb719dc94042a5850201b41b08283008200243b286b50dbe1ac43b7875b078e23cc15285db23120dbc8f491d906fd4a1685f81fd0dae1c3c942528983de019a8d7c5630b5d3c562d484a49a231b3c64dc76d09492566015895897e703f48d746f3823e46a43798f1491e734444798121023e04641b0806d05060a0466a8bf306de0fb423d91e90ee200240208c710fd300ac3f44bf380da0a0c140875b0d62010464d48f3823e04641b0806d05060a045f986b10d9e1b1c3ad876f00ee0dbc1b8847b23d231dc5fb80a911e6014c018818b19712fce020803917e5) (ReplayFast.packedGroup 6 0x36841078a3f039e3d3a0b9c0550146332c3e087ef0da61b2c36b872d040242b427781730392368482c8f9e82e700c404f92a907a641a410883311e09052e08d921319f9028e05180551e09028e665814b014603ec0b9417586ae05d20b9c7c1008601543f185b104021fbc36b87c503ae12643be87ef0d9e01ac1b084f71eee3d942b1926f190a3dc42838ebe8147052c3e080551996028c3f786d50e1204b40738fb309a20d5c0b941e185b218e2051c0430fc6052c3e08ccb0fde1b4c3af805501460dc2086c2850185028e1c587ef0d9e1bdc36b872d0402010c1b084f709ea13c465d8f65197232fc65e83c324fa1f440e481e512be3afc08d8cfd021a321405185650e8609143a5819786660bb20a5c7c100aa332c0a580fb032d075e8928fb0832f1fbc36b872d0f8a0804021804f0fc616c40cb83d111a2084435a81d703c2408a0ebcf7703ae3d922d8c0430fde1b5c3968201135e0844198c6b51f65052e07d814a832f406c0f08f7282971f0466587ef040201547d680430fc61b4c3af86d70e1e052c0a692a303920cc427b9139032e0fb41468cdb12aa0a2c4b44331997632fc4aa41d78fde1b5c3e5872d0f8a08042b183c503c216c48dd923f048e16bc12283310a42227c0eb4d2588ca045a67ec11b220d332e02a8fae98e301d4368877124d9300e30b851a97cb1044225472b8e561fba3a0c3bf235d15ee07d91e285cf1adc0358361077600f417a87d30e8213d4173857b0ee21dbc3b9926f06de0e4c3b186cb07c21c6244bc3bf1a550b9e3ad87610ec61b34941905924060b540c5910081ff1dc43b9904b20e501563e080ff00aa0b9c7c686b700d60d8444b92cb07b234ac3b8876f0ee61b4439987630d9601d41b7837109ea15ec1c983e108ee3e1438cd2312506480c16a81b103a60fcc3c18718912f01ac6a38d811b2601a408d81211aee31c46d646ed8776460a340c4d502422f92173c2e70d6e168c7c283bb0fa6366c67e8efe85cf168c78b8daf1f9a1f4c34092c480ab1f0402a87ef0da21dc41ee820123960f6490c84790fa60ef41738f2b09b24022173c2e71e52136480242e78cbe131444b416b819a03b437691fe80ab1f0407f82e700aa42fc7a940558dae1b4c368872d0d961dc43e983dd1b6a3cb47b5805502d648ea173c0ff05ce300a64fc2db058531c62018c4c98071f0480583d90ee61b2c6d28c0301ce480c7d24c039f4a0f643b886d10e660dc4277836f07da01d408c807703f648c40e4906e85cf03fc3e0809f011e168c7d283bb00d64b7c03487d31802300c6c5811b02421dc46bd8dc30e6600c4173919a8eb3080c7a440ff80861f043ac8c7101fe1adc64f92e51ead327e35b8f4905ea13bc1c5802d03de4a9c83d817902f614b207fcf850d6e327c7a4838b07a607bc7608cc9199603fa691c4ef2159327e1dd806b00d2046c77f4c719e2e3f3463881190236048476890e11fb131c61dd8f1700ea1b443b883d709b23f6a3acc7c125ce1adc10087ef23961b443b887d307b20f7490c84c50cbe11e464f875918e2225e22f8896993f0ef464f8f6f1de9327e1c5804320921f8c69184d9193e3cac64e929c9a47402402187e3071641246918d25253941ee17a87d309de1dc483d81a2a5cf4b9c7d252e989b20f72973c7c1254a4b8c903d20700ed4b9607d87e2a09300b482452e383fa3d4a8e4d1c911694b862de85bf0aad1d063e987710ede1dcc39987630d960dbc3a08370a5bf48c43e981cf20e51bd637a80eca56747fc95987bca5bb18fc16152c3807a1d0691891ad0702480c06692c28acf159c3a052db8c56113296cc34104614b5e32f8490a5ab3b840968506a5a7039c06052d186c21d8c22a873ea59f158c1e2873ea59b158c1e28392a0a70fc41f79052a58f0d1434951ef80a2014c07381c923dd0fe61fc92c6a3c7100c8f147c18f823882954c01925514b2e1df83bb1f9d4b263b8885a99fb1dc439983710ee61b2c3b78763007a4874901805312e71ef40d880eb12e533ee8c090648f73105c2fc478d8cfe04cc22d84a48d0300f41dd85a319fa33ec3b887770ede1dcc39987910ec61b2c1b78371235a4874901805309f213cc1ef80cd0f7a06c407587b30f721eec8518fdb0b2a1ea43c687450fba13641a983f30cc2104c34086390d5541ce01e83bb0ee21dbc3b987330ec61b2c1b78371243a41cc02952c5877648c43e987710ede4b14399876319160dbc839921ca58f02ac23352c58ee21ccc1b8836f0ee61b2c3b78763077648c490191ad243a03a4961c7a5215e1ef2960c12d09494afe3e983dd1edf13647b74055a40601540e78f6aa57b0fb48f752bb839a40ca356c3570cfe1ab295ac5630b054ab60628023034d1f0670d92ad0f82389a3dbc7b70fc91f063e08e06a55b37cc9568d59256a4ae63e983dd256f136472552b58ee21ccc1b884ef06de0fb43b986cb1c3e48c490181c901ce0a6c8f7485fa146217a959c7830f7147b63059033a0661eac85187a6a28305b4050914085cf04ac14d836f06e20fb427791e3018a0b9c8f652ada55a3882958c31503491f8e016838b0fc54a8627b92a0a0170efc1dd900aa55b4ab471352af91fe171a956ce1f07760f643b8873320ca4a9470352ab824a0452954c29b03494a9e2ea8558a54b07bc951c04324fb0e2c84440f38716)))) (q (q (ReplayFast.packedGroup 6 0x62c5334a6988ee3e346d2491b82be05a448d498382c6120a067c1fb08ee3a2c4c190a7019e13bc66549838ba607ec08d81211d1231446298e6b199619dc1db8cdd0a16446c940453f8eb61d8482186cd04e90026004829b030207ec23b81eb034213bc28783710eb61d8482186cd0a7e32a46c58f35194e0f044c1453f88ee39e2081c677076e167a004c009013239c408183710ebe1dcc3b086cd0eb6410c0fd90a702323c142e983c123d2131462b82751a4d0a962a4859884eb471489d87ea82070dc43af877308ee474479a40a58ba247c4757400983f613bc7388009014a332c13a818b13ca01d436887711b1e361c0818d8484eb01d436887711dee3bf40818ef8814b11dc0524009813239c427781fb023233542e9859922f2332c66182a5031e061c0c58009172e02a442e811505e20bf4181827904ea29a40f181f3047214fc2b691c7044617040a29192854b046477b8efd054a35f477c83c109a6217401c91e9025a457a66ac4771e15330e2e990348df711dc745410389a647a2067c0750da21dc436a879509de07ec74585d30b32197c7448e871d1a134c63340a59ea6062c4f28da48013330c1b0806b0072014c36486cb0e6600243b9836f07c6029408f847b23d23b12052cfab078200e402986c90012476c08180cf0246029437d4cc39aea047c6d14a679b32330c6a341038072476c029810314cd332e2e98d34997319dc2c44741827644da113c38b22d5088e1118226821b0a2c08644778076025465c803b03d21d0423b4cbf824a217265dc62f0c56157265cc6b71e9e1d0403b86d10ee21adc95f87410d6e39bc4688ef6993f0a14144819e94930f440a4808c8e8300ec3a08095812a4a3246bc75f0ee647423a0c741007607a40fd8855a45a00649724227844e0b0a3a0c2030e823bbc73d8f4f1ea21f06934877b903645ba3a0c03b040604ac36d87410236438475c4741840601d436887710e82474492847419d021f4c73f471986e20dbc27783ed0062081c14d812b25591bb681782728db7080c77745ada05e442a292c0cd21fd13d61428c9e87c3321414d922d09de008c1b891c30ec2039c36690c2867701dc36887710d9e410c1e089470fe2058c8f4403b807636841f08ccb09e90a6614f8299067513d635b803b1e9d0f8601d83e103d649421f0c03b24a207ec7cf803d006248b414d8c85004613bc1b890a70ec2046436688d701790cee17382c2807700ec19d83e100ee1b443b892e91b4d11de6918c8487c329240f58d9f197e0bd219dcd7f007700ec44b823b00ee1bb419d86d10ee24ba47d4433b807601dc11d88970dda3c0a173c68b07f24aba0d6c04b220900ee11d803b03d606b47b782e71f52364c97441ad847606b41738f02835b08ec78191f10ee21b4403a83611b7e1ccc1b7847707c20dc427a87730d961dbc3b186b70e3100ee36d807b0476149401d82e70d6e3d3201dc6b706c20efc6df91f122e21dc43b787730e661d8c365837106de13d41f0871900d60d841df8dbf23e245c43b887770ede1dcc36887330f961b2c03a837106de046c27a83e1035a00ec19d859507e506b6029805101d20fcc3bd8595014a0cec0d686b08a4b1adc777433b877e158c3d987210a4a1d042d6833b04351b6e42a8da110aa1b6c04c8e870072335403b90ad0da613bc36580530392321403b86b7047632e465e87c11975335635b81fb24a207ac13985d119aa33647d883cd1af6351a42ac8551ada1adc6c881eb1b5935b66b6885590aa234442a83c10d6e474435c876f0ee6227c82186cb191e260a7c6d1d1113f0f043b8876f0ee61b4482186cb00ea1fc40ad90c290ab08ec44f8fd88db721546d082111d0e1b6c03b86cf2086271c7cf46db9d0e08449288f051f3e434c1e38ec50db6039c2b24855842221546b691970082367a42ac21110aa08ec7c68fd9912e01dc36886ed0ee239d49748ea69f1b084442a889f8476227c7bb82e71d093dde0f58f6f9b2647c27b5c2d724013d5e1018f549e93198c95a4f2d840e09c2795c51b0ab53bd600c801100c11efe2698663243e1efc7604ed18bde19e2760c5630afd246e01c891a9d6318b42e14dbf80d636be8de91f09b5b47446c9c7711af71ccc65f83709aef008c00880c49a8f1b2436e8982997732ec7b24ccba15a13bc0f58c84997f13bc6424cbb878e460a4a3c077128e430a3e0c7c100ed3216103928e8f830f3401c86cf0da6410c365807f20ae1f040284a49840636424b4c8db022d24c68d583d891a30f04695489f840639ea42ac039232d1f8e2af855d09ca146a3e0c0cb0672085c42a477d8da21ccc3e445dd880217723b5c1210e711d0e08d813325351ce633189308d6b33f409991408c8f189431385ac8b63119409484928acb0a6c94244f186e20dbc27792bc86630efc8e742dd9e6a13dc77b41d7899649ca0b9c46b1d61028e095849080ab01547c387c119961fbc369875f0d961b3c3b186d70f8a05cc10080a300aa01ac1b081d71b7e42b48e586b709ea13c47b28cb9197a3ddc6508563078a4b3c8dd83df25a2191c3b541d780aa3e7c3e080550146332c6d087ef0da61b2c100803d215a472c27783ed053647ba0b9c7c11996028c04f808f02e6075c0fc82c50c7e0b74100809f041e296c52486030e71075e3e080550146332c1008173013e) (q (ReplayFast.packedGroup 6 0x119a665c0951b491ace89384670cdd0dd61da838506e911567c98d7d199635b471084551e0a0616084806b007a0f141b18fab22de048436786d3214e1b143b1876d0d961d7c27c84f307de4874650805100a6189c0c245a5899636b222ac06b007a0f141b18f351a5a34c4809916f0242429c36286cf0da613e427983ef0ec61db4365875f243a32840288053030b4b4422a85a501d206142b490530d62178426586b31b5b04cc2524ccb9afa01c40958faf041619dc19283fb8cee04ac10583b70ba6332c66e8d511962140428583a9092a0fec6634d99829249aa6c9c0a9255535f66be8f929b1f116408e87389afb11dc7104d7b812a36726b8c6631d8135b604a8da09ad70b5c0e94d47812a356269ad09d020533661b2802f10f931c608d8c708c770e1c31d4cd589b20f6a660cf4b1953080c70e4ca791c206344764c9f86624192610cc2518420b0a643c02d193d319e2f5817e98c713542638dfe9237048448d4c5b82363baa62cc6310891315e09590de98a7046c0908ec68b131b44399807506e20dbc08c858894d30edc88c4a678ef648a22d8c6770b6119be337923c8bc718ac31785e30bd63caa4f2c4d72021251e14d8946937f321c0908cc0928f00c44a34983a28e04524bfc3150185042e1fa83ea800304c4000810a928f0dc41b784ef07da4ab23f5c2fb022d1bee1b8836f0b1313bc1f685888dcf0eec1eb46bb876e16646a889bf092517661dd83d7077601ac3b8876f0ee61b4439986cb142603fc1b8836f04eb4b4430583ef0acd05ae220855e820f156421b855680fb047c3c2400980fa041c00485d880fb041c0b580090d7602644688da111a2082c03b86d30ebe0dc427786cb238a072436a87950d9e410c4a385d304ea1664139838d078e197c1088f271fea01f409089828d77002435d81068cd70edc86484950cd6422a0b5c107001205ac2ecd1cb07da01dc369875f06e213bc0fa85d30416166401580fb24fa005c2ec416b8012041c35d8e87239601dc369875f06e2182c36886cb0d9e1d8c0b580770da21dc491386d30ebe0dc427786d50f2a174c37384d50242319c32f820b0b311b9e03b86d30ebe0dc436887710d961b3c3b186e7239505ae6b88e9f22f635c474f83bb20b2480c8d682d502d51b9e73b8d6b1cea0eec8f892c28d77174c03b86d30ebe0dc42778d3a89e3316462d85f885bb0eac24a41078012041c16e86fa87c713bc4bf42dd83ea00ac23b807723961b441f682dd0ee20f8c533927d01f6005c05f8ff921a6049477043e388ee0f8a16ec47707c601dc367904309e20b747fc44f180ee1b4c3af83710c161b443b886cf0ec6410c2388477078247a4936923509b243fc8f5900c87c7234479a42dda1a64b5489b42778d76111a083c10700121bec13b82a788ee369213bc1eb128e01dc07386d30ebe0a6c27841078df6002423b8099020e36f46c58077078220943e086cf0da6472c26790430ec61d7c91a83710c1643fc8f58db4820f11dc4a3807701ce1b3c36991cb20861b2c3af83ed238a0dc40e482a7067634b408389e5042209dc139830f06120302153cca705ba32a48504107a39601dc369875f06e2182c4a386cb238a0b543679043007211dc1b0806b0ba2234480f8f751a620f340e5818509e61fac03f86b10432032c1f182a70dca1b9c3d481070ad21cfa4f2c7eb138e0f047fc49bf823226fa48dc11b1dd1033e78380ad823e3aca052cf3d023e3ada004c009014a02b40fa802b03f60d8448d85d3019e046436290a707da13bc2cc831901f629a406140cf83ea00ac1b080cf021e279436283ed01f602fc534c01724f927960908faa821f174c0fd8ccb0cee0edc66e85010a160c946a88cb1075e0ea424a83fb19b6331a067c5d303f60f0406789e5214e01d427786cf0da2330c8bc877124d247a408784c509b246c480249e583f6033c1e081f50ba600ac08d81211d8e27943ad875f20861dcc8f4815f03ce01fa4f2c0a906e20dbc27783ed22f2166408a83038606031248dc47712360464092812b00ea1b443b88a671dc2434c7fc491b88ee3ebc23b891b13ca01d4368877114cf49a47db49e588ee04847db491b88ee246c8698fa4923711dc8708ec890570e2c86b40ad814a002478281fb19aa02b4853807509de1b44665877123d20f864158f06815b07ec66a83c10232033c783811f015a0f843b891e91057134c78743e1823207d40fd85d30e660dc427791790b320f8410882711d660bf488843e1a0ae079e01b927c819f174c6658c5709de13141b8882b23d102b636e90430e661dbc1b7847b23d102960678e7080bf1e8c972401f8a1e3212004c00903f611dc02f81eb190a13bc28783710ebe1dcc00f90a702320f846de8dc709b247a200fc1eb190a13bc1b8875f0ee61d8436c850f00620a6c0cf801f0032008c536809908ee318c755916f00ea029475681190236079c13c8273017a39b41ad80ad0379017e04c8477019e017c7d78da10ba607ec1b0891b214e01d436289e509de1b4c1f681c90b321b2c13c90c306260c34969491b823204847d585d303f6227a02fc1fb14d2017c48d90a700ea13bc3688ccb0ee249a48f484d91b89246e0fd81190242368c2e9889f8cee0edc29fcd51106d017e0fd805f0ba60f0444f91710a7e47a41b8891b09de01d44f28ccb0da2) (ReplayFast.packedGroup 6 0xa1c6168d1d1b3231cc08d80750da61b2c02880e70efd0c9633b832481ff1d4c664828711d2425407f8c2918de046c03a86d10ee234041dd83d709b2343a07fc28711d2425404a80ff18722fa461683d1021e0eec62082290f921c343b38c470ee633523e4c403007a0a142e887c90eca1da439986cd06e2419427791ef18311f2626d840308be4a0c28e85c50736439a07fc471012a03fc5ff8d1d1406320207fc09508e211dc52483b708be142c6698471021e0eec8bd86d10e6603fc3e484c507ad292668f8c011906280e08d8a0322f523a65d588e9186602545f48c2d0e1a454c91448e9975602544748a4917f923a64748c11a2de1b4496448e9850e34fc6a18d9918fa046c03a86cf0ec623a42b6918d0a3a4a0c68b4bab9756341c23b8c3297570a1c5d58d09185245bc6cc81210daa31bc3ca84590e72343a5d5c2b505660aa415b8477184129265338bf493430eec914811d25251dfe142828b227d1d4e3a9877e91d335240878d168eff31b415a82b305520adc6388c208ea70bb466f83bd056a0acc15482b722e23082386cc2d1876043c9418c410a3a1aee11483d30ada173c2e24583824a0312285c09517e111d626e8446881f010c66c43fb88d6045a176c12907f5043601580fb02190a8615082ec87f711945cb43e1817e0b7c06243c58a16331a198c11b1db106163869124819f033c01d8e1f077e45c41988fa1077e158c2058801076613bc1ec87530ee21b4440a80750afe046c32f92811d7a31d46398184866311dc7c8420589ba113a067c0cf007639049158ed7023601d436a87950dae1f142b18ffd040a0f847fa42058256100c26d84910662197c7b282030b05033e01d8e41019e00ec10291351eca3fd4101916f0dae1f147a48ffc819f3fdc720806b0ac63f741b080cf078a3fd2067c5630256100c19880cf1ec90bce05482f325550f8622c8738878b45bc2e486ce86fb0ecc1ff91271b5a4792084d01d0996405a067c20309ee453a01dc095021e35fc01d810f078a0d8c35d877f1a62042410283fb03f600cc01e8f0b076a174c286837d22f20ff420783e107ae1dc43b787730da21d8c36580752506014c08c80cf0a3a07245cb909a87f71d4c7774109881620041d984ef0a1a3c2c095847480771dfc087803b07f637cc7808f0b02123c1c64783e10bb11aee0878df287f700ec3bf810f078a01c44748d3103f63c2c09585d30cee1aec1928c9907f523a66088c1507f6380201dc10f012a37cc01d8f008eff043c78245dfa24a0fce27786fa821f0fcc08785df012a351c3bf851f1b491dfe8f887710da201dc10182051b210fce1f9810f0efe35b23ecca491aa91dfe04a8d4714ce368a29fc733128d0fce2ef810f0a7e0fca35fc50b23a50fce66583c507e6025435f8d4708ee080c6ca46bf9a5635749508d568bbf043c6b644758ac647c46df877108a2205490d8494821f043c28f85df08ea043c35f8205078a45c47a88fb70ea7080c44b4475821e147c23a471d80e223a223ac5df0d7e47c43b986cb0ede1dc4713810f0df613bc1c284070ec632842088815007a0f141b185630afe014407380e9088e112c2a089a1175613741c98607093211d487f47198a2a1bee0198407070a0dea35fd135021f043c2ef86bf078a38748b88f950a7f082c2e983b7025619dc29f46bf878a38748b886bf1f291b1608d8ed48d7f3e6409591f1112e1dcc0fd82030d9609d47a543318062081c0f5829b0661177e08785df0a3e3e4a2efce210bbe44d47d78033080e0e141bd84ef1f5645bc36b87c51ae23eca2efc10f1f2514861d084948a3f0ed481645098a320ed4815445588a64b021f9c12b0536081c018840303d60cc60628023245909d614d8031007a416402881c901ce1f64916420583d614546424185853604ac431840b10020ecc0608509087e458a087c23b021e06142bb827514ce36d473c917b040a1ccc38e836f06e21dfc3a9860b09fa177c1f94275830a082c2bb803d078a08ec1988e2309aa455c3b8876f0ee61ccc3b186cb06de0dc4941920300a6182c290851f01d645d40c5803d0ee61b2c02981c90ede1d8c941851d0ee21ccc1b884ef0ba637142ac843d16e506167bb8095030a36d401d8f52830b3ddc7038c9f1c4d043e1b583c506c6025435f8e0f00d600ec22a8109021e39ec0c2916f024232f436786d30d8a429c365875f04e9043e1b5809500761154105812b021d1afe00f8207007a025438c8e4d0d7e3882198c33106e213bc2e98d3a88ab3dd46998454821f19dc37d87610db2043c03b4e0f9862115470746bfa2de1afc740401f83d6007a740c29b06e20dbc4a384ef07da046488791ee9c9b393401d90128e331c643b086cd1cff00f402880e723c539ee7b88d2908a923a61e8845f09b622a422f83b708060fe4893867111d139e603b86d122f539de04a8da29ceb1b2c8bf4e6f8c4e4872085c0af021539b60a48092909f0e8c26d8417109d39ae365877325d239726ffc5151001371601e87710ede1dcc39987630d960dc4941805309de14740e485569b6b299c0358363007a45ec368873300ee284c1b783710d8e1b2c27c81870ec61dcc3588ca124da034606890fe8b630edc2d846bb8d76162426291fc9b5b13bc90d49ff93fe0dd26bec3850ab1118e23084629a630f146954d2d801e))) (q (q (ReplayFast.packedGroup 6 0x317e2ce8d51230d31561a18afe8f630ddc431839507321ec2622c09100992c261f5865d0bf12c0e316834509e92bfe0a7898393060442562c1bf038a06e2544c47f08fa2a22560cc15187a033c6224abf957e2b0457f84a116112b0624f849d16052afe5608abf09362b12045c04b0442022a628c04b0371312e5478a2508f2288a547ca2b151e11ec54e4c4185ae1c5a56ccadb15c611e456c41b9816e49da0dac1b9036930ee3a490828e431d243904c398b7a08c2619c575076130b682690e2818f01041e380c6920f45bc09089068eff0f04098807f20861dfa257c13b15e103661e98043011e018403184af01b245220dac1b5005130a632b868c984304ac65c4c1983de089a49ac07107a6418206dc849069e05440ab893501b60452605c4e902fd2ffe2f285ed0a352e9606b8b6f8962054a5b4d13722b61b9a3c2c11b0f0a1b3c8fc4b1d845e2ffa58dc03d172d13c647f84f08803100489349e987362e924e8c22d135d270e8d4811f241522b60d7823d20f922863018255226120b641689e913861284450482d905a274424e88ac9317262c5b48b1d09422de24c5c98b1636126c592498b893a127c5b741df83be41b44c58ba6937f438c8ad926c83bf19ec4df41ad83be06b23acc2010eb1301e26a8ce283e30f340f84c01815243a2386c60f0e192ffe19b925c821711840854bfd879e4722072c04501c92fd61048c7697e300d46974081878e02025f7ca6722f50686017851503de0dec0d080b9112117de1dd85f70fb51cfe28a8846818f171c2e082110a3a031a001c3cb00da410c39f800321c52fa61b192ce800f047c1e68131000e1b3c8b748bb8ee222ec3b74be1839e014a1e2c50107892f3e5338e7897571c0409f4ba58aea4432376c653009208a42e8907f0dd911ce3b88473243d2e5e1dd916c95e30f3489949ed801e27b255cc20125c52ace95881a294f716f41a6868e9493185c85a851a940707f41008f7a84af095c48149bfa0da26fc4c5c69f131526fe34b8ba493171a945f0497b979e0db2394c72920ad252e2328127091d0bce23782f286070c0c940490b88361122474c45f07fe445a1bec4f10ac20df2466c3cf0b8922ee37c90430001226e79790908f93080492086d70daa1f143ca89d307221daa3e0c04312f51d4e0989136860704ac054830321291c3616582948d03189c270898a8c8b32c42e345f596222c3434e8b068be300c492b40d981ae036404645e98d2e29ea278c36507664642257d06906960232254c4af09520ec20bac4d702e9103e01c911e87f715b47cd43dda3164a0a18ec09500110ad610481eb0a1e0682159c09500a90aa61da916081ff14346be403581fe08ec01a831d00e201541548d0b06ca0acc019887c856700d4154831d01fe08ec02a8d0b02c630042fa80370c890aa607f85f50402453407f823b0bea080401a831d00aa0f743e983d9113613141de82a9193a347442d88bb1a2e197c22f890a855303fc11d8035063a01543e98d0082c701c4207403581fe08ec15982a9050e0a141af84f1006a1b443b886d50f2a17d4646865f0cee0fec3408cde806b17d401a8c8d01fe08ec03c90bf056a046408d82ed02c6083463444f18642046467680350bea01e4368877125d232321fdc3db22ae13646a642b787a60adc4d742b58bea00d415a80fe856f233404842b5847601e485f8119137e08340b14289876a14342cb4035856a0acc15482b7184203fc11d81fb02c60464144828503fa32cc01a8ccd00ea1b4c3af837109de00c40d34035806a08342f8433b841a143c4a5431d98a2323466983c1050e0a2c02083d90ede410c871807f0f920cea0b1c2b305520a1c142835f0639057e0af816302b62bc20afcab902be2aca19dc07f026231b207fccc901fe32342788c510bea0cec098811b22a2492400490d317ea49a468087311a2d0cee2fa8cd300821c341fd833b0ea62fba1fdc70d19a601042fa83c10bd21b3c82183fb00fd17a65018079023217a21fdc5f519a60024386804107f61d4c50186d10e621dc41e087c08ea70f042f4811900f21b3c36890430ee21d4c03f470d8bea3e3467381fb04062fc43868cb28ea7438c09688e922ae1d4a501cc83231e31a4103870c91d30a1c1458d248f9304b408b846b19c91f068ab8c7c8eff1dbc93445f7a0861dbc8ab44f1991a03fc15a82b305520adc2788c2118a2434c669432582560c92278ccc9191a03fc27845f585660aa415b82b5184117a615982b7050e0a2c0889147172d13c614384f1212a31b2278c77f09e231442f487c117fa43f468345f185120a1428c81a68bd30f041438be9181630cc614807324d233643b78037208617a2278c28709e20f040048c0b186649a43b78c2d208601042f4d0e300fe30e4096926a89e317d42f885e90bee317c6038a6709e11dfe3e488e900721dfc61986451a0d23a662a8c4b18be301c1b283b522e20efc1de8c65218e31823e4c7c90012301a3e4c77f1f1a30ca3bfc2870f824564605812d027649ac61c43fb850e0a2c0968131027631bc1fd8d088ea70a1c1458c7d07f634fa386c1e9190d142e36887330d9a284a07fcc8d19921d4c07f850b0e1a0d94038803310fa00dc142828b080e030c0738e7500a1191601982850516101c06180c501ce0464322470d86ca01c4019887d006e) (ReplayFast.packedGroup 6 0xe9c535483b8a5220ec04b8e5915120a6c24d883b06123d445a08b589513126c05b837b053614a441d80971cb238dc27b8e109237421c0ff8e0688f72f6c23d8bca8c6b18d430acb1d0fb9178e303847f0c920b5c34b92468a53185416f829b00b214a2052c91b0149016602c826710a514a624d86150a520b7c1428a89093602dc1bd829b01622b6430a85291076025c184830b05ee0b7c56d8a930bc60a7c18582f7050a027c04e8add00e21b1493388db0686337a549c11f02422a4c56ec09f05660272549ceb515260d7a56dcae115ba2b5c56385ff05ae18e485887dd163a2b9256cc6150a52126c04b82df05362ae41428a88959b080c7a84a8986b609b454446db8db63c2a30ac49b012e0c24185830d0c2a294405b829b06f628840908f0b0402080c77884771de5294652e8a1d08fe293a30ac49b0c2929363ef86389407280c7ad42a18bfa192493187f30fda1f8411782a123c1199e32482ef239a498a294c30d0616126c2208529146a18561848a4d1076025c7db8203159914a624d842f08821854315883b012e0c2418582f7061a0a1405b80b10536199c1ad826704da13d42ac852b0a5206fc0e28ce719ca2c2493280d5158a0e7c25d8c5511ce2be44fa8a91147a00ec0c58f571efd199e14d842f088220ec04b830906160bdc1868b0506860d1493384bd15722b2c4c58ccb15962b6c5718ae50d3240921d1c3a107462c2224dc44306160c3421f8667146a126a045c2c118c2264c045449b94a2199c216843f159a0b7c058830906160d6c41d809705ee0c341428ad9160613d424d8d45040630d256cc2c118c2264c5a48ad91c45264e62a815307a2264a566c29b10763d42333ca51047610fc41d80970612016c133826d04b20a6c5668b5f0cce3be47be8b2f09b23dc2333c30d05ee0c2421f842d0cce2d8427b83850aae36c47ef8fe70a3a0f725b0c0e71e7a370c8139001202600f426c8b9696bf20ec14d8f5116820a6c41d809715f239625a0c2031c452b36136826706b608ec186830b15220c245658a3d03160a6c04b835101ce2b3427a8b4116be3e0426b8efa96bf06ac0c5857d17ba17fc7b54b41968238ac70a866317ad2d064838eee959b32246628c651839294664e830d05ee0c2421f842d061628d44288b0309362d0441d80970536280a24dca5114ba292c5298acd19da297c3f6849b17a12d265288a5d1496296c50e8a4f14a628b432486a32342496c93047f78fee2e5423d8b908fef11fc23e8b8e8ccf2df45b08b4916f62dc45b586490c0247fc35186670f061fda5a0c30d087e20ec04b830906160a6c7c4908715952cfe02a8fc495f33d4456cc2031f6d2a465488af895972b645658d0116ed2b2e23f847d16bd28f659f8a3d08fa11e45654b3f967e2d0423d8ad2959b1a8c34c8b869407280c72c81ff1c21236e46d8d92947b28f45664d0188f62d92676ca5d1496296c2fe926299cf0ebc91b4ce5875a0e9c014483b81f620ea544ca890abd338e14d8ac509ea0d6c8434ab99572421a66fc369050a13d44bb817d0051312e1ce83ad092920ee186830b144a10d416e809705ee0b7c142843f01620a6c14f84410852312c41d835f057a0d14633855f0ab6149c2ea4c6792b62c2241dc28505be2894186830b086a10fc058829b10021104214883b09b60bdc625829f05ba025c1ad855f0ab6178c8ce84f5158a14a41d38b089897214c1ad8269151306ec2aa4a2586160c3405c849083bb07740bc409781f6025a0bfc29b02fe06e202bc09d00ae024a45fca251471025e18683090b320c2c05c829b18422a2404b88bf146a2afe136809e917f312c581830d061222fc63384f4917f30144888abe812f025c05c83091842312c581830d180a244445f8abf8686203245fc2df061a0c242cc85d306bd025e54482f7061a0c246028d930172308414d8c4b16062444185809709ea18c46528c7f186a22a408d8c85157e350204bc01912220d0c1a0835b012622fc0bf80970be6106c24e8fb495130b7c18683091896334c663891103722a241af809f06860d04622480d901a1372544c309061a2a22625c30d06122144544c5d30b31264e16089928d8b1b1478e4a6b80962c2a51aca891895289651a8a6b020a28943518a2a94d729c43518a6a946b28d43518a3a947328a453781051471336651286a31451334e1ce83af0b3d2c2e15c82c11615332e79d8e5702363b9a663c3970752167a585c071037a41a2428c2df10a122fe488849f117e12fa582c2df06bd2be65858af908f22c1265ec39d072e06d2659c3af075206d2177c33505dd327602d809e99330e7c91c4c8f8fc20562643ca230c0228a263bc6010c0e2c4a5e8c7fb21312f1e16b88ac978308f463e4b4585ae4782597cb45165e2d7c63b8b74967b11942464a938686499a290c3950a412a46548847b08fa2f1a548cbc108fe2f42547c17b0bf12a2608c8a89151d28f659e847f1681127e1ca8399097d1276548849d147a126c519449d893a127c5494c858686054a0e0c341038213d2641cb0f0d2e2c42640c6a3161d05e60bc81a298fb06bc7b54c77835e35ac16b860121b131d601d8d8298e7380c01d8df898df18ac317855a98c3499c08a8c6118a90b761cd82dc98db12849064c69a05e157a548ca9f1522128451a4c6589ae241a630c3a11325)) (q (ReplayFast.packedGroup 6 0x127421a830906160bdc186842909ca187c14280b701620a6c3d883a30a363544335880c83f310fc0fc8159020210d4044809705ee0c34362829b0aba192c3338a8d14c62a945568a6f0c0e06bc23f8649066642143a687510e4a1fe410e86690b4616ac2bb8acd155e218c1a28bff0d1d1b160fc8635093a0404044830b05ee0b7c14280b7016218dc32586c506b613d44c98a391bb91b16333835f068628e46ef4667847a298a325c26d01f6027a31bd26714d60d0c136835e8c6b02242ae461585ba221224ec08905be18bc15e835f093a10fc136855c893b0b7c15e835f0c5a18bc0fc8089061209cc2e88a63154a2abc2d58cea83f30b7c248833101122a9a0acc15903f20c2c04482df092228a20fcc30b05be05641988acf061a0c2c16f815906622c3c16b830d0616022421a82df06820d7c19882f7093a10a40fc909309322bec58086c11585127624e8c830c6e2ba43ef8b11066e30ea0acc30b02b210fc5734159820210d4044830b05ee0c3416f8158897308bc842449d98ee17f457e415982b2286c5158c871452127450f415982b20d7c19483450c2a08f45688ad315922b5425c85fd0c6918567c784b916262bac5689085035e1d34392821b00f6027225cc4b915a61a5c56a44b989722bb457e8b1518ee18542f144b98bfa1a5c577849d8bc605f693c908482b309b45868b0f159e05f42f187dd045e4214574410181120c2418582f7061a0b7c0808a1d02b209b456f4159958e2b5c5718ae106be0d145728697163a0562248c34104b20d7a198c34104b60d7a080c43501120c2417b830d05be04045c08b33170a2d945a78a5d0c0209b41af90b106862e24591864b0ccd04060448309093a04045bf833108522db2198c08906120b7c17b8b4d0c92124425c834306620d7a25ccb8716420bbc3a5878918d91246858833184da296a080c49d06120bdc16f810116962cac1988b51216209b452543318d2e190c2484101893a181c23f830905ee0b7c32484b916621b1459a8697066246843f6822f0ff60402362d0b104da28fa25cc6490c0e12e4333c2ef0e961f842f1c2d70c7112e618482df0cce178c25c466786120b7c1a281f906be2c7c1368a2c89732e0c592834306be09b452f44918922468224ec43501120c2417b8b2d16c62d1c16b864909722d9c34b849d0cce435408e811f1c09199e647874a897310d417b8309168e09fc0448b630c462c0c21481f903562d7458c833505de034c945449d886a0bdc1848b4701122d8c2fe92630923323c3f943319656199c58b41f9868a12c434882f31909071e25884dc8383047408f8c1482fb18042fe8bc882b31f740ac4101a1aa4264080849919090226220808881ab388c7c4808b83fa3d42044c0b101720c2c17b883b0116022462a926706160c342488091815a3aea044c30d017220ec06a808b0fee21dc185830915960a1404b861f0c561504058829b085e288407d82df0112024427481b9009607e451e823d0a02421a048c2df011242c418680b901aa10bc07d829b016202dc04b84430c3e18ac17b8285074605f427a8343038202420bec8510113025c221842f061a20ec05c808b10ee0c2406a82850c3e18ac2a080b10536288405b82f706b6152427a82730096071c0dc808902fa236c64283f90bf211a425c8687015a31cc08e8ded0076378a056c1210159022e41d8285061a0c2404b861f0c56150405c80b1053610bc510830b092202dc17b82df093a0d0c62a84f500e2022c0258089037205f446d8c8507f217e423484b921621a1c198803b1cb6316c79f43319e520cc472144bd8d8a38da24ec0d510760a141868309012e187c3158541017202c414d842f144203ec1858491016e110c17b82df24ce12f41ca839d073212ec7da81c1093a2c0c85881b504e512f6185830d0922187c2a0862b06120a1462f83770a62146c5ff84e7037a20b466584bd068a2334347482d893226dc4c541bd95f2388a06ac83b050a0c3418480970c3e18ac2a080b901620a6c2178a210616124405b844305be0d040de8073073a035443b89231996317c1bb882d17fe1a4241dc0970616110c41d41c18132071c04f41bd868207040de4a2186ca0da41cb8c5f0a35071e30f85410c560c24186835b04b2099c29884f50096024c0e38395196205f48df408b98aa012c1a1842f0c5629ac0458c8521620f4425c83a7161520ee2a08af48c8b2bec5838479161d14a62b68644812f02e404b41dd805a077224dc6a314a505ae1a183451019025e510883b09360a6c185830d05be016404b816b1521025e16f80b714420a6c02c883b09360dec294830906160c3404b8e0b14a205ae22080fb157e157a04bc0970a520a6c24d80b706f6288454982df00b220ec5138a8915ba09b40b54a8989ee0c24185830d159615f470c84d71765289e04b829b0a52126c05b837b1512289a528cacb031628f2513c2df14420a6c02c85290936025c56e835b04da13d42ac852b01f63994723803b0131288641d849b016e0dec14d80b10a52025c184830b05ee0c3416f828515b2289c5448a6b14a22a1c510857d023a37aa513c30b10760c345138a8b08fe2a8a56cc0b7061620ec24d837b053614a404b830d15262bcc5d4847f176d2a4e7008df709ee37c2544cc3d183a13dc6154a6ba4ce364c62a895f0742) (ReplayFast.packedGroup 6 0x11841d683a10789139623d859c898308342f844b5859a228224ec2d70362217c3d5449b8882019223dc66d0ce6238a1eac677110a165c0fd8d22875f06cc2d587aa87470cd4401813f0e061d3a0abc34302ad09060d7824103a50e76235811286db1dd491342df840244943e386d90fdd049e09384650a0e30040ab42dd8c920bba160c515070a1302150c0af12d10a2e1008f0b051607f42878eee851707f40fd828b1e0e3bbc160865f0cda19cc7878f0505ba3c341548f0105420e647c542dd89a6324464683d50ee21e4c2f88f4302f63acc2fc8c4d08da0ff41508f008583334c6028911192232341508f01113640e2150c2a10da61b2c3af836f07da0a6c4a980fb18f635fa150cc91191a01d48d481191d6621742b28c01053617c43799108851704ac0818c91191a32e4143c3ab2192446a0fcc3d30dd9038e13e832f209e038a02bc057013d071630083df0f51038e304829481bb038c06e41c198521c7c2ce415989de05620dfc287051611ac90441bd823604c450c41bb870a2a0a0cec6cb09de0fb48f7417f8fae01da0bec215079a1ca20b7c5910d2e2622080c03519ad03c6422869f1079038636b81590f8a0fb496b8584816f12d41a780e102fe1a4203fc03907820f648cb920524661dbc0d782d5208601fc45640b1a32e4814918876f035e0b5482181d300ff01fc38880978672032c852409189a6135c78d404d81f602dc026809e81130af41af404d809a05f47dd804d02de0d4407380891f6613547874089920e3c3a026c16f016e0964133826d06b602c40be804d01120c2c17b830d01e2040404b8091015a0672080c62f0c5a170c2fa81bb194a046c63f8101130506ee0908c9082df02dc13680b902fa0134044830b061a06ec3168c15186a312426b864502de11ec23f8bc483770d6c05b8267061a0c2c02680b9037638ac078809704da19140be8eba812f13d405880970c3e0c2c17b82851b26236c4c183a709d231420ddc17d1c4505fe2f7841a82df2f5c34b8bd8816f05f4026808906160bdc18682df050a02dc05c80b102fe0d6c51a81bb14d613d40b789931bce22fc72e41bb8c5a32946a78d2909b22a6c54e8697153d05be14282df061a0bdc1858089009a05f405b80b102fe02e451a8a6b02de06766298f0682df0d6c18582f7061a0a14817816e82ff0c24185829b017205f4026808905ee0c3451a80d5149e29745258a5b0542297424d8a5a82df05bc66c8a2a82fb0134512416f946a288c50d8a2b190e28a450f92630f422d120b5cf83040238720acc74706d902465838c811619016632e88e2809b03ec04b809105be067442981e305be02441428097033a214c1ad81bb04a602dc21482f7087e151402c804d086a131430f835101ce2c0c27a85c30bd6146c43187b1025a053c0de8ac080b342540dc84dc809b025c048854506120bdc1868d511b260c341858309086a0b7c04b80910a8a18546a88cb1016202dc262835101ce0a14026839b197a05ac26e8b0309ea0d7c0dd84290b82130c096814f02020164612410182fa329202cc10102de3242026c30d06160c2421a82df012e02440ce85450c2a354465880b1016e0164262835101ce16748ca816b075e15841d484e719660d7c07d817f09ea094c622804d025a05640dec101192205bc0becd4b021e346a0b7c16f0e0e1b448b74159986a303460a8c2f134230c2080c101186a07046064101815a314c652409182020b7c1868435073a0cc405b864b01220a6c05882f7012e161c30f828502b20d7c85882b90686302c280842901f62c241d18c4519c905661ce85d30121040616f8435073a02dc14d80970122163430f82bd0bd60d7c21f83770389024605b830b05be0e7414d80b102fa056408082f7050a06f431b8090837b0b7c21f839d057a0b040fc835e837311ac6c9417d85be0e7419881bf037a0b5c0ac8101086a131404b861f06160bdc18680e705ba148462580b701620a6c84a864b01f610fc21484db10c6321428d8bff0bd60da427284e9136e00a40dc85cb006e06ac2ea823b093a27d454385fd02fa3dac86d8203172e408224ece2b02fa29c45588a3b020a12720bec5fd0d2e18e4532817d14e506f60de839c893b37bc6f4867f1bd90e7621f829b016e10d404b861f05be32ec1ce835f06860d1431a84e5093a146c21487b0893b025c16f830d061232ec1ce835f068218d42728345057214a4296439d85ee0c2c058823b050a0c3418480970c3e10d414d835b08520e7462a807109ea2884333439d816e040421a849d06ca0ddc3d8839d0c5a18d41da8ce2893b0a6c05884350112025c30f8309061a0a143f1849d1976317a24ec309061a3544658830b012e187c0448435053612741ce8397101a2c0c333cac50c69127616e8863110a1f8a0dec64b087e2902048c091037907e61ad8429016e0c2c21a829b0162056408080970c3e0bdc58184f50bd617440e283770f6243e41cc8c551b262b0405681bc838b174c28d41b98162025c30f830b05ee0c3414282dd0a42312c633836909d231140dc41bf837e02245a1864b148906fe04b81f90a5e07e424e8159020210d433384f5038a06fc04b84e50112187c184830b061a02dc058829b19ce19ac562839d1896282c4dd859d08fe06f2335c365072e167428d4667868a0d0c21f809703f2))))) (q (q (q (ReplayFast.packedGroup 6 0x8d2431c2530f6601a41b2801b073e218c31b847d012621744388a0d0d521a7c4f391df142921c6034883b0d4a1a6c8ef8a1090bb01a44c489850d2e1a8c4c691df12e918de1d483970a9e15242cb447d9d0618dc7c14253804a11f4429885d05f20e9c18781150f660d9470e82531d85218e1d48397073e17342e285330b2d094e170836500360e7c780835f04a6046c1a1886f012604c4741485d87520e5c2ce8545198d214e1b285f10d8911f61b28027002611f446981010b22162c45988cb03460c3445c818f10a332dc23d47f5806a3412362cccd08f511f63d9806906d2236446985cd08fa235434b86a311ba23241a2868f23be196c44688bd04fe42c415682c505c60b6c296884b1172233c8d187dd0d8a08c445b447d91a623642bb83a9072e14d42a088cf0b3e232c270860509f61eb43fa830f05f221c445e86490cd211f423f88c908662312426c8d305c2260241dc6a50d4e278a3cdc8670d4a215a335c79b0cd520de46c869b11b920b6316864f11c5207e1d4839f0b971c0c17083310b951fde4d489ad0d2e26c23f9c6f312111f8e3f088d88faf1f5c4fd47e191821a9446a47d793ee1a944be47b992d626a435289ac8f67174c2f884e5820213923d8c261107102460488fe709b23c723cfca0514021a944c0479d93be28143518a008efb0d947ca47618c9e1be6504869f140117c61b28cce8a97282434d8a04896b0d94780406986ca3e7437c8fa900d21e740138e2b0ec2371c3be8f8f20a23e042f8922d0536152c2a4892f096a26a23bece2b00d21be43b080090f3e3ea47a28dc707520e9c1cb801b073e408401d8a6720522fbc81382290da21df420180930b8e47e482392811d911e7e37c87611c563ea43cf80090ba200ec814479f8df21d847158fa900d2371c3ce80271f1e41447c085f10a8a48b23b0ce2b1f5201a43ce83a9004e004c3b085d31f1e027c4098827051607f47d985510a86299c83d81031ef91d860808e2b07521e741cb859b09de0dc43b086d90f3e01da37cc3651f3a38ac23b86f88e2704ec86646f99c563e3c034879d0402027c409406980d23ea208fc013004a102414f80c280d3009437c806918ae3d02034cfb30df238140358caf077600d43d88eb3023e01a237ccfb3077600d43ce83a9072e0d943d98e3f18921ee472e84d524521dc43b787b10f261be439990431bde1c4c00084591bb2120c159865f0b3e13bc1b847b9804a315a3d9c02518ae3ecc533806b077600d46a787b11dda046c03447b18026009407d812505e642ec471479d8f3a1ec472e8e4b1c0a004c01287b31caa48a41d6877301ce03ec36592031ad11ece1f6879d0f6239747258c49188e381472a84d5245210243b888e30f260bcc6f7871322d11ec6095836906ce1e746248c470cde0e9c1cb88368f3b1ec43ce81fb18b91ec60098025075a07ec03b8fa90da61b2c073920301f6369a395c3a70e551ea61dd87a183fa34aa272c3a9072e082c272479f87520e5c0fd859d19de11ea3cec3651f391d761e8807108d230ca3a8c2af0eb91d1e09585188e5700940898305022d1ca63ed915b23e1111631584448e2739746f7811d1c091c1e10082150e551c0e170826921611bce49286a5124103be16c80ef0c19035e06b834f0962054c424909509b918363008638851f0b54911424d85ca0a3c3068b8d068209341af460d851e1c0c55d82e50de62cec16a8bbd0a8214d41318bb917760d7c17c830906862e6c5cc8b2704fe1834362872e851f1bcc14742538682094c1af428f85ca2d6c3818abb16760b545de8541066214d45dc8b8d1776062c456828f09c21c4c5df879b0c0a15f427e46ed8c1206243768294851f0b541868b9903120a3c376d17d0dd91bc607686f103a5196608286588e071c0c5cc80f500991c0e3798b3b059211045da843b085e2eb45d7860f107e1cdc3c1925f23fe2bdc23c8313177d1bce2a78bbc8ddf1e7425246ed847a4952336c3871121196692681230dfa1d3a2ddc2cb24b21cba1d1c1050745164e8818092896f1bbc07642cb8596494a259d04f24a502161a2826d06be0ab4042809f013a12cc96382310f8112ce2de82b6810b09b404e84b7068a09b41af90a905c20abc82a830f05f20c2431680850b761a4425985930cda21322c9c593013e46cc17082ad020203ca2ddc5bb0b66196434386ed02a512de1a2826d20aa0c3c184868f0cda12da376c11511ee003c0118593013e083c49480648cd71f7c8d144b78cae19641a2826d06be42a496384b70cd51b1631381b3012d19ce2de85d48cdb009400980bc8cd70ec42c985d48ccf1ef40c687b321564692196c3b506ed076619681af059e076227ac66309a613d22e0c56d0b9a1702325c44f088e18f43dc464583fa387231bc2151f3518d631a8ab91c4d18d655c891a8c2b18c496d436d898e114c1de822907a60db4252812d012600dc1c09153244d0db63cf836c87430e8449a45eb8cee17aa2fac20d1a6917ae44282870c29146614d8d7709810ff63368673207214641fe8a8f098116361e0882489eb486427a458797aa2f5c3528ba08a53207c85f4521877a133427ac81f0fdd05661f6815887eb444c8b183f50cdd118e2318c0489d3411482f44e7931e2002205c5cf23290f1633b8614875b25fc05f430380660ecc20583028743) (q (ReplayFast.packedGroup 6 0x21e61b483650312062c4a289f10c3e146a339c2510ce51af6034816b0f3e05bc35e884090df099442045b98b7221ba309c36906ca184a437ca0510a715344d647b3887a26b2309c6130a3516e6360816f06ca009c009861106320c6c3d981a70b72168447645b986320c6c01380130c221ecc0d383650b72168447045b986320c6c01380130c221ecc0d38365107623c42a785b9116520ee1b2818f1e951ece1b483650a36152453646c182d605bc03488750f661b04441883b0d4e1a84443888910a318448d3483b8d82220c43f82a38882009400982a28d831ecc0b5887502de01a416986a50d521a7c443887f1112469c823861910de21e426e849909561b0443d47b382d621d4034836906ce1ecc42888830d3e2224316883a90a305ac43a87b306d20d9c315883b820219ba3d9c069074e0e5c2498887092a1a9421988828f632804504869714091bae34e8a00854710cc05f416b82d605bc15187b111e20d9437581eb0b411bae4788365004e48b42d0ccc11f310a8e0b58013004a1684187830910760ea41b2801b073e0a8a2d0c16b07520d9400d839f0b420d7c151c341068a0d0c2e38093054516861a8816b05ca213416d88f1127e431450044b9928a4314506426991d6232448989330dda279a129c025074e04544418961114e1cec433416b8026009425c833105c60b6c4b184b906620b6c171816f02d609a4034825311ea168447c86970ce623f22d0c013004a1baa25cc16f02d609a400d839f097241a4049834306be0ac415682e10202004c00d80f3013d12e60b7816b04d201a425c830f06120c4404e87b28973094c04e881284d30d947cc823b04c609b412d8269102620f44078817198232a416b81af14da074c18682f70e22210425c881c82d705bc1b28f99004e004c2a7885302d6098c2d0885082d7214c00d82e506620e7c834854f0a6a15040b783651f32009c00990b1193205ac23e908111bd214e17283310a6a05bc13690b119321752129c36504a5214666088128f67004c012883d10821a5c4228645817a17c617190b089f712c442444b58026009405e84350189094e0b58f9882df1ecc25a85cd0be208cc2f8864510a613ec25a85cd02de094c3d9806906ca11f44808925124209f416486030d2e1a8c4938913068a1a3c96384ab23be196c4878893120a034c19a835f0c460da4156852d123206c445845f18c8a05bc3d98013004a17c419f87f585f620ea2f8c4b50b9a05bc3d985f1068224ac19845f1804a05bc42983a9072e1ecc25a81010b9a13ec322806904a61fd42f8859f061e004c00d839f01260d0c41dd055017917c61d483a706ce006c1cf85f106be0ac415684df046219748ef80928feb17340e4801300360e7c39e834521620ab4171823120d20214663854300ca027a39ec73d0fea27ac34b89e68feb1a743518a148e7b2834508869913c51916429810102de1ecc18482db198e0d7c2f8c3a9074e0d9c15e8345067e197426f44fb820218ac23d84fa8b7322447a544fb8c56040427d863d11c513ee25a816f0a820ea41cb859f05ca1ecc2dc44b587520e5c25a859702de1ecc1b384fb0e7a19142f884de8e7b0d943fa464587520e5c2ce85b985f20e9c858865c89f70ea41cb859d02de004c01282e305b6258a25ac253039212d42dc816f061a094c1b288f1127e062465a8850896b0c440b742a388fa24720b7c4b51302094c25a873d130a0b5c31180690c8a05bc3d985770b22163c2e6898912f2217435185fd113225d441d81db14f6492c4be865b095606c4270894d12e213ec13f82a290770d9400d839f1142242239ec4b50e7a1eb62a6896a8e7b12d44c04645907612d412988e5039216e41b2864506ca3d2a2dcc0270026283a151c3350f5a034c39e41db86d216e44d341d583b60a8c0ea4891994e06240c5893690770d943d98f828a8f25ac41d85470f3d1b16362883b8a8615043dc44b586ca1ecc7c184b500d10c7e009801b0a86163c032831f01660c8a25ac357096920de37c8a150d42279a37cc6a70d3627aa362c79f0a8e269231bc6a70d5228322cdc83b141a1aa44f342538c6e094c31583650d89094e1298637106e01a41b486f90b36467c81b834d0aaa464c24c8a0105a61aa44ef9047095622944e480d30e2e10c44dc459b8df2094c41b857700d20da42cd85cd134e224446a855113512246169869f13e627f42ff84e123e613ea2cdc3a9072e166c4488a008df3094c31b80690b161be431b836506ce18b432787f509bd094e12988c1130223162a8896a917b0b64911463784a601a445e86370f3e15443dc48bf94221a6c50648bd84a601a43f188d310c71534461483784a61ecc034836500360e7c43188c1116e22f446c88370d4e234c46485cd23be228245ec0690f66094c43188bd113718ac44d48bd916e23041b2801b073e1f8c46a86a90d3e232446e88d3208e1734450c09308f905be4c2898d02de2602448c6a50d3e28542c88a0890c7094c03488631212224431b87f2912301a444889270c5a226e080847a91231a7c48e854f1241218e12987b300d20d94431889b112218ac362489b86ca18b4362489186ca22444c0898d0202173429c847b12fa16ac686489186ca226c34f8a010202164423d889111e9226e1b28a090202164423d88fd112308fc6784877869e) (ReplayFast.packedGroup 6 0x93c05a88a70282015c4b0865b10920d2453d84ab0d1e1fcc04989cb0b6e034c3eb81b300b623d4859883c80b70d443cf86a50602250416380e3107a062424587e280af02d403483510d4a192406b879b00ae0b1c059894080af01a4109859b05d60d4412781410f3e0da402b9037069a065c47a8251025e006c1cf82331206023402a809f0b1e016c2ad419780d2093c1a8879f025e0ea41cb81fb03a620f412e823300aa167c18f809e80af084c13f88a7065e0d443cf8369073e1fcc41e805711ea08fc0cb874b0e9a1d24392875506b2086c0d581b30a5a1f5a10dc6e9026a086a109c8a7065e093c1a8879f073e168c2db85bd0fae1fcc0d9883d00ae23d411f81970e42087202bc26500ad035e13f835100d21a942cd824f028202d4453832f0f3e0b4406580d70dd2059e0b385b70b7a1f5c0d987f282cf06ac034879f06d214b43eb81b303621fcc3f1834d04ad0506034879f06d2189c31487d7139616dc29684ab05721a4a06bc0690d4a02d4453832f0e96420a05ac069049e166c1a8879f069e21c4258919d0b7a1f5c3f981b3069e12c403486a509f6258413f88710b7a2e2c05b919d1336272c05a80d700d21a944de8607036609fc43382d1019a1b942ca91ff08e2137205ac0b50176219c4d58941019a12ca076c0690d4e1a941a88013004a0464076879f0b36093c0a080bd10ce02fc14f82d102ce258413f832b0426229c1a78871083a12c48ce85bd13961f5c4cd82908427032c16e84b70e95050608c80690d4e03b42cd824f0c260d443cf86a5034e229c0ae82a3065e02e4211894104a6272c13e82c724a6258431480d30e5e42ac32d8849214a1bfc3aa8a7b093205041ac82130fe50a8e0ae81190026009406289bd053e11fc4b0832b0cb103b6076844108862662076c11900d20da40098367004a42ec05f8433086e108441b847d10c20e944e290770a6a0b440b388c90c5203344ab89d9036203b413f832b213d0a463f980cd0e45094e08c8013004a250405e82c724a61cbc11782dd114e069e1a78ba483330d3c81e416f906e26344c4869912e905ae0d38980825f0a440cc812f023205ac0b7806906ca094c18b85b90536168415188e50d4223aa129c25300d20c8c25e819910a6152a129c069064612f412986f8897b0c8c0b58069131a262434c825312e90c8e0cc816b097a0c8c27fc7ad13010a460cc812f0232004c0128291018912f60cc812f023205bc00986110c9e20b40aa867886470664034825308fa153419189ac88fb281435389de86471a9c4cc4253833204bc08c82a28483090449c4199825e04640b5825300d206644c4816f06ca3e6433183a7072e1df424a816b0332094c4c48069130a1a8c4ba84310f710c8621a885684a704bc08c80690332166c12786132076094c0cc812f023205ac1904253825e046403481990b36093c309816b0f3e05bc14f8323053618dc8ef86730f3e093c14f863706ca046400d839f0de6024c23e826504a602e41cb8119074e12541b284bd108211fc414425389fe094a31bc5d1041d0a7e1b48367053e41da309c3a7004a045427d8112849f22fc352869f14290666127819902de05ac0348365062e0a6c2dc85a10d3e23922dcc2850c3620b41b283170536168447e4199825e04640098025018a100c0cc43158c5a193c08088e2833304bc08c8013004a031430c816b02de01a433c84b50c9e09040cc8974849f01a4097816b130a093c08c816f06ca12d418b829b062914be00980250189093e08c8013004a0904316864f0202238c30c824e89ff1a9442043158b4223d2121c9df0d522802120c24113d61a7c4f142418d521a8450841a794121a844ef419b8d860a520ccc69d131904be097812b0d8104be360816b004e004c097819913120c6418d819b033e069c2a28980833705ac0cc898902de0c6c4728319125a0d94524883b12f106661b2806902de06640cd816b0486184c4bc8315118206340c58240862b153c4c0424386ca01a40b781990336197c0b5879f118a05ac034816f06ca197c7cc87e10486151c4bc42438afa0634120c8e5062a24b20ccc0690cbe05ac013801303321e7c4628547156506660cc8027002615042a78ab2833305ac4c0412f833204ba0cdcf630cc63d820ccc36500d205bc7cc86631f2904be360816f00d2009c00985b9025e0c6418d81990336069c30b85450ec219e20cdc16f063601a41b2801b073e168447a86a90d3e23ac47e88f1208e467c049848b1025066609786c102de0c6c01383190b7201a41b28013033e29242d088f511c222cc169869f0c06224447e88f1052a467c39a88df21e60902097c5b90d8205ac0b7806906ca18dc3cf8a0d1f321af4097819910de07ec0c08365004e004c18a8305156625144b284ef234a0cac2c2872f0f861f1c11787950db2066c7e18e2d09063d0c891419b86ae01e46fb4199830228343cf8199033614e44a289f10fae180c270866b09fd04be0348a0d0d3e28541b2816b0f3e23e409781d30de608fc0f58f8283a70d342de8256825f23e40c08069141a1a7c50a862d05a6188c0b5879f020218dc4f38369004e004c1b388d90346067c121861f11c641dc297864112ca1f5c13f832b0362074c3888715045e42943ab8803032e0d643f9812f0b7a477c45546bd82de0d9435e85a111f1))) (q (q (ReplayFast.packedGroup 6 0x11e416587370f0610ac8ff89c8819301640268013004a04141468141049a110c064414185ca42c413681238a9a209a082c05905ca15042a78863020a153402689b0820b072402c8069074e0e5c013801300360094858826304da331c0d186e3103220cc409830b031615f4867849309ae3dea05ac2c90dd902ce136880e80b3015c05a80b300b2004c012896b019310dc06140b580ae26140348059125a182416686a312ea02d406487b881c704f475940c9884a13744b88471086225bc41f80b7a3fe1e0c39b40b580ae01a44c286a312ea01644968609009a263424c84ab096225c444c80d30f7202dc3d280b4816f015c4c282cd05261e1a05ac43112dd01660268057131a18b4034836906ce0a1405a89850bfa1a8c4ba80e310ea041447190770c82253405b897101921264258889900b20bbc069815b0e96215c3c484350f4a25ba064c05706ce0da4026898d020a41dc4a6827f016a26142fe80690d4625d4071862d050a238c32086130c461e7c0978123113221741a781a702a2168c2de85b702a6215c03d87f30fae032416c833303661d1426e821f0ff211c411d86690aee0152091c36706d2013402b898d020a41dc05a89850bfa01a4351897501c621d41d38397025a01640ad8857086a125426e40b786ce0da40268057131a041483b80b5130a17f403486a312ea038c43a80b70852226402c815b10ad041602b80b5130a17f403486a312ea038c43a804d131a0e9c1cb85e50c4206644b78495113211fc3dc842509ba25c424c91f681c7015c4c28069009a263405d896f0f7210944b880e30bca187c0cc89791132034c21f885705b2183438b87dd0932428c0a0868c81c726143dc842512e2188c3cf82850c5a0da41b388e320ee19044a6827f0a8e154429b89790fc61f5c27082d7038a293205ac05709fd02ce221896a812f18d4473405980ae22644a6864900d21a8c4ba887505de04143a5874f0dfa048c23f896f06420cd413f804d00ae2634034879f02ce4772026c05700d219ec059873d0f62016434b8985009a01a434b80e3012e0cfc00980250fe9025e03486971282190c31283a7004a258419b80e3016a0c3c4418115012e23541708539103e0cc41af89f712420d0c2d588a7020a3b2a04bc7510c120b240e98921035e025c1af8343114e0bbc3a585d7107d025e13e82ab05c6219c929872f012e06ac85241d3859209f41a081db066227dc17181b110ce494c397822f214a0bbc0d5c0cd114e272c2568152816b01a434b896101c61d444a083370c1209f4321862506ce23d40d589210682076c19889f7055a0b1417082e3016a08c446a88670e5e168c0d887fb0d0a429424c80cd0836272a0d5c0690d2e23d44b080e312820cdc3048643074e0094842874b0e92175c3ff80b506be0d0c4538117033614e440f89f70b563c3434281331d95066e47a8941004e004c46a819f031308f440440b5858a0b8414a818911a90136059805700d2016434b89850cf61ec439e830b05b60bdc034869712c2220c071835f0ea20d0c02688a710ce032c0ad80b481c709b441e40b58c860bbc08283a30e9e128437e89cb024611fc20e89bc80b3015c4c480b50616038c03480b30cf61ec402b8989016a0b6c198873d033601641d3839700360e7c012849509ba1094261834306be0bdc136906915fd038e03480b30cf61ec402b898901c61d420cdc069016619ec3fb40598166015c4c480690cf61ec402c80e384da210202cc67b0202015c4c480b50c42016416d835e80b30ea41d382bd067e016206bc255244502d64a280d7016a236206bc069016619ec3d885510fed02d60598a0d0c06178c3ef90ab059a20fa059c069016602d4502869913bd02ce2a689ad0a8202cc034869901ae275421980e3088210cc00980250185035e2a680690d32035c0b7c9990866264206bc0690d3202cc1f689990a6a153c4cf88c301c624bc06b84271329035e0c682c90c0a190c1ef819b01ad038e00980250882204206bc4e10c4a178413e827f125e0bdc4a740b38cf6015c034816f087a25aa02bc06906a2015c33d869b02de1ecc127405780ae285403480b306a2283416980d713e217fc071885f0281038e02b8a1500d202cc2cd8351141a0b4c06b89f10f7210944e785ff0c46477c89788ab12ca0cbc13f80d3116201a43cf80e30aa21f8a0a0c79f0b4616f42db87f30fae03b60d987aa81af01a41a880b301ae1ee2071c79f036206bc3eb81db0fe5035e059806906a2150c3cf40b380ae01a405987b308f902ce429805780d21a9c076805701ae02cc07680570866038c05a843d03b626c42138a7b0c82196c220854f118626444ce8859132a253c4cf82cf0362181c066862907be09fc195896c81c701a41a886c4816703b402b80b301c610cc0a081ab087a26c20d5c3a9073e109c27d91df0332190421e81ab0a6215042e241ab8b4626944618991133a26544a785b70c0e0f7c13f81978d02267a0a0c43d0a9e2692071c0690d4e038a059c0ed00ae01a435380b301c701a406bc47d0a9a2662059c0ed00ae035c2a780ed00ae035c0598541087a14d44ce86050afa230c486899f047e0b3c0d7818b22ed035e02b80b5887a2692059c0ed00ae10f400d839f0126239c859882680b7267c29c88c280af01a4352835100360e7c441879f0b36) (ReplayFast.packedGroup 6 0x1041008c2c83370ac40444197816601a455f816f83562822091c9550abd03c60e38068812f0da41b381d280b70164059834504c20c3c17c90550ea2221c309896510d61cec5b788aa804f1e74034401b8202009c00d805b012e069c02b40978036009c4b58999033626a202dc96b133226c43508068804f006c02d80f1004e0d1482a8101105a1864308844e804f03c402d801b133226c44d2810100d21a744d4862b0a9e1504186802700260694188847b012d03c6059826d1349006e00d89a480b701644d6401b80b6230c00d89a905ae01a402c89ad01e226742ff86390fca43cc091816f0b2217542ad85b713621a7c188896a82df26a4461899d11ce2f1c48681db0ab5048e059825d04ca243445688e68037230c0598101098a0da40098367003618ac2208541084e05bc02c885900ca26744ca860b135a0b54066862907be184441685f91362190432a894f04fe0cdc091896b032e097448681af251641020cbc059135a18ac080847b00b226b4315810106d20d9c30885f90caa253c13f86410a8226742ea85a30a6a065a091cabf0165016e02d854f1351016e29c80b304d6040402c89ad01e2267402d896b05c2207c1af85d5057a11ea02dc5ff00b226b403481c900b602cc135810105a61a7c31c89b10fba1f7c8cf882d214642ac486861b036624bc3d589a30b46239c2c885d481e302cc08086170b1601a441689b10d3e25ac06bc26d15b902ce09181a101ae20a408080b30c3220b40d680f100d1035e41381ad024610f421f80d705a20b4c43340d78166035c0e28617106507160d6883900d2071434f854313dd071641c8101016620b42a189f281af040405980d7107a07840e2882c83c301a40d6869f1089035e41e860b01ad074e142861b0bf1068e3158c5883371aa4034412380d2048c0d18821033620ba0e3c2431301068e0598611034620ba0e2c61b103106b609188208347048c41080b30d420c54422419b8d5220f2091c0b30202048c30c882d108a068c059812300d2004c0cd80250d3a20f421d90ea8347068c41741ab8dd6277a0d3c6111059068e0cd80b3061a12d2091c1231051067e30c882c83370c4c0594167a0ea1e92091c19f0166048c0b388390b4602cc327862d06d20d9c08085b70bf220d430b86110c3620cc41e86671031048e42288390246150c4134123824620bc41988270336205c0d183af0a6e20d20d1c19b102e068441e819f106602cc3dd871b178e0c44409419b834220f40cf8601039202cc12d8341061a415440c819b100a1c3486081e0834310f4413412380d21a7441e81231071067e40788390aa2209a0cdc80f10320634419405780ae01644c4404d80b2013450a4199830221e206dc46101b5063e16c908e831308ac0d64167868a08d202cc65f00b1054e1428298829f046c35a4141857a0b9a076c46104f5036e2f7884e81930e240d040bd877e335205ac363259902ce420805980b201a405a80b30f3a02f413680c8817b02f402c8069016a02cc3ce873d0e0642c416d82c5055a0d1461c80db11aa23d449086ed1281036e35182688193009c009801b004a20f435186e2817b016403480b501661cf43ce8013004a098c18783090c8902ce059843f00b2004c01280c905ee0bec05e40c9809a016406d80c910da04b41d3802512ce045c19a873b11120c2c4a485bb10d9032606d812d01920164076830f010a0be43958805103a1cec40340ed80b2032405a80b3029e063c85882db0e0603b40cd892081db016405a80b30192053c0c790b105b61c0c16285fd0166032429b85430c72331c0a087dd0fbe175485190ab0b46054c46780ed116d054e44887bd052a24ea0a7c7030476098c136825b107a203c40b88130a8617f463e818b1065036e06480b500b2036c0a787030c260c2c0a9826304da20f44078813218a20620a9c61306161c0c0c7830f0252071c0c4414f8166032405a8059009a2844457816706860d7c17082db11ba25242a185fb031a27ca06dc0c900b201340978013004a036c457834302ce1d441af814f00aa054c02c835f056204041d483a7072e0d9c18782fb0cba137c2cf416784da211206dc0c900b2059c06d834506161c0c3a8818f061e2dbc0c4c0270026067c446888f1126062444a416780b20324009802501b642c40a9c2db0179036e136880b0ba2477a064c0b300b2013400d8a09084a059c31189c902a608ec064893f05ee0c2c4ae88810c2609fc21f886505b2033439d88a523be12c42d180db00f6194c1148267123a234c0d7913c819302cc064843f10c903260648167816a2802059c0b31349054e02c804d14120d141af82e305b6219449f80c98192468a059c059009a02cc38189b0816702d402c81670332235405985fd21620b1417182db1096054c45c419993520b5c413826d010a42c40c788e705b62434376892e831f42c415683451871059e05a87f700d1054e31c80c98fbe42ac16540b5819210f405a41059122232c45c818f116502d602c804d049a016406482e5216204140a9882700b20b9485880c908660e9c1cb801b073e124404c8261012612c426e84950616239c48688c3016a24ba0a9c0130036126a0a0c915119623b405a8936820b099c41340c9819226942218059086e03240098025020a204449f41058192277c30489b910ca)) (q (ReplayFast.packedGroup 6 0x14540f7822f2512489405c90f4845f0e2482441e1839207940fb824512be23ea048c387127902160428df30122076a0c7c035222a0ada048c4771e0102160488df3010a063c0f08f20831f063c780421f88d61fac1ce41c78cee071a0c7cdf3010a0c740c7421d980e3d0210dc46b01f1063e048818f0012173c2b68cdd1b0e1aec11483d30a3a171c33d836d1b1248ac6938eb30dce206c8d440859e1637cc048821b010a19dc78081c7838e07ec90341c78b121dc43e94085877602140e38f10834f083490b40858776069c49887d507da04643f480848437069c6c042198e660dc20c7c091031e002210bc1ef254a084e04e822683c30c746c541db877637cc77f81c7851634aa0d6c215232d067e0488d7e819b02446bf90fd1e15024678180cd01220eec0d68df2827f00f41b1876f02d61dbc09f87630c4e4a0a0cbc62f1d6102460488f0a818f1d942858768812302440cf85d3018e15b466e40c7819a067c78183bb03b637cc6958df30012013c04c85d303f607842868f0081233c2c0cf8091018e082c15440c7833e0334781804f03b6026473880c703f623446f940c78a1a174c0f04091833e174c0668f03032e168c2b6809103f6084c0e380c7042e08642638c6300123c7a10ccdfd00123c7210bc3bb104a47a46098c0f027e37f2063c3bb079e26cc367876f018d084e1dd86bb0a3a4a0c3b287670da21dcc063c07707ae37f42698e048123168c1dd804f042602640e388d7018e13bc1b88c97192a3c7409f809107ad031e2b685d3007a166466189b3018e1b1c02980510392039c13982790b7e4b841868559086e0c4c06042138ada174c01e83bb04520f4c35d9145238e147429592830eca1da43b387330d9a1dcc02983d7039209c4109859909de0dc4048c0911e49084e1a283d3045200d4327869106ba073a0cbc19f032e37cc0048f0083c348c452c818b1541071e6e580091ce5065e0cf8f03032e31cc79f8cab195a071c79140d380da0eec1b187710ede410c3b189c7226e4a0c8d69231042e169c10c80d303a20e4c2e481e0827f01b401e83bb06c61dc43b7877320861d8c36589c7226e4a0c8d6805303660ce406981d10dd21d1438087bb0a46138c1c991b508b204fa0f0c6e908b22eaa0edc19f03a7065c78640b1807a0eec05891f082830f4c31e863f0282073e88a8592838f17642698f46819b3c0c0cf823b07761f4c3b78763235a1dcc36583dd240648c416a80cd03621bc20e2c3bb24fe24c43e983dd24621384305877303621b2c8ba82d5240506be223854d089106ae93f91ed1261067e78183bb033e06ac9388df51e2e06b61018d2a835706ac6fa8ef10fa6481c3ea877303f60464365827483573c2c3e987710da21fbc6f9419f8a3e067a0d3c28b240d067e781819f2462073c77f419f9e023c0c2bb83bb0fa648c493f893107ba1dbc3b9860b09c21d8c36584fd235a480c3d780cd05aa1bd20b3c3bb0fa649fc49883dd0ede1dcc30584e103621d8c36584fd2066328490187a7019a059a0ccc0130ada0f4c03883b70742250a0cbc03b1e05063e04a8c751b19063604c8a1c82df143c260416b85020a0c358415f851601da0aec15f02ca05840ae8ab4825f1a6c34f8aac823f456c25741059dde45bc7a884031dde47e475c916f1ea201dc06b8f5308ee18d206bc3b70bb502ee8a880bc81671c9c10e4097823640fc3a9408590863aca034c0951f7d016e1dd91b923ad0166090871280af18c42224013825e01a40098056804f0eec3739153070100961dd8dc507ad006e02084a2802701640098069004a283421b801a804b01a401289e70026006c013855108722364435854313e20a3c3ef87e72156247c02d80bb110e107c0b4818f139d016e03488d913e217fc16b8945031a0a52013c633004e009600984310035004e1a88069004a0d140428013012e02cc02d835f00b223e416d84b91099009e03480268167004c0348085004d025e00980690166099c12c826101ae016404b8a0c8027004c221801a810b009403480b3010a09b402c885300b201a41d48397003628342a885430b3e17542de809681af02cc1d4839704da09842ce409791b2270449288f9033218045e0404d80763e92012c0690099004e0098025113901a600d8097020a035c08f806881af0c4c06b8105012e006c009802500d205bc21b8443017d035e00d854d02d6041404b80b300d2035c120416b82d6006c082809700d209041c5819682d7006c2a6889b020a025c0b78068823f05ac2a68240820b0094082801b087e004c21880be820b0c6400d843f0026009421880c281e30e2c04c4097834e193c07884870c5a025c0d5801a81e3006c08285530166017408f81a7035a099c0784105820a184418a410580d2067c316864f012e069c53681c5020a047c47890cf035e13647a741c586d20d94601411f823e067c316864f012e006c2a88543020a01a453681010a9a0da41b3866f035e3d3c26c84d31df106be4758933119243144f1411f8c5a193c00d810111c610fc08f419f863618b432780970202067c29741ad80aa026c05941a78c5a069c2e984e48357004c012843f0185069e0d38101033d069e00d83a7073e069c221842d087e06ac2e6871f10ee12ea0d5c0690be2071a0d3c0250c5a193c04b80130185069610a90bc8343) (ReplayFast.packedGroup 6 0x1dfc0478ddc8037096400d41999e32211c1e785c521e214ac298868b2242112c255844e811f03ec0548125111500966e7808f004a056e04a8e1a804b023c711819f004a011c0ad8035077613541ed87770e5a025448d8c250331056e0238e23033e023c0ad8035049a13541dd83db0ee220541b181cb252a38a20e5cded1bb6158c0ff89d31bdd056e711819f008e072c6e6815b1ba1072e012808f056638720ccc043251a49f409291430395023e0238e2309aa067c1dd808f0132354c6e6922902b61dbc6e88b1b0ec60e1407391ad08221bec203844b0a822a0a047c0471c46067c0128199039a07440478d5924521dbc3b192830a3a228c1cd90f6811f13541dd809f1ab6309c04792290ede2c6c3b1838501ce46b4208840708ea112c31f818e83a3356426a83bb07b61dbc3b1823b013e09548d68c1d0822023c1c284070df62a04541854109ba112c07e818e839b07340e88d5702b635720e8c5a309aa48a43b8876f0ee61ccc3b186cb03a2076e0ad8e1c83a303a470541998332074401d8e2883a313541dd836303a2356c71a9229252a1dbc58d8ddf0ec6039c1c291ad080e48ac208847483a3027c26a83bb07b61dbc1c281d104aa35620e8c3bb06c6385c94a85631046376c2e4922b1c2506660cc803b1c2e056c71e419980aa06620e6c23b00aa095a0e5c04303c1067e0128e2682b713dc1314141a4521dbc82189c70ec64a0c0d98627077646b43b986cb0ee21e4c8ac8135027201044df806d09aa0d8c8e290c302d607440ad878e81ff08a40cb40e9807a2c6c941805312e60dc2065c36316360dbc0b590ed241900960658e23004a011c07481cc81d70c1413840e9a4520eec2e981f50716079c12e40258196388c023802503b6174c01e92290ede1dcc3b186cb2506147402981c901fe3872012c0471c4648a43b887330ede032c2e984d5006a067c131836f07da03a42b6802501d6354c02089bf13660f3c6b140eb97da174c11483d30d76451428e852b0cf6009c1b680371ac626bc0a08d2101fa4452012c7730d96174c1dd803d004a099c029843d0a76062c35d826a81d3011c91487710e660dbc13184f30ede1d8c82183bb06c603a45f38beb1ace00ec6a9806d008226fc4e39235092e47ac82985a708ae0e4a074c04724521dc4399836f07de098c27c87730d961dbc3b187770f22174c26a83bb007a009413392832406014c319843d01d603a40e5818b04d200ec135c0990416294a134c6270f5630fc73487bb0d021d14330867d06a61aaa133c7730d9600f4846825c84c74764914425d8ee21dbc399876306e20f8c1c041bb87761dc43b787730e661d8c365836f06e246b490184f90a49066612b8e2c8197032c0dd819884b713ac2aa41bb808e07340dd42598a2e44b420883ed01ce11d2124c4d91fe106ee2e6809f0376092428f82579aba095470541bb837638da12ad22922aa416a0ccc0cb0332073687e8e1c8333032c1dd80470332455c04f8199039a092628f8e2c83b7147c6ae41cd8ee61b2c3b8879309aa073482d8d5d1ace0e141da850d06ea17dc540837907da354c26e800b09021f620e6c51f1c1506666b08e111c6239ac82d40cb808e032c0cc85cd1c46073404e838b150507362e684d50716073426e8bb0839b15b42e683d3238e010c1c5927d0fa207940c741af9b9a01044df89b3079e384a0c7c03519d2063a0d5c7730d96416c6ac419f9aae3844077d2290ee21dbc26a819e8197386c02381991c4648a43b8873306de03ec1f6876f0ec60eec1c580cb013a089c4ac8a83006e153c5f2837e8197066402381ab1c4648a43b8873306e20dbc0d780fb00560fbc27984f90ef21c2c3bb87910e5a1354027857707760d8c021927d03920fb494b8c1f18461e4c75d8ddd08b201bc24185690f9e1fb4332835702ea05c412480cb01de16a435741af87de0fb427984f924521dc42bb802b01f6310c61f84d507760d8c0d792971bd906be3c9811d08b201bc2b584828357384491487710e660dc41b783ed07e20fbc70b92290ee20eec1b18c1b182e00ac07d856700de4a5c6ed4199808e06640d58d59008e48a43b986cb20b6386a0d5c19924521dc43b784d5033e355a037c06f2295067e399836f07de0fc41f6837109de1d8c2bb83bb06c600f40e2923107ba2c6c8d681c9039a059c28e862701ce10440d5849908a6067c0128559087a276c0b585670725067e26e81ae81a3034435841998fa61dcc3658e311c22416c6b040c98f460322091c56d079e0fe48a285c50d0e1a2c29384df0bf218f409140cd83321404042c6770b2d011e78180850e32076c0668085033e37cc01a802f0ba20e240fa8cbb13d243f436d85d1071207d404a802f13ae101c07d9089072a005c02280471116030c08c80790d9e410c73889c70422171c5818253875a09c2117c35d039e2122066c0850e320334042819f0e6237cc7838eef045e3c32128c4d317c5093e1c380fb13da222a0c7d11d031d09361c38043005e0f4c03889d701f6101c37d87d121120e6c0f285450a6615248e387b508960b0c60580dc8027004c3ae40dd802603720dac0130369091600989348487004c2544241802621f211fc0130ca108d600989dc8467004c1d84029802600a2117c56300d6080c8c788730d9e1b442398be8819b033404240b98712)))) (q (q (q (ReplayFast.packedGroup 6 0x171c2e286870a4e06620ecd06b0051072e1dd92310fa634ac3b7823d238106ee1288f8e83530804695419f8cee102a05ac0b51d59063e34585c68317114c2638917244d056e2b983f482732cfc748413589aa011a077cd6f00aa36a204fc3cf02b502260d58e651c661ca46ea406f804a009c01a850f0cee08343a381030256017c14d8327050e07b4044404987a239b2016c3d103fd009e01287190092011c7118025005a009a02fc20d251d00b6914806f0ba208ec02f876f208644dc09689c7077648d43a087631176135401a91eb092e18a428e82110b8618b40f78505005a013c1c585590aba144c31f809f20e2019407984410d160d1459c8b9f186e076204fc62d002e25dc345834912d237a2037c05f00f602743b79043077648d43a0876303de13548f5838b00ce2a045208441086a2a146208a7e80bf017c03780951b9d01be04f8dce80bf07bc037850f00be085a065c043211101be6ea82b31c7501260238e230092009438c804109aa1dfc0378d5516d226fc09681791ac501be020806d09aa0eec9149159137e1dc43b7812d026a04e439990430ec6271c8d69283036618a40658de102f238e2024c0471c460eec8ab8047004a009c711804901e21dcc36580ef1aa63744901806f01ce15946e440ef8ee61b2c3b787630ee206046ac85770e6613542d180cd1c39027e2bb805380aa3872024ce23004a009c0c08047006a01246048d531baa03bc2b685cd1ba20ff414440498ede1d8c0238e23004a009c2d18181006a012400f8d65187a4a0c029851d1c76228c01889e88093009438c804900aa38ea024cd59004e009404f80471c460f4c3b78763250614742e0867b0b9a15b43da81810b46014c71691c70a1e06243b687770f2213541dd8035033e07b40d4818f0092062c22a808c833f155c71f863306ae1aba037c3bb22ae1dc4399879309aa0d8c08e845900de120c2bc837082b711a42ba823280a748a43b986cb0ede1d8c3b8873309aa00f4074836f25060dc402983f1257502d602a8fec804f011c013815b1b9e388c0cf84d5243e1dbc8219137025a01b43b880b508a201043bf8cbf1bb906be6f080b11aa9067e020877f09aa37b45b489bf025a39840bcc46b197d056e012819f1c4e009401380470a1e056c0dd817903de38a40e582090ba606ba0e5c5f71c3505e6020850f030202640e585f7137e084c10485d303d645941398031068205e411c42139ab6059c71641cb808238f46b389bf02cd06ee28781811ba203bc6a981ef0426017e104805e82b7396c6e987291c6208242e981eb02b606be92781dd2311056e15a8bf501320c348b24027804a011c71180270e32056a013c025004e067e2848e26804f0094013819f0357093471d419f9c3a388c012818101de011a0c5c1671c710336066805482b715dc0ad81e11c39056e26a81811c7a48a402a82b30ee21dbc3b9823b1ace1ccc3b186cb01d103c638c8024804f4a946ac4025808e00940788027031502161e983b70ada173412291c702b5009e01380850aee168c37387710ede1ccc3b19065033e373402089bf16d247ac709812d0822117c1e784db0975067e37387730d961dbc3b187710e660acc02a8d57019b08ec0744027804e021626c8e2a804f00d406685a308e21b9c01381db0ee21ccc1b884ef033e06ac0428dd483570214159419f9aca02161db856d0b9a0212066ce15183a0edc2b685cd1c321364373876f019a06ba0adc6bf010903c601280f102b6062e89a8e1c82b7056c64f8e0682b733ec70b40f19c4e00940e5815b004a011c02089bf08e203c47328e151cbe067c39482f509b63594719838b03ea399c26c8a8116722ec40c5826516ad03c602089bf1c4a03c40d5872908e2067c03d83bb1ab206ec2e981f5257201041c5825c8377027426d838b1f1e136454041ab804e136473440f180f6385c39484db1c1238642e984d9153203c45d8415b82b6011c01281bb1c0e09547328dd51c76397c01d8731099e38cc0d58d6484ab00940e5d1671c3906ae01e81ca82b7373c1268047004a381c0dd81ab02b60094238804704aa00ec70d41ab808e00940dd8e070356010c12b83bb12620fb41ec876f0eda0962131c4d9099e398a12cc0471c4a035c2678ddd0f1a38aa12bce6124da322c3b8877709de1ccc396836f07da095c0fd8c2084af0e2c84492111cd106ae1dd81ab07b109566b38e61099e076a0ddce07037609546ea91671ba1095626d845f07a222a4038803503fe38ec1d983ff070a20041bb8503001e1aca0ddc03509b606ec12a8dd50716376426c8a8121f62ec212ac07107a207fc15941bb806a06ec03883d103fe09360f08e6483ff136c22f81d191520edc0e841bb893211c46eb8d53037602f46ec41d18466036e1db81d101b5079e6bd8e8282cf059c91840b18e52158c1dd91f10eee1f2c3238c9f0d7202c20cfc041033d009e02089bf16d21b9c01381350ee21dbc39990430ec60dbc1b889c723d613cc0d987a5215e148a0cfc9bf033d078601d805483b700f41dd80270dce1dc43b7877303761ccc3b186cb19160dbc8d6805309f24aca0e8c6710801036e06d909c839b13647ce41cba3ea2f820cfc1bb0fa5050601e83bb0dce009c3b8876f0e661d8c1b7837106fe182c3c04025808e00940cf8e231c0e076c0a08d590082) (ReplayFast.packedGroup 6 0x447405380e502ee0372053c181005601c402185cd0ada0f4c8e3928d071649f43e881c903260644277828d014e17148a2809309d60d3c0ec40a780861f4401580710482021c88e80a701ca1a0c014842104b5034e01580710086090494f804324fa33a44aa40d192aa03ca066c0251f0d03260128f92816b00947d540b386ae135c0b840b18a564b72044c0251c4102161e9812d010e09142524081a3523b1203fd1a922de3aca037c041004a438c3a98ede80db04848b788c7214e0674369405b841a0a6c4a9405383fa3d3a027c0a90b05009e1e185a4804b03541dd91d507764664012802700ee07ec03a811901610096044804f004e01ec004804100a6016c013802503020eec3e9893105ea1dbc30590430ec6271c89b8497067206cc81987ab035202ca02dc1ad1b35013e01380530776013c153808500dd013e01381c700da013c02d8f95016a009c03d8009004a060467c8cf711a2020403f8218816b072c013404f809e01b47ca40b184ea0092044c0531b39013e027823b004e009423b805b011204640238bef040e14fa044c027004a0604069807480b701b402d4085835203ba037c0551ae5013e013804f00de02c40428027009e01bc05883bb011102c60f68fc2811307b40dd406f809e15dc01383bb00aa06a40368e8e809f013c0378f95004e0216090804680df013c08c802500da02d41069181128d01b611c802680b7368c029c053004a07a4103885480a7085c01240518a2a0322027c7d5004f00940138dff01a201440138047009e014c8f8876f208644dc3a9812d0a0e06ba029c05b009e3874028804100a6009c0238035004a06044df816717da35946b183b701b6281a02dc04f01a20144020808500b602c40d68e2c80b7014c0378088809f016c068804f019a00940f4838b0476011c0288041137e01b4029802708e200940c083bb06c647c46d791970ede410c3b18753246a47ac24b83e50b56104c3c5878721e611740ea864d167644bc59b40cd80a2009403d809d1831016e012802700b6401c713405b80a6009c01a802501d20222028c0f11b9e016c0818e1d0aee014c02380250302078402a8e6100a2133c066926c8207387402d8053008e06ac0138471004a060413181411ab200d4013802500a603a61c5850f03de31bc1db8677041a0cec08181dd180a41e414e85710ade17d42ee852d07d61234213855a80b71264029802708e2011c01283bb09b6016c6e88dd723e21dc43b787730e661d8c365840301d20e2c97280fb006e09da074cd5306de46b4901927f0c16461202dc05b1c3a15dc0f080d180a638a202dc053004e00d4012805b1812375428780db0205016e26d845f00e206ac1e881d080a7009c068805b00a6011c02089bf1c49014e0298e1c819b1dc43b787730e661d8c36580cc80a7011c02d826300a608ec1dd83d90ede1d8c3b986cb0ee21ccc08285a3008e00940c080e91ab20acc6e7405b879e016c0298dcf004a00d411483cf0ba206240f58f2d06ba0d6c0cb81ce80a704140298dce80b7009c22f84db00b5041601280270a1e15b4081c20d0205014601d805081ab1c6401240d19bfe0092042c7291ab501466b380951bad009601280d50476014423b80d1038a0212069c3bb0d9e1b4c3b186cb0ebe487482c920306de0dc40d882d509c2182c8ba40d181aa0144004806b07760d8c0238a67021e021401e8bcf018e2fbc0ed837f0da21ccc267836f06e2284c27c818701a21b1a042c0d500a2011c5338477063a368c0e38da480a3011c53380511e9644d47a8401b8242010424c801a80a303540828051010a0eec09f8f8d240e080c0b480d307b105a60fd810103323eda09fc105010a0eec09f804722e2080c6d190fd1f6d04fe08280d500a202141dd804724f604fc87e8da2827f368c03b86cf208644dc09689c70422040409f816b0ba22ff40b4416b9f7201dc36b87c50bbe3eda09fc0770d9e410c3a08fb482730e0c2e240d3808201ac1dd83630ede04fc3b1816b1cde034a082c051008202141dd8f95008e048486990cd1d8604b409d81791f2d01460828139007a01ac1dd83630fa634ac91887d50ede1dcc0c181190d961ac402880a101ce222a0cccce113fd04e6042813901aa011c0cc83bb024202541288da6833f0f440f181f3039d066673b80d48273021409c804682d30f3c01789e9070a066209cce89077604841288e8c820b021406a83bb008e04140f3803d14ce3a6401d8fef0d76147490e87650ed21d9c36886cd0ee601d4028816907ad04161dd8a671fda080c1248824810b0354082820303f600d402380851f1a073409c85a1076e067a0e6d1670e62369209ccf8d0b42174c6ce81f5071632ec09c8f9701b6337209cc04103f60eec09d90cd023217aa042c035027244d42d080851d0504e689a81390ba63a0c01d83fb19b904e67f9803b1d35041689a80470776073441240d5804a035409c823d020a3d7402a8e7d0eb2234209cc13901ab041411e8f8f008e071c53383bb09b203544124139847a1adc082836b027218d446842458cf64512082c025077608f469581fd07b21dc43688104847b08f470d82450776011c8b883bb01aa34aa122d1351f0608f601287a91e96009489a80470776299c695851f140508e61dd8213a2e2011a0ffc12117c507b61dd81a88333)) (q (ReplayFast.packedGroup 6 0xb7c383905f03e21f6c578923f0b5e06c4910803f067a40c207cc20f14b103b6317862b0aa902ce7b68e490a523f3a036c51f00d701ac7d6801900d601b47de80b30cee03b405e87710da21ccc0b08e2481db01ac7cb40c9808e3cca059c06b1c4a01ac03680191f7a02ec0908fb480db3c24035c16900d602cc08480c90cee035c2d8843301da07ec07c8e2105da01b207cc2b1057a18b41af81de81db16c406b843305da19dc1db8019038203b40cd81de819304240a080b300d605a407c8e21079219fc7c380c91d8903e600c8e5300323f5c07c8ee31a7234dc07681fb00db035c8b9806c81db0edc33b80d7025222142cc80ed0c3a427207cc743216e47e2064c4d10e86116c0998c9b0e0901ae0848141016605a426880f90cfe04440808cdd0ae215bc07c803b02d60f242b0836101923b5c035815c82d7035c68985dc82bb116c09986ee822334ec277820b01923a1c0888119113d03261058c31019104463c2897b07da035c76240f98416006469c80c8816704240a084dd02d60064059867f09a203e41ab8f868167134400c90151fae114c7298121156e45bc32f86d50e121d0c05981751dc604b40738125015232fc0ae811105f235420b5c4dd028213440848019041605ac33f90151ca6114c33f84d102422c1c8b787990daa1a6c384812502e204cc771416b81f22f641a8871f2496161c152827082d304247c9414182123c1209bc233081a4272084c137099a05040238025024649b43b887770da21ccc3c881090d5a197c70f8161876e01dc03a81fb023216646a89244821300941de84cd0032392429481088283006426e804724da05043b8867f0da238a48b78fb882b300947174137826e054a0a0c4cd0281054e0128e1e82832f6407c86930d2a4b1c346871f06a60d3c5ce86410b0e2ca409981611006009455e874b085e10ec3c48bcd082a2f0a09bc3bd099a04dc0a98169004a0f6c3b886d119e6050403b415382a604dc0ac8167804a3efa0acc01902b200ec1058d0301910566686820b0191054e09b83b7077a133400c81530cfe048c1ed87710da201dc0fd81c11556059c04e4153899a00640ac81691d2633fc0a94169877a13340b3c3db17c61dc408c86d10e6601dc0fd8d3b24860f120acce9d1a1a054e2c6814183f6032209bc4cd003213740a0867f17b203e434986950d1a1c7c92582bb05720ca41a78b9d0bde17b45eb8b93165209fc023841b0a5a0d5409b8133179a2f4c926862903664a2a0a0c019077a13347868be302423ee209fc09d153104be3bd9226824700947c841098cee069c7aa41058032040e0128fa681f32f649638ba081e700946cf40f18d3e2d52030c06101e21aa43508bde81e301845d3869d174503be3cc838d04a103360668f8481d33ea40128fb281bb0f4c116818e81930c9406e400f801e0322028c1ef00a1007e1dd801e8147100c05140e5879e054a071c1a30c95037609585ea81b713740228a9881ab011c79340c987d2037420d4045808a032406a89e51e65011602281091e71035626884c91e61032626c8c07099a3cea063cbd917ae1a6c5d040b594fa04bc2f48a7881130d3c1a585c680c32f645ea869f17410116627821c807b0d3c8c94019807a006470f8045003201848b38f90808b011400c8fa0808b0114042cc11008d016601c8058810313642679008808b006470f403d80323e7a013c1fd0b19007e1de83c11d41006600c801f0112009c00c856d0b9e082c1548101004a020401e83cf238e02d411486bb02e6451429582f1045e067c138403d804a00642b685cf19ba082c15480c70daa1e54367876d019200f405a8019004a01147d681210b9e08a41058101032e07e41e1845303ae132c32f80851aa232fa040c025003215b42e78cdd004e031c3679043014e0202063cf0522de3eaa053c46b01f244da040c041078e01ec00c856d0b9e337410582a9004a03540378f1b00b23fa2037c07b0011009e00c856d0b9e082c1548101004a01bc01383cf238e02d411486bb228a14ac345819f241e073a013c0190ada173c66e820b0552009405380b504520f4c8a2867b007a31ac0138f1b1da63fa42658081078604cc68840278cf6082c012807f0d9e1b4c3b686cb0ebe009c82c81c906e209c4277834523261662013cc6b1af236140138dba807b00947f38f711b72031c01e40a780320094064406f803215b42e78cdd01b601fc3679043014e44dc00d802500de3cca06dc0251e62434c76e40d580123f9a01ec019004a40446dc8ea9078600f482e86ba8193025474340b580123a5a053c3cf136501160128f0480330064044401b8276038a00cc0450036006401287311f2501b61db867701ae05642cb40458036018400c401b804a3e1c022801b016a01861db856d0b9a0f52022c01b016a00948b38f928037147c064801b004a3d3c6d08f05007a0a6c036401b804a41446d04019804a3e1c00d8045003200940b78f4e808b035400dc0a7217e1b3c821838b005603ec04e8061008a02d42e680251d0e336c66b8f05138e006c10881231f59029e053804301ab00949728f4e814f07f485f86d70e1e00ac0388043048217342b683d3238e03ec1c5927d01a61f440f280a70b8a4514049853d069e037c26e844c814f010c1c587d1251a00ac03882410b9a15b41e991c7010e) (ReplayFast.packedGroup 6 0x5960068ece82c300346d0415d801a3eaa0acc00d1f3d054e0068fac827f00347824133801a3a1a097c00d1f61048e0068ffa823f00347fb4105801a36ca081c00d1ec903ce0068ff481df00347e340d3801a344a05fc00d1ff902f60068db8817700346e040b3801a3612042c00d1b5502060068bf880d300347b94057801a3d62028c00d1ef1011e0068d96806b003477b4027801a3d3a012c00d1ee1007e710800d803e00640818153077e011c8b880251f42054c0238035099e009401383bf001a014429492a51e9901460a98047006a31c4012800d004e02544798ecc806b009c038801f003200d4016805102a6011c012800d012a0efc0408529042e3da2028c025001a009c04a8071003e00d400c802d1f95009e0c7800d004e085c006801f03d2082428785d3249e05ec00f850f001a077400c8cd0804f009c0288047004a0f0400f801901661364807402782a6015c0288047004a0f04042802700d102161e091710331015e028804700ae04bc013816e80af011c02b811f042a014403d8e25013a009400f801909b64adc7258a61027e0d5c53a8331055a08da02bc05102b1009e01390bf03fa1b5c367872d2086015a028c051004a061400f4051808e00941e0805102a645c47d04069a2e23d9a028c153008e009400681f51f5202ec08c882a807f19dc2e98160803f007c00682b300a2063a00fc00d00d208ec10b8085003e054c034802500a200fc681800d1ebe42fc368877124da3f8405e80d31fc502f685f86d10ee2009400f80bd1fc9021600f8f0080d30144012801f001a01a474a4057842a2bc40b2824680a301440a98047001a00941e091710af63e82028c153004a0f0402389f500ee1b443b88cd51f5100fe741801f8e3205b40238153007e006401289f5003d00fe006873102ba003487e8047020600fc1df800d02a649ec0fd8050807f0efc26a83db0ee21b440128057007e383202bc9f524f500fe7d2918f1c3d007e26a91fb248100360798153010a02fc082820100ee048c36b86d10f8a1dc4077800d003e0f6c2628133070a04141d9880107fe13bc281851100ae161432f848d006a256a006c085017e041410080770dae1f14091800d007e0ecc40083ff09de4a1c893403f810a02fc0778105040201dc3679043004a15dc01f84f5201e2734753400d810a02fc082820100ee1b5c3e28123070a060c1d983ff001a0df20c1c15d010a02fc082802509ea3ea2077c12301de021405f8105040201dc36887710dae1f140128133100213bc2c0838f07b6020406a4133810a02fc082820100ee1b443b880250266021405f810509ea14847ff4133804a4014913900881df048c38c8085017e041410080770dae1cb401280ef01aa04cc7b6923b06ae403a099c085017e0414091802501aa0e14038820100ee1b443b886d70e5a1f141be885b200a3d9c1ab923a81df041404280bf040203bc0914105804a3e940918509020a021405f80251c3e00947a683bf0f41048e0918085810a062c1e08183026606a40a9418b810a060c11d8055031d061600c8fa68307009470f8085004a00647d38025077e47c444b927f12621dc40fe84ef07da1b4403a81190a323d320b8c5d10ff9021601280851f0904be0128f4c810b05c404280bf020204bc38e802506d6174c0358fa8825f009405f812f1f4905e600d8f08825f009423b8e1e810b04bc05f8153010a006423b8fb6825f054c0ae8025025e3e9a0b8c0bf0012054a077c3f301dd02fe09180bf02db44d40ae40ef830a01da05fc16f01e6048c07780be826b097c13082e881df03bc09780250df6392c27787be825f0efc10940ef8a3e04ca05fc1030246060c077819b017e011c0128101025e378c72586631b1e1e5c3ca87c50eea33541c783f30afd04be012822907a617440cb8e45029205cc049800b034627a420283f70b8e21a42e240bf820202fc02380251bc6047409740bf804a02fc097ce4b0cc6062a05fc2290ba2065c1c283d3023200cc20380a917e627a405f819d01ea0222077c1230306011c0cd812f008e04d409080ef004a05e48b786d50f2a1c2436786f7024208a41e981010ba2065c7d18edb09020fb40d189af253e04b40cf91b702da05c405080e706a200cc12941a3832e0e1400b800b08ce27a41bd85c70d0e263a0bcc179029240220cec22907a6024c0058377073232fa0cdc02500323e920c1c183024503be269866301dd060e0c1819b008e067426a83c103fe00640128e46833700940cd4183831e060c023819d87820094724812104a2403a0c1c18f07820264023813503fe060a0bcc1792011060e8ae80251bc6174437d85111c9615dc23886630305066e75280191d45000e2298002833300947e4403f807e3a7a0b3c1671f81038610180e08327048c7c94191a0ca46e43ad418f804a3a1201fd0010fde1b3c82186d70f961cb468a803f200105ae10080770dae05ac36741878392419a070c4f701c1060e554817785e619e2078c0f1170500fe68c803f200505d67ea80251f9905be0128f8481c3038403b416b8e5a1f2c821803e82d304a42328168823f133c08f41698a0e300436f8564823f047c90f415d804a3e8208ac3e707d2045202cc3cb00b105067d98133804a3e92044c5c50112425a088c20f16fd0426011800e807f08042b18215079a))) (q (q (ReplayFast.packedGroup 6 0x1dc08c811b03f600fc1ff83b3012e19dc24a81e708c500fe04b803f0361014e00d819a804b006c0cd816102a600c48f389c30dba0094368918f03a2147c0a98161138600c401291e70dba1b448c781d1217e075c2e9807c8063054c00d80310336270c0ae403180f60264029401b82a6058403d80890806006c05b840f00621b7436880d7012f07bc0ee408982ba01ec03785a301d219fc264809909ba0bcc3468a9e800745bc00186ce810b0a2c0d240038eda410c1e68002810705e437090e28007132c229813b00063c54041407d80d60732037c021025d016686587da809b0134109405783e207fc067820680a303240d6810f023d00d608083850ba2263c01a80b118d100d608085d1205e263c6be4021827e056400c81dd006a008400f80470402025a023d0d302c900d609f801903ba007c02c80350042033201ac7c901d1008609f801903ba011c00f8035004201440b680bf08b2048426b86630f31014600f803521a6066a010c021002a01bc028805701e601ce26d845f0256265a010c01502020f3c09681310416060c1d984db08be0ffc89384bb0cea05ec20b802109e101be08c811b03060ecc4744057878e27e40b0405180ae005201ac01f00b2011c03d80350132056401a812108d60f3c1e38051041a22d409689f880a3014400a4059808e00540ae846b09b604a44cb40578e620572028c0a9080e00cc2358073020206e40928cbf068e0f8444580c5028a088c87782f705fe06d41374047827e007c0238051008e015c00c81db003e0054203803300f602dc0e5812100b204b40548125189a499c062806905fe080c0c64059803e011c02b81c100f600540198407016e072c8b786d50f2a1b3c821801903b61fc41c6876b0389015e023801f002a023c028c18521a6047a023c01f0032005403d813b00a20264023815100b2015c08c811b03f206640c192750dba014c368918f0315015e1e58a190256015a02cc05902c1011e203803300f602a405b80470232048406280bd03a20a6c93a82190049011e054813b0796101c02b8059099607940928c4d1116011c07382030225015e4fc80bc80a3007c01a80150e6204ec02880570d9e01fa02bd04300fa045a028c18321a603ca01ac08f002b064c0ac806f0032007c2d185d101aa0f3c2d1801f00de00642e880d500f6027400a809f07720224042805720a2078c01280350f92014202bc05702e9021604280bb03c9027e0ee845f09b646e4367875b00ea01dc3f7811903f6251c02b40158ba2006407d82170716089c4f68ef5002a14e42a2854f18ae0ee406d809f0a9e151429c83f9020213b405a861501c5036e00c85b30b6a18d41078a47142e295452f8a5b14ae22f43db83ae816b027c1fc8019020208cc27685cb0486129c2258409090e17e405a81ea81ab01ec04e80d5008a137454085510a9a14dc2a18a4315362a5c54a85ff0939035603d809d03ba014c0b440b7a1ca03d4093406f803201ba051c0f501fa43bc11188ee80af1adc02b406f832602dc037801f01460ee4044807b013a035205dc0b3017a1f2405d40d58c6a03e2044c3f901aa08245f881d9046a022206ac21701b61fbc367904301aa44dc10d80e081ab08dc06a40e182c204fc894819a81b70fe466481a303aa075c07782350479028e05b806f003e0774051840309b6117c1e7812b091e06443f786cf0272038408140a3879e136c22f88a907f200c4282812b0146055433740b780de007c03d809d01d202dc0d8816703660d5c09d8156816f01ec04e80db016e01ec04e810902d207940f081e320a205d20b4c6b700ae00d408181a100d104264ac801718ad02de03d809d01b6014e20184710062060403d829b02d204ac0a88053018a28c451781090c1e28cc05b829680df007c0378192832303bc0c88056847b05947c787532256363a11ac23d0469038e4a880e2847b102462642398012033211bc0f30f9202fa09cc39b07320e5426d813882af28dc0ab8a76827301041e390430ec644dc4e3812d042204e20abc75102ad056e10f812902b505e609d929a80a7014c0bc422f8bce3b42116c5e713c1087e0398465046507e60de8d74812f025c0cd4117a26e05b2089d0b900f103ae0898117043e03aa0f7c21d00ed020604081f882fb07240be411d823a04840f740538262014a10cd045231d02260f090d3033101b60cb8088803b1264036400f803a003a0e7c46d2429042600e810881cb065c072416b87a2073a040c085010208640b581e4803704b4283801a80a704ec0c2400d801a014a10ec00d24a108660068bf68427003480f420d801a2fea105c00d18f108260068d32840f003472941ff801a39420fec00d1e6d07e60068d5e83e300346fd41ef801a37920f6c00d1ca907ae0068d3c83d3003469c41e7801a328a0f2c00d1b79078e0068f7483c300347fc41dd801a3eba0edc00d203107660068f3483af00347e841d5801a33d20e8c00d2025073600690168397003480841c7801a393a0e2c00d203907060068dba837700347f341b3801a3fa20d8c00d1e3506be0068fea835b003480d41ab801a40520d4c00d2045069e0068fd283470034789419d801a336a0cdc00d1d8906660068ee0831f0034771418b801a3afa0c2c00d1dbd060e0068edc82f70034772416f801a35e20b6c00d1dad) (ReplayFast.packedGroup 6 0xc0c0c9402f8002006c11485d1032e0f4c00e8101008200dc10f8575136e170c2958049067e0d740174049a12a0072021c5dd167900de000801b045217441e9801d073600dc2e340418ba200740ef803790924252012cdb70001006e00082290ba20074232814909b601243e6801700350076000801d029200a411485d1135e05cc00b82f10035007601280370ba6013400e80e8806f00dc012c001004a04041e982290ba2065c01c80410b8614ac1ae8042808f050423b81ec808704041ad82c28083000411485d1032e26dc1ae8052806300ec05f4025809e00940e580c9038a071c8b781210daa1e54026801903b6198c39c848508ee0e441f6819305820874439402581d200ac021804509ba040400e802500c2161c38f822f2326193c01f82bb0c32242a012c001003a00ac080863d00a22124012868d0d2200fc0a385f30541009642888490c7e00ac23786570062424c0298001004a074c02080cf008d014e000865702020f4c4c386890a5600ba020c001070a14ec0c989870082015a028c63d09ba00740228177018d010e00080430442089408080510076034c87740518002010c114812e8087010c027c5d1005300a4097404d80a20002014c0290001010e00080e9009e010c028804d007604ba027c001008a13742c38061007a1c7c32789af003219e400586190c36013a026c00103a602fc00e8002808f011426e81ab042606a43318bb28087000421d842f039e00ac08083d30c7a23fc01f85c70d12028a001c00100060092020c477004900fe00085f911fe149c4c3403980020abc15d81430b2500de00081d3004a033c09740318002050c948402f8002257c2c9402b8002034c01d80ff03d100a601d8158804b0134000402181da16b200dc001029211ac1e888b5037e067c075401580e20002007c23f20c5003682880268013000400d922b003e006c00a8161001e0fb4004800d00ee1b543ca8153192623cc0ae401b82c2003c00d840302b9006e00f811d02c2003c1f680750daa1e540cd848109ae03a200ac1610002006c00a800e803705840488193003e006c0ae8121001e0fb4463401b8af6058200ac2b3080e064a007c00f03260e2c00f801502320024000813f0566006c07d805b001a01e436b872d008642240e4824b06ae03a200dc01f09de005408c90a6802b003c0c9801f003603ec060815d21ba02843f48009002a0a6c0cd813f0002010c03f86cf0dee46dc67e812d02a600343e0821124fa0724917401b80020acc86e80ab01421fa40218071005609041db8071027e067400f819b0296054c1e8845f026d00260048000802b4a64056400f8e7e00bc0078015108e0e1c1bb832d072a0e6c1c38001012a18d4277801b003e01dc36b81dd0f8a4494097401b82c600bc02190f1010e03640108062802b003c1a7862d003600040b1895500020e1c065400f800200bc0218095001e0e1c1bb832d072a0e640498025002a06dc0e1866d005212ec21785d50ab900a6000800f005e0e1c1bb802500860e54049832d002a06dc33681c3088200a42ae4015800202541ca804301260e6496c8231069a127c26184270baa03a431a820f01e20052014c001012a1752012c001005e0254398800f070e0cb431a820f0baa13740228b72801f211c00080950032083c31a8043135e08ac60583870002010c038802f005200944d7822b13a2006c398816306ee01941cc800f19760342007c00100860f4c4d789d1012a15042de880d20aa12fc007804513162de45ba8b530d3e0712012c001008626bc11583d3011a274400d8163005e01741bb837b073607dc16180218a8a471a00dc7310002010c423838701ee19b42a48205070e03dc20c844a802b18d40884001800204ca004c0950199000e06781228003007c001806f079a000400d8015001202f41db84db080604144a580b3008243440b740098012000c0378001003600841db84db080629a44a5811900ea1b3c82189cd01de011c0d14021802a0572004c015000601ec28f8021001206ea010c0030072000400d806f079a0edc26d8403129604fc868819a802b00040b0807b00060054004851f03250056066806f079a08544e6817f0dba1b448b7828a80070054000801b000601cc0c94015802a01ec11c401583ba01bc1e68215040205fc11d80010101001e06f863f18d1000e0ae800102c207740378563079a000400d813f0242001c4fc821b03350006010812f027e00541e6815d22de000c367815320861bdc0008159014e066a00ac01503ea04ac4154015842e00941b5801500f602744ac80370062040c09180ef09d242fa018c025042e00c4066836b002a04bc02c81a5010a0484045403180f602740844025832601ec04e8031004a0e1c01f81a701f602e4033818700d100fe03d809d005e0e1c07d8407049e275c1fc806713da043442380c307320e6c2a483010632113c2258631095619744c74031804206bc0fe812321a6023c0c7402580f6008404e8025006206c414581fd0c760e1c07d803702fa019a018c02500f602740c9863b049e00dc08c808301d1009603d809d07963bfc0b3813b0c76093c01b81192199006e0b0805302a6479c36e86d100f600c404d80250036054409581bd02be068a018c15302c2014c8f386dd0e661b4409e8025006201bc08083cd13f2)) (q (ReplayFast.packedGroup 5 0x40018054800b0334001c13f000a000c0cd4005800a0064014400583ba00a40078027003e046c03a86cf0dee00440a580050daa1c2436b870f0406002c0c98033080e001c00f86fb226a13bc0ca828d008a053a008c0070016064c00f811b00ea1b543ca91350396363c0e2400f80161c640c9400b88ee007a003c5d1000200ac0808229000e002c06e89870a5605aa005c001020200ac003801104520064005816b033e012c0c488310a56008c0078467045a041a007c001002a08a40158101000e002c0b5852b033e15cc2ba839b0022064c00c83d1003e000c2fc863d0aae13bc30e800f08ee429c89380a4801700041d5822907a20aec15c868b253e053400b800b0f9a130c26d880d083a039406140118002004494f80dd001627a2008c00104520f440b5819f0b260afc025883100da00444f440078056040415782ab0c7e07cc003801b070a157463485270025006e000800707da07cc114835d04e207ec00f91cb0325001e00081f304520d7413881fb0c7e0ab4157802b0202006400f809502c2001c0c980770da61b2c23b81e12406039c07282e8800f000431f82ab055e0f441c28c690a22006c00389e91a5a23fa00dc2ab055e1a1c1fc80348027000478c83730025001e00082290b8d000e003801b0ba6000a00dc007003600740808021000704bc000800703a600ec0014021802a0004016916700d5006e00080310351001e00080070ba208a41e9801d08ca006c01780370b8e15d42e18527032e04042ee802109ce073c0948114804300042e88229003a119400d802f006e170c29581970202001c012895f0a4e0064010835d008d0086000801d045217440cb8465003600bc01b85c307a6040401c8007004a051c295895f00420d7400082290ba2065c08083d3007200742328007004a051c817801b005e00dc2e1852b12be01042e38575008605c4138843f084a04d4085861b007d001e00085d104520f4c00e8465003600bc01b85c70aea170c293852b032e006408082fd0bba010c01e80470cea00042448101045217440cb83d3007223fc05781cf05e226d42128006808f185c28d85331e5900f640085330079010e000801d0ba2006c2328229005e00dc1e985c70736065c080815a808300042e8822907a60074232801b005e00dc2e385750736065c080804102b500f61838270806f212401e8024805f000400d8101045217440cb83d3007200742328037005e010c1cd85c7130e212429585310a7600940a380208087000411485d1006e00bc0cb83d3003a040410f85750ae6010c020c001045217440cb801d0202109c31e810b007d00de00e8019008e) (ReplayFast.packedGroup 2 0x56400f813f0012000400680048003000c09f8009000e064c000800b00ee07ec33b85890d9239fa005c0070326000409f80090da61b2c3af905906e20724277805e800f44d4001c71903260574000850f027e00248b786d30d9641640e4805e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28060 : (runProg 6 (evenMask 217) (s28060,get4 s28060 0) p28060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h52 h56 h70 h74 h80 h85 h94 h99 h104 h108 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28060 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3891,(R Z7784 u99 99),(R u1 Z9 1)⟩,⟨Z1111,(R Z4712 u56 56),Z1111,Z1111⟩,⟨(R u108 Z2155 108),Z6018,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2949 57),(R (R Z6943 u70 70) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4176 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4861 u8 8) u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2351 u38 38),Z6274,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3227,(R Z7087 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z618,Z4372,Z618,Z618⟩,⟨(R u94 Z1532 94),(R Z5168 u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u116 Z2568 116),(R Z6534 u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3463,(R (R (R Z7413 u21 21) u80 80) u85 85),Z3463,Z3463⟩⟩,⟨⟨Z883,(R Z4540 u56 56),Z883,Z883⟩,⟨(R Z1788 u36 36),(R Z5504 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6781 u80 80),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3712,(R Z7565 u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4008 u8 8),(R (R Z7816 u104 104) u128 128),(R u65 Z30 65)⟩,⟨Z1180,(R (R Z4758 u8 8) u36 36),Z1180,Z1180⟩,⟨(R u108 Z2252 108),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2982 121),(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z406,Z4226,Z406,Z406⟩,⟨(R u27 Z1363 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2401,(R (R Z6317 u80 80) u104 104),Z2401,Z2401⟩,⟨Z3274,(R Z7140 u99 99),Z3274,Z3274⟩⟩,⟨⟨Z686,Z4412,Z686,Z686⟩,⟨(R u94 Z1549 94),Z5219,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2613,(R Z6593 u99 99),Z2613,Z2613⟩,⟨Z3538,(R Z7450 u80 80),Z3538,Z3538⟩⟩,⟨⟨Z931,(R (R Z4573 u36 36) u56 56),Z931,Z931⟩,⟨(R u101 Z1895 101),(R Z5734 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,(R (R (R Z6810 u21 21) u85 85) u104 104),Z2805,Z2805⟩,⟨Z3756,(R (R (R Z7599 u21 21) u85 85) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4044 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1206,(R (R Z4789 u8 8) u36 36),Z1206,Z1206⟩,⟨(R u108 Z2268 108),(R Z6094 u70 70),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3105,(R (R (R Z7001 u70 70) u99 99) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z508 74),Z4272,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1391 91),Z5066,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2433,Z6378,Z2433,Z2433⟩,⟨Z3337,(R (R Z7320 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z749,Z4460,Z749,Z749⟩,⟨(R u91 Z1584 91),Z5401,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2684 116),Z6656,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3577,(R (R Z7478 u80 80) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R u91 Z979 91),Z4616,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1962 37),Z5796,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2853,(R (R Z6862 u104 104) u128 128),Z2853,Z2853⟩,⟨Z3813,(R Z7644 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z189,Z4096,Z189,Z189⟩,⟨Z1241,(R Z4819 u8 8),Z1241,Z1241⟩,⟨(R u101 Z2307 101),Z6150,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3161,(R Z7029 u70 70),Z3161,Z3161⟩⟩,⟨⟨(R u91 Z557 91),Z4320,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),Z5099,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R (R Z6428 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3386,(R Z7374 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z783,Z4504,Z783,Z783⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5475,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2700,(R Z6725 u70 70),Z2700,Z2700⟩,⟨Z3641,Z7525,Z3641,Z3641⟩⟩,⟨⟨Z1021,Z4662,Z1021,Z1021⟩,⟨(R u57 Z2070 57),(R Z5871 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2929 57),(R Z6922 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3860,(R Z7736 u99 99),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3982 u8 8),(R (R Z7790 u99 99) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨Z1134,(R Z4720 u56 56),Z1134,Z1134⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6032 u70 70),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2953 57),(R Z6947 u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z335,Z4188,Z335,Z335⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4869 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,(R Z6296 u80 80),Z2371,Z2371⟩,⟨Z3252,(R (R Z7101 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z639,Z4380,Z639,Z639⟩,⟨(R u94 Z1537 94),Z5177,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2577,Z6550,Z2577,Z2577⟩,⟨Z3472,(R (R (R Z7418 u21 21) u80 80) u85 85),Z3472,Z3472⟩⟩,⟨⟨Z894,Z4548,Z894,Z894⟩,⟨(R u116 Z1860 116),Z5508,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2781,(R Z6788 u80 80),Z2781,Z2781⟩,⟨Z3719,(R (R Z7572 u21 21) u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4016 u8 8),(R Z7852 u128 128),(R u65 Z34 65)⟩,⟨Z1184,(R Z4765 u8 8),Z1184,Z1184⟩,⟨(R u108 Z2256 108),(R Z6062 u70 70),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6969 u21 21) u70 70) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4246,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1378 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2411,(R Z6339 u80 80),Z2411,Z2411⟩,⟨Z3283,(R Z7146 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R u94 Z707 94),Z4422,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1553,(R Z5294 u56 56),Z1553,Z1553⟩,⟨(R u116 Z2624 116),(R Z6608 u104 104),(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3545,(R (R Z7455 u80 80) u99 99),Z3545,Z3545⟩⟩,⟨⟨Z935,(R Z4580 u36 36),Z935,Z935⟩,⟨(R u101 Z1899 101),(R Z5755 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,Z6819,Z2821,Z2821⟩,⟨Z3776,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4800 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2272 108),(R (R Z6100 u70 70) u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3112 57),(R (R Z7007 u70 70) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z512,Z4288,Z512,Z512⟩,⟨(R u27 Z1396 27),Z5076,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2438,(R (R Z6402 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3352,(R (R Z7329 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z765,Z4468,Z765,Z765⟩,⟨(R u91 Z1592 91),Z5448,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2688 116),Z6666,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3591,(R (R Z7489 u21 21) u85 85),Z3591,Z3591⟩⟩,⟨⟨Z989,(R Z4636 u56 56),Z989,Z989⟩,⟨(R u37 Z1972 37),(R Z5812 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2857,(R Z6885 u70 70),Z2857,Z2857⟩,⟨Z3823,(R Z7654 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z193,Z4114,Z193,Z193⟩,⟨Z1245,(R (R Z4828 u8 8) u36 36),Z1245,Z1245⟩,⟨(R u101 Z2316 101),Z6238,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3183 u30 30),(R (R Z7036 u70 70) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z570,Z4342,Z570,Z570⟩,⟨Z1446,(R Z5134 u56 56),Z1446,Z1446⟩,⟨(R u121 Z2523 121),(R (R Z6441 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3410,Z7385,Z3410,Z3410⟩⟩,⟨⟨Z790,(R Z4514 u36 36),Z790,Z790⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5481,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2714 37),(R (R Z6730 u70 70) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3651,(R Z7534 u99 99),Z3651,Z3651⟩⟩,⟨⟨Z1027,Z4670,Z1027,Z1027⟩,⟨(R u121 Z2106 121),(R Z5954 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),(R Z6927 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3866,(R Z7743 u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3990 u8 8),(R Z7803 u104 104),(R u65 Z22 65)⟩,⟨Z1148,Z4728,Z1148,Z1148⟩,⟨Z2170,(R (R Z6042 u70 70) u80 80),Z2170,Z2170⟩,⟨(R u121 Z2973 121),(R Z6953 u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z350,Z4198,Z350,Z350⟩,⟨(R Z1329 u30 30),(R Z4876 u8 8),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2378,(R (R (R Z6300 u21 21) u80 80) u85 85),Z2378,Z2378⟩,⟨(R Z3260 u128 128),Z7115,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z665,Z4394,Z665,Z665⟩,⟨(R u94 Z1541 94),(R Z5189 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2581 116),(R (R Z6569 u99 99) u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3508,(R Z7424 u80 80),Z3508,Z3508⟩⟩,⟨⟨(R Z904 u2 2),(R Z4556 u36 36),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u37 Z1885 37),Z5557,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,(R (R Z6793 u21 21) u85 85),Z2794,Z2794⟩,⟨Z3735,(R (R (R Z7588 u21 21) u85 85) u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4026 u8 8),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1196 u85 85),(R Z4775 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2260 108),(R (R Z6072 u70 70) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6976 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4254,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1382 91),(R Z4903 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2418,(R (R Z6349 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3317,(R Z7293 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z726,Z4442,Z726,Z726⟩,⟨(R u27 Z1560 27),(R Z5323 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2675 116),(R Z6619 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3564,(R (R Z7462 u80 80) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u27 Z945 27),(R Z4588 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1904 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2830 u56 56),Z6842,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3784,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z4070,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1231,(R Z4805 u8 8),Z1231,Z1231⟩,⟨Z2276,(R (R Z6118 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u121 Z3136 121),(R (R Z7013 u70 70) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4298 u56 56),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1400 27),Z5085,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2445,(R (R (R Z6413 u21 21) u85 85) u99 99),Z2445,Z2445⟩,⟨Z3373,Z7340,Z3373,Z3373⟩⟩,⟨⟨(R Z772 u80 80),Z4478,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,Z5453,Z1606,Z1606⟩,⟨(R u116 Z2692 116),Z6681,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3596,(R (R Z7495 u21 21) u85 85),Z3596,Z3596⟩⟩,⟨⟨Z1003,Z4646,Z1003,Z1003⟩,⟨(R u101 Z1999 101),Z5841,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u116 Z2892 116),(R Z6891 u70 70),(R u116 Z2892 116),(R u116 Z2892 116)⟩,⟨Z3835,(R Z7661 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4128,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1249,(R Z4847 u8 8),Z1249,Z1249⟩,⟨Z2329,(R Z6257 u99 99),Z2329,Z2329⟩,⟨Z3201,(R (R (R Z7069 u21 21) u80 80) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R Z590 u44 44),(R Z4356 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1476 94),Z5141,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2547,Z6456,Z2547,Z2547⟩,⟨Z3436,(R Z7399 u80 80),Z3436,Z3436⟩⟩,⟨⟨(R Z801 u8 8),Z4524,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z5488,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u101 Z2734 101),Z6742,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3690,(R Z7540 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z1032,Z4688,Z1032,Z1032⟩,⟨Z2134,(R (R Z5978 u21 21) u85 85),Z2134,Z2134⟩,⟨(R u121 Z2941 121),(R (R Z6932 u70 70) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3875,(R Z7758 u128 128),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u8 8),(R Z7809 u104 104),(R u65 Z26 65)⟩,⟨Z1168,(R Z4751 u8 8),Z1168,Z1168⟩,⟨(R u108 Z2203 108),(R Z6046 u70 70),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),(R (R Z6958 u70 70) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z4212,(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R (R Z4885 u8 8) u56 56),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2382,(R Z6312 u80 80),Z2382,Z2382⟩,⟨Z3267,Z7131,Z3267,Z3267⟩⟩,⟨⟨Z671,Z4404,Z671,Z671⟩,⟨(R u94 Z1545 94),Z5213,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2586,(R Z6579 u99 99),Z2586,Z2586⟩,⟨Z3514,(R (R Z7444 u80 80) u99 99),Z3514,Z3514⟩⟩,⟨⟨Z920,(R Z4564 u36 36),Z920,Z920⟩,⟨(R u101 Z1891 101),(R Z5616 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2801,Z6800,Z2801,Z2801⟩,⟨Z3749,(R (R Z7594 u21 21) u85 85),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4036 u8 8) u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1200 u85 85),(R Z4781 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2264 108),(R Z6082 u70 70),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6996 u70 70),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u74 Z501 74),Z4264,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1387 91),Z5005,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2429,(R Z6369 u104 104),Z2429,Z2429⟩,⟨Z3327,(R (R Z7307 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z732,Z4450,Z732,Z732⟩,⟨(R u27 Z1570 27),(R Z5375 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2680 116),(R Z6624 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3570,(R (R (R Z7467 u80 80) u104 104) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u91 Z970 91),(R Z4608 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z5778 u36 36),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2839,(R Z6857 u104 104),Z2839,Z2839⟩,⟨Z3791,(R (R Z7621 u21 21) u85 85),Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z184,(R Z4084 u36 36),Z184,Z184⟩,⟨Z1235,(R (R Z4809 u8 8) u56 56),Z1235,Z1235⟩,⟨(R u37 Z2285 37),(R Z6134 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3143 121),(R Z7024 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4308,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1404 27),Z5093,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2455,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2455,Z2455⟩,⟨Z3380,(R Z7364 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z776,Z4494,Z776,Z776⟩,⟨(R Z1627 u30 30),(R Z5467 u36 36),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2696 116),(R (R (R Z6718 u21 21) u70 70) u85 85),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3620,(R Z7504 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z1014 u52 52),Z4656,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5849 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2917 57),(R (R Z6900 u70 70) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3841,Z7675,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z4156,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1253,(R Z4856 u8 8),Z1253,Z1253⟩,⟨Z2341,(R Z6264 u104 104),Z2341,Z2341⟩,⟨(R Z3205 u128 128),(R Z7079 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u74 Z605 74),Z4364,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u94 Z1528 94),Z5159,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2561,Z6471,Z2561,Z2561⟩,⟨Z3443,(R Z7405 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z859 65),Z4532,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1761,Z5493,Z1761,Z1761⟩,⟨Z2758,(R Z6771 u104 104),Z2758,Z2758⟩,⟨Z3696,(R (R Z7545 u104 104) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z1036,Z4702,Z1036,Z1036⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z5999 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2945 121),(R (R (R Z6937 u70 70) u80 80) u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3879,(R (R Z7773 u99 99) u104 104),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3974 u8 8),(R Z7785 u99 99),(R u1 Z11 1)⟩,⟨Z1114,(R Z4714 u56 56),Z1114,Z1114⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6020,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2950 57),(R (R Z6944 u70 70) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4180,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2353 u38 38),Z6282,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3234,(R (R Z7097 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z619,Z4374,Z619,Z619⟩,⟨(R u94 Z1533 94),Z5171,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2570 116),(R Z6536 u99 99),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3465,(R (R (R (R Z7414 u21 21) u80 80) u85 85) u99 99),Z3465,Z3465⟩⟩,⟨⟨Z884,Z4542,Z884,Z884⟩,⟨Z1791,(R Z5505 u56 56),Z1791,Z1791⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6784 u80 80) u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3713,(R (R Z7568 u21 21) u85 85),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4009 u8 8) u36 36),(R (R Z7817 u104 104) u128 128),(R u65 Z31 65)⟩,⟨Z1181,(R Z4759 u8 8),Z1181,Z1181⟩,⟨(R u108 Z2253 108),(R (R (R Z6051 u21 21) u70 70) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z6965 u21 21) u70 70) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4238 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1364 27),(R Z4892 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2404,(R (R Z6320 u80 80) u104 104),Z2404,Z2404⟩,⟨Z3276,(R Z7142 u99 99),Z3276,Z3276⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4414,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u94 Z1550 94),Z5220,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2616 u52 52),(R (R Z6598 u99 99) u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3539,(R Z7451 u80 80),Z3539,Z3539⟩⟩,⟨⟨Z932,(R (R Z4574 u36 36) u56 56),Z932,Z932⟩,⟨(R u101 Z1896 101),(R Z5747 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R (R Z6812 u21 21) u85 85),Z2806,Z2806⟩,⟨Z3757,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4046 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1212,(R Z4792 u8 8),Z1212,Z1212⟩,⟨(R u108 Z2269 108),(R Z6095 u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3106 57),(R (R Z7003 u70 70) u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4276 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1393 91),(R Z5069 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2434,Z6379,Z2434,Z2434⟩,⟨Z3339,(R (R Z7322 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z761,Z4462,Z761,Z761⟩,⟨(R u91 Z1585 91),(R Z5412 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2685 116),Z6662,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3578,(R (R Z7482 u80 80) u128 128),Z3578,Z3578⟩⟩,⟨⟨(R u91 Z980 91),Z4622,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),(R Z5798 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2854,Z6871,Z2854,Z2854⟩,⟨Z3814,Z7646,Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z190,(R Z4106 u56 56),Z190,Z190⟩,⟨Z1242,(R Z4823 u8 8),Z1242,Z1242⟩,⟨(R u101 Z2310 101),Z6160,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,(R (R Z7030 u70 70) u128 128),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z558 91),Z4326,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),Z5100,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2499 57),(R (R Z6429 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3390,(R Z7375 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z784,Z4506,Z784,Z784⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5478,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2703 37),(R Z6726 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3642,Z7528,Z3642,Z3642⟩⟩,⟨⟨(R u116 Z1022 116),Z4664,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u57 Z2074 57),(R (R Z5902 u21 21) u85 85),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2930 121),(R (R Z6923 u70 70) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3861,(R Z7739 u99 99),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3984 u8 8),(R Z7794 u99 99),(R u65 Z19 65)⟩,⟨(R u94 Z1136 94),Z4722,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u74 Z2161 74),(R Z6038 u70 70),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2954 57),(R Z6949 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z347,Z4190,Z347,Z347⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4870 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,(R (R (R Z6297 u21 21) u80 80) u85 85),Z2374,Z2374⟩,⟨Z3257,(R (R Z7104 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z640,(R Z4382 u36 36),Z640,Z640⟩,⟨(R u94 Z1538 94),Z5181,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2578 116),Z6558,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3475,(R (R (R Z7420 u21 21) u80 80) u85 85),Z3475,Z3475⟩⟩,⟨⟨Z896,Z4550,Z896,Z896⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5529,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2790,(R Z6790 u80 80),Z2790,Z2790⟩,⟨Z3721,(R (R Z7573 u21 21) u85 85),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4018 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1193,(R Z4766 u8 8),Z1193,Z1193⟩,⟨(R u108 Z2257 108),(R Z6064 u70 70),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R (R Z6970 u21 21) u70 70) u85 85) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4248,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1379 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,(R Z6341 u80 80),Z2414,Z2414⟩,⟨Z3287,(R Z7149 u104 104),Z3287,Z3287⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4426,(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u27 Z1554 27),Z5315,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2627 116),(R Z6609 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3546,(R (R Z7456 u80 80) u99 99),Z3546,Z3546⟩⟩,⟨⟨Z936,(R Z4582 u36 36),Z936,Z936⟩,⟨(R u101 Z1901 101),(R (R Z5757 u36 36) u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R Z6821 u104 104),Z2824,Z2824⟩,⟨Z3778,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4801 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2273 108),Z6106,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3118 57),(R (R (R Z7008 u70 70) u99 99) u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4292,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),Z5079,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2439,(R (R Z6404 u21 21) u85 85),Z2439,Z2439⟩,⟨Z3353,(R (R Z7330 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨Z768,Z4470,Z768,Z768⟩,⟨(R u91 Z1596 91),(R Z5450 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2689 116),Z6668,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3593,(R (R Z7491 u21 21) u85 85),Z3593,Z3593⟩⟩,⟨⟨Z992,Z4640,Z992,Z992⟩,⟨(R u37 Z1973 37),Z5814,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2858,(R (R Z6886 u70 70) u80 80),Z2858,Z2858⟩,⟨Z3824,(R Z7655 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4116,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1246,(R Z4842 u8 8),Z1246,Z1246⟩,⟨(R u101 Z2317 101),(R (R Z6241 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3192,(R (R Z7055 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z582,Z4344,Z582,Z582⟩,⟨Z1447,Z5135,Z1447,Z1447⟩,⟨(R u121 Z2529 121),(R (R Z6444 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3432,Z7386,Z3432,Z3432⟩⟩,⟨⟨Z796,(R Z4516 u36 36),Z796,Z796⟩,⟨Z1712,Z5482,Z1712,Z1712⟩,⟨(R Z2722 u21 21),(R Z6733 u80 80),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3661,(R Z7536 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u116 Z1028 116),Z4672,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2112,(R Z5955 u70 70),Z2112,Z2112⟩,⟨(R u121 Z2936 121),(R Z6929 u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3868,(R Z7746 u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u8 8),(R Z7805 u104 104),(R u65 Z23 65)⟩,⟨Z1154,Z4730,Z1154,Z1154⟩,⟨(R Z2193 u44 44),(R (R Z6043 u70 70) u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2974 121),(R Z6954 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z352,Z4200,Z352,Z352⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z4882 u8 8),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2379,(R Z6301 u80 80),Z2379,Z2379⟩,⟨(R Z3262 u128 128),Z7116,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z666,Z4396,Z666,Z666⟩,⟨(R u94 Z1542 94),Z5190,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 Z2582 116),(R (R Z6572 u99 99) u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3509,(R (R Z7426 u80 80) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R Z906 u2 2),(R Z4558 u36 36),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5568 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2795,Z6794,Z2795,Z2795⟩,⟨Z3743,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4028 u8 8),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1197 u85 85),(R Z4776 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2261 108),(R Z6078 u70 70),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3052,(R Z6979 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z497 74),Z4256,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1383 91),Z4910,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2424,(R (R Z6350 u21 21) u85 85),Z2424,Z2424⟩,⟨Z3319,(R (R (R Z7294 u21 21) u80 80) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z728,Z4444,Z728,Z728⟩,⟨(R u27 Z1564 27),Z5325,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2677 116),(R Z6620 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3566,(R (R Z7463 u80 80) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u27 Z954 27),Z4594,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1936 101),(R Z5772 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2834,(R (R Z6848 u99 99) u104 104),Z2834,Z2834⟩,⟨Z3786,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4074,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1232,(R Z4806 u8 8),Z1232,Z1232⟩,⟨(R u37 Z2278 37),(R (R Z6120 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3137 121),(R (R Z7014 u70 70) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4300 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z5086,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2449,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2449,Z2449⟩,⟨Z3375,(R Z7354 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z773 u80 80),Z4482,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1616,Z5457,Z1616,Z1616⟩,⟨(R u116 Z2693 116),(R Z6713 u70 70),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3613,(R (R Z7498 u21 21) u85 85),Z3613,Z3613⟩⟩,⟨⟨(R Z1011 u52 52),Z4650,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z2000 101),(R Z5843 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u116 Z2898 116),(R Z6895 u70 70),(R u116 Z2898 116),(R u116 Z2898 116)⟩,⟨Z3837,(R Z7662 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4146,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1250,(R Z4848 u8 8),Z1250,Z1250⟩,⟨Z2332,(R Z6258 u99 99),Z2332,Z2332⟩,⟨(R u94 Z3202 94),(R Z7072 u80 80),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u74 Z593 74),Z4358,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u94 Z1483 94),(R Z5151 u36 36),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2551,(R Z6460 u99 99),Z2551,Z2551⟩,⟨Z3437,(R Z7401 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z802 u8 8),Z4526,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1755,(R Z5490 u56 56),Z1755,Z1755⟩,⟨(R u101 Z2738 101),Z6745,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3691,(R Z7541 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u116 Z1033 116),Z4692,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5993 u99 99),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2942 121),(R (R (R (R Z6933 u21 21) u70 70) u80 80) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3876,Z7766,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4002 u8 8),(R Z7810 u104 104),(R u65 Z27 65)⟩,⟨(R Z1169 u21 21),(R Z4752 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2222 u99 99),(R Z6047 u70 70),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2979 121),(R (R (R Z6959 u21 21) u70 70) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4214 u36 36),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R Z4886 u8 8),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2388,(R (R Z6313 u80 80) u99 99),Z2388,Z2388⟩,⟨Z3268,Z7134,Z3268,Z3268⟩⟩,⟨⟨Z673,(R Z4406 u56 56),Z673,Z673⟩,⟨(R u94 Z1546 94),Z5214,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2592,(R Z6580 u99 99),Z2592,Z2592⟩,⟨Z3515,(R (R Z7445 u80 80) u104 104),Z3515,Z3515⟩⟩,⟨⟨Z922,(R Z4566 u36 36),Z922,Z922⟩,⟨(R u101 Z1892 101),(R Z5671 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2802,(R (R Z6806 u21 21) u85 85),Z2802,Z2802⟩,⟨Z3750,(R (R Z7595 u21 21) u85 85),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4038 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,(R Z4782 u8 8),Z1201,Z1201⟩,⟨(R u108 Z2265 108),(R Z6090 u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6998 u70 70),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u74 Z504 74),Z4266,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1388 91),(R Z5020 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2430,(R Z6370 u104 104),Z2430,Z2430⟩,⟨Z3331,Z7308,Z3331,Z3331⟩⟩,⟨⟨Z733,Z4452,Z733,Z733⟩,⟨(R u27 Z1571 27),(R Z5381 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2681 116),(R (R Z6625 u104 104) u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3572,(R Z7474 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u91 Z971 91),Z4610,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R Z5782 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2840,(R Z6858 u104 104),Z2840,Z2840⟩,⟨Z3792,(R (R (R Z7622 u21 21) u85 85) u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z185,Z4086,Z185,Z185⟩,⟨Z1236,(R Z4810 u8 8),Z1236,Z1236⟩,⟨(R u37 Z2291 37),(R Z6136 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),(R Z7025 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4310,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z5095,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2462 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3382,(R (R Z7369 u99 99) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z778,(R Z4498 u56 56),Z778,Z778⟩,⟨(R u94 Z1634 94),(R Z5472 u36 36),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2697 116),(R Z6719 u70 70),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3632,Z7506,Z3632,Z3632⟩⟩,⟨⟨(R Z1015 u52 52),(R Z4657 u56 56),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5850,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2918 57),(R Z6918 u70 70),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3854,(R Z7686 u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,⟨Z1254,(R Z4857 u8 8),Z1254,Z1254⟩,⟨Z2342,Z6269,Z2342,Z2342⟩,⟨Z3211,(R (R Z7082 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4366,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u94 Z1529 94),(R Z5161 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2562 u52 52),Z6481,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3451,(R Z7408 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z866 65),Z4534,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1762,Z5496,Z1762,Z1762⟩,⟨Z2760,Z6776,Z2760,Z2760⟩,⟨Z3707,Z7554,Z3707,Z3707⟩⟩,⟨⟨Z1095,Z4704,Z1095,Z1095⟩,⟨(R u74 Z2150 74),(R Z6000 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2946,(R (R (R Z6938 u70 70) u80 80) u104 104),Z2946,Z2946⟩,⟨Z3880,(R (R Z7774 u99 99) u104 104),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3976 u8 8),(R (R Z7786 u99 99) u128 128),(R u1 Z15 1)⟩,⟨(R (R Z1117 u21 21) u30 30),(R Z4716 u56 56),(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u108 Z2157 108),Z6021,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2951 57),(R (R (R Z6945 u70 70) u80 80) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z331,Z4182,Z331,Z331⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4865 u8 8) u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),Z6285,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3237,(R (R (R Z7098 u21 21) u85 85) u99 99),Z3237,Z3237⟩⟩,⟨⟨Z621,Z4376,Z621,Z621⟩,⟨(R u94 Z1534 94),Z5172,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u116 Z2571 116),(R Z6538 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3469,(R (R (R (R Z7415 u21 21) u80 80) u85 85) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z887,Z4544,Z887,Z887⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5506,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6785 u80 80) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3716,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4010 u8 8) u36 36),(R Z7836 u128 128),(R u65 Z32 65)⟩,⟨Z1182,(R Z4761 u8 8),Z1182,Z1182⟩,⟨(R u108 Z2254 108),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z6966 u21 21) u70 70) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4240 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1369 27),(R Z4895 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2406,(R Z6328 u80 80),Z2406,Z2406⟩,⟨Z3277,(R Z7143 u99 99),Z3277,Z3277⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4416,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u94 Z1551 94),Z5221,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R Z2618 u52 52),(R (R Z6600 u99 99) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3540,(R (R Z7452 u80 80) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z933,(R (R Z4576 u36 36) u56 56),Z933,Z933⟩,⟨(R u101 Z1897 101),(R Z5748 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2817,(R (R Z6815 u21 21) u85 85),Z2817,Z2817⟩,⟨Z3763,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4048 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4796 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2270 108),(R Z6096 u70 70),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3110 57),(R (R Z7004 u70 70) u99 99),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u74 Z510 74),Z4280,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1394,Z5072,Z1394,Z1394⟩,⟨Z2435,(R Z6400 u128 128),Z2435,Z2435⟩,⟨Z3341,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z763,Z4464,Z763,Z763⟩,⟨(R u91 Z1586 91),Z5424,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2686 116),Z6664,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3579,(R (R Z7487 u80 80) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R u91 Z982 91),Z4624,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1970 37),Z5799,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2855,(R Z6873 u128 128),Z2855,Z2855⟩,⟨Z3816,Z7649,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z191,(R Z4108 u56 56),Z191,Z191⟩,⟨Z1243,(R Z4825 u8 8),Z1243,Z1243⟩,⟨(R u101 Z2311 101),Z6162,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3180 u30 30),(R Z7034 u70 70),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z560,Z4328,Z560,Z560⟩,⟨(R u91 Z1427 91),Z5101,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),(R (R Z6430 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3401,(R (R Z7376 u104 104) u128 128),Z3401,Z3401⟩⟩,⟨⟨Z787,Z4508,Z787,Z787⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5479,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2708 37),(R Z6728 u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3644,(R (R Z7531 u99 99) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u116 Z1025 116),Z4666,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u57 Z2076 57),Z5930,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2931 121),(R (R Z6924 u70 70) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3862,(R (R Z7740 u99 99) u128 128),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3986 u8 8),(R (R Z7795 u99 99) u128 128),(R u65 Z20 65)⟩,⟨(R u94 Z1139 94),Z4724,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u74 Z2162 74),(R Z6040 u70 70),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2955 57),(R (R Z6950 u70 70) u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z348,Z4192,Z348,Z348⟩,⟨Z1307,(R Z4873 u8 8),Z1307,Z1307⟩,⟨Z2376,(R (R (R Z6298 u21 21) u80 80) u85 85),Z2376,Z2376⟩,⟨(R Z3258 u128 128),(R (R (R Z7106 u21 21) u85 85) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z642,(R Z4384 u36 36),Z642,Z642⟩,⟨(R u94 Z1539 94),(R Z5187 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2579 116),Z6564,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3491,(R (R (R Z7421 u21 21) u80 80) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z898,Z4552,Z898,Z898⟩,⟨(R u37 Z1879 37),(R Z5550 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2791,(R Z6791 u80 80),Z2791,Z2791⟩,⟨Z3722,(R (R Z7575 u21 21) u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4022 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1194,(R Z4769 u8 8),Z1194,Z1194⟩,⟨(R u108 Z2258 108),(R (R Z6066 u70 70) u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6972 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4250,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),(R Z4901 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,(R Z6343 u80 80),Z2415,Z2415⟩,⟨(R Z3288 u56 56),Z7160,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z724,Z4428,Z724,Z724⟩,⟨(R u27 Z1558 27),Z5318,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2646 u99 99),(R Z6617 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3550,(R (R Z7458 u80 80) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u27 Z938 27),(R Z4584 u36 36),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1902 101),(R Z5760 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2827 u56 56),Z6823,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3780,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4062,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1229,(R (R Z4803 u8 8) u36 36),Z1229,Z1229⟩,⟨(R u108 Z2274 108),(R Z6109 u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3124 57),(R (R Z7010 u70 70) u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4294,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z5081,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2443,(R (R Z6410 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3359,(R Z7334 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z770,Z4472,Z770,Z770⟩,⟨(R u91 Z1597 91),Z5451,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2690 116),(R Z6670 u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3594,(R (R (R Z7492 u21 21) u85 85) u99 99),Z3594,Z3594⟩⟩,⟨⟨Z995,Z4642,Z995,Z995⟩,⟨(R u37 Z1974 37),(R Z5819 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u116 Z2886 116),(R Z6887 u70 70),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3830,(R Z7657 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4120,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1247,(R (R Z4845 u8 8) u56 56),Z1247,Z1247⟩,⟨(R u101 Z2320 101),(R (R Z6242 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u94 Z3193 94),Z7065,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4348,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5136,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2537,(R (R (R Z6446 u21 21) u85 85) u128 128),Z2537,Z2537⟩,⟨Z3433,(R Z7387 u128 128),Z3433,Z3433⟩⟩,⟨⟨(R Z799 u8 8),Z4518,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5485,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z6735 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3663,(R Z7537 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u116 Z1030 116),(R Z4678 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2117,(R Z5956 u70 70),Z2117,Z2117⟩,⟨(R u121 Z2939 121),(R Z6930 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3873,Z7756,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3994 u8 8),(R Z7806 u104 104),(R u65 Z24 65)⟩,⟨Z1158,Z4732,Z1158,Z1158⟩,⟨(R Z2194 u44 44),(R (R Z6044 u70 70) u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2976 121),(R Z6956 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z385,Z4204,Z385,Z385⟩,⟨(R Z1331 u10 10),(R Z4883 u8 8),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2380,(R Z6309 u80 80),Z2380,Z2380⟩,⟨Z3263,(R Z7128 u99 99),Z3263,Z3263⟩⟩,⟨⟨Z669,Z4400,Z669,Z669⟩,⟨(R u94 Z1543 94),Z5192,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u116 Z2583 116),(R Z6577 u99 99),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3510,(R Z7428 u80 80),Z3510,Z3510⟩⟩,⟨⟨(R Z908 u2 2),(R Z4560 u36 36),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u101 Z1889 101),Z5570,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,Z6796,Z2797,Z2797⟩,⟨Z3746,(R (R Z7591 u21 21) u85 85),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4032 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1198 u85 85),(R Z4777 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2262 108),(R Z6080 u70 70),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z6980 u70 70),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u74 Z498 74),Z4258,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1384 91),Z4914,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,Z6362,Z2427,Z2427⟩,⟨Z3321,(R Z7297 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z729,Z4446,Z729,Z729⟩,⟨(R u27 Z1565 27),Z5326,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2678 116),(R Z6621 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3568,(R (R Z7465 u80 80) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u91 Z964 91),Z4598,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1937 101),(R Z5773 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2836,(R Z6853 u99 99),Z2836,Z2836⟩,⟨Z3787,(R (R Z7618 u21 21) u85 85),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z4078,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1233,(R Z4807 u8 8),Z1233,Z1233⟩,⟨(R u37 Z2281 37),Z6130,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3138 121),(R (R (R Z7015 u70 70) u104 104) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4304,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1402 27),Z5087,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2450,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2450,Z2450⟩,⟨Z3376,Z7356,Z3376,Z3376⟩⟩,⟨⟨(R Z774 u80 80),Z4486,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1625,(R Z5460 u56 56),Z1625,Z1625⟩,⟨(R u116 Z2694 116),(R Z6715 u70 70),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3615,(R (R Z7499 u21 21) u85 85),Z3615,Z3615⟩⟩,⟨⟨(R Z1012 u52 52),Z4652,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5847 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6898 u70 70),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,⟨Z3839,(R Z7664 u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z4148,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1251,(R Z4852 u8 8),Z1251,Z1251⟩,⟨Z2335,(R Z6260 u99 99),Z2335,Z2335⟩,⟨(R u94 Z3203 94),(R (R Z7073 u80 80) u99 99),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4360,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1499 u85 85),(R (R Z5153 u36 36) u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2558,(R Z6464 u104 104),Z2558,Z2558⟩,⟨Z3439,(R (R Z7402 u80 80) u99 99),Z3439,Z3439⟩⟩,⟨⟨(R Z803 u8 8),Z4528,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1759,Z5491,Z1759,Z1759⟩,⟨(R u101 Z2740 101),(R (R Z6766 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3692,(R Z7543 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u116 Z1034 116),(R Z4694 u56 56),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z2144 108),(R Z5994 u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2943 121),(R (R Z6934 u70 70) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3877,(R (R Z7770 u99 99) u104 104),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4004 u8 8),(R (R Z7811 u104 104) u128 128),(R u65 Z28 65)⟩,⟨(R Z1170 u21 21),(R Z4753 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2250 108),(R Z6048 u70 70),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2980 121),(R (R (R Z6961 u21 21) u70 70) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z4218,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨(R u94 Z1351 94),(R Z4887 u8 8),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2389,(R (R Z6314 u80 80) u99 99),Z2389,Z2389⟩,⟨Z3270,Z7135,Z3270,Z3270⟩⟩,⟨⟨Z675,(R Z4408 u56 56),Z675,Z675⟩,⟨(R u94 Z1547 94),Z5215,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2594,(R Z6582 u99 99),Z2594,Z2594⟩,⟨Z3530,(R Z7447 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z924,(R Z4568 u36 36),Z924,Z924⟩,⟨(R u101 Z1893 101),(R Z5689 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2803,(R (R Z6808 u21 21) u85 85),Z2803,Z2803⟩,⟨Z3752,(R (R (R Z7596 u21 21) u85 85) u128 128),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4040 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1202,(R Z4783 u8 8),Z1202,Z1202⟩,⟨(R u108 Z2266 108),(R Z6092 u70 70),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z6999 u70 70),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u74 Z506 74),Z4268,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1389 91),(R Z5038 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2431,(R Z6371 u104 104),Z2431,Z2431⟩,⟨Z3333,(R Z7311 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z739,(R Z4454 u56 56),Z739,Z739⟩,⟨(R u27 Z1572 27),Z5383,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2682 116),(R (R Z6628 u104 104) u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3574,(R Z7476 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u91 Z973 91),Z4612,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1960 37),(R (R Z5785 u36 36) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2841,(R Z6860 u104 104),Z2841,Z2841⟩,⟨Z3805,(R (R Z7625 u21 21) u85 85),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z186,Z4090,Z186,Z186⟩,⟨Z1237,(R Z4811 u8 8),Z1237,Z1237⟩,⟨Z2299,(R Z6137 u104 104),Z2299,Z2299⟩,⟨Z3155,(R (R Z7026 u70 70) u128 128),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z554 91),Z4312,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z5096,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R Z6425 u21 21) u85 85),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨Z3384,(R Z7371 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z780,(R Z4500 u56 56),Z780,Z780⟩,⟨(R u94 Z1643 94),Z5473,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u116 Z2698 116),(R Z6721 u70 70),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3633,Z7509,Z3633,Z3633⟩⟩,⟨⟨Z1018,(R Z4658 u56 56),Z1018,Z1018⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5869 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2924 57),(R (R (R Z6919 u21 21) u70 70) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3858,(R (R Z7733 u99 99) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4162,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4858 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2345,Z6270,Z2345,Z2345⟩,⟨Z3215,Z7083,Z3215,Z3215⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4368,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u94 Z1530 94),Z5163,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2563 u52 52),Z6483,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3456,(R (R Z7410 u80 80) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z872 65),Z4536,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1763,Z5497,Z1763,Z1763⟩,⟨Z2771,(R Z6779 u80 80),Z2771,Z2771⟩,⟨Z3708,(R Z7556 u128 128),Z3708,Z3708⟩⟩,⟨⟨Z1107,Z4708,Z1107,Z1107⟩,⟨(R u74 Z2152 74),Z6006,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2947 57),(R (R Z6940 u70 70) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3881,(R (R (R Z7775 u99 99) u104 104) u128 128),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3980 u8 8),(R Z7789 u99 99),(R u1 Z16 1)⟩,⟨(R u94 Z1132 94),(R Z4718 u56 56),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6030 u70 70),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z6946 u21 21) u70 70) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z334,Z4184,Z334,Z334⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4866 u8 8) u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2367,(R Z6294 u80 80),Z2367,Z2367⟩,⟨Z3251,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z631,Z4378,Z631,Z631⟩,⟨(R u94 Z1535 94),(R Z5174 u56 56),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2573,Z6546,Z2573,Z2573⟩,⟨Z3470,(R (R (R Z7417 u21 21) u80 80) u85 85),Z3470,Z3470⟩⟩,⟨⟨Z890,Z4546,Z890,Z890⟩,⟨(R u108 Z1859 108),Z5507,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2780,(R Z6787 u80 80),Z2780,Z2780⟩,⟨Z3718,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4012 u8 8) u36 36),(R Z7841 u128 128),(R u65 Z33 65)⟩,⟨Z1183,(R Z4762 u8 8),Z1183,Z1183⟩,⟨(R u108 Z2255 108),(R Z6056 u70 70),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6968 u21 21) u70 70) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4244,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1377 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2409,(R Z6337 u80 80),Z2409,Z2409⟩,⟨Z3280,(R (R Z7144 u99 99) u128 128),Z3280,Z3280⟩⟩,⟨⟨(R u74 Z704 74),Z4420,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u94 Z1552 94),(R Z5276 u36 36),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u116 Z2621 116),(R Z6605 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3543,(R (R (R Z7453 u80 80) u99 99) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z934,(R Z4578 u36 36),Z934,Z934⟩,⟨(R u101 Z1898 101),(R Z5749 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2819,(R (R (R Z6817 u21 21) u85 85) u128 128),Z2819,Z2819⟩,⟨Z3775,(R (R (R Z7603 u21 21) u85 85) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4799 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2271 108),(R (R Z6098 u70 70) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3111 57),(R (R Z7006 u70 70) u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4286,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1395 27),Z5073,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2437,(R (R Z6401 u21 21) u85 85),Z2437,Z2437⟩,⟨Z3351,(R (R Z7326 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z764,Z4466,Z764,Z764⟩,⟨(R u91 Z1591 91),Z5445,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2687 116),Z6665,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3589,(R (R Z7488 u80 80) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z985,(R Z4634 u56 56),Z985,Z985⟩,⟨(R u37 Z1971 37),Z5805,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2856,(R Z6882 u128 128),Z2856,Z2856⟩,⟨Z3817,(R (R Z7652 u99 99) u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z192,Z4112,Z192,Z192⟩,⟨Z1244,(R Z4826 u8 8),Z1244,Z1244⟩,⟨(R u101 Z2313 101),(R Z6233 u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3181 u30 30),(R (R Z7035 u70 70) u128 128),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z565,(R Z4332 u36 36),Z565,Z565⟩,⟨(R u91 Z1428 91),(R Z5105 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2519 121),(R (R Z6438 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3408,Z7383,Z3408,Z3408⟩⟩,⟨⟨Z789,Z4512,Z789,Z789⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5480,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2712 37),(R Z6729 u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3645,(R Z7533 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z1026,Z4668,Z1026,Z1026⟩,⟨(R u121 Z2102 121),(R Z5953 u70 70),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),(R Z6926 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3863,(R Z7742 u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3988 u8 8),(R (R Z7796 u99 99) u128 128),(R u65 Z21 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4726,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u74 Z2163 74),(R (R Z6041 u70 70) u80 80),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2956 57),(R (R Z6951 u70 70) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z349,Z4196,Z349,Z349⟩,⟨(R (R Z1328 u10 10) u30 30),(R Z4874 u8 8),(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨Z2377,(R (R (R Z6299 u21 21) u80 80) u85 85),Z2377,Z2377⟩,⟨(R Z3259 u128 128),Z7112,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z643,Z4392,Z643,Z643⟩,⟨(R u94 Z1540 94),(R Z5188 u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2580 116),(R Z6566 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3495,(R (R (R (R Z7422 u21 21) u80 80) u85 85) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z901,(R Z4554 u36 36),Z901,Z901⟩,⟨(R u37 Z1880 37),Z5552,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2792,(R (R Z6792 u80 80) u128 128),Z2792,Z2792⟩,⟨Z3724,(R (R (R Z7577 u21 21) u85 85) u128 128),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4024 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u85 85),(R Z4771 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2259 108),(R (R Z6068 u70 70) u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6973 u70 70) u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4252,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),(R Z4902 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2416,(R (R Z6348 u80 80) u128 128),Z2416,Z2416⟩,⟨(R Z3289 u56 56),Z7170,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z725,(R Z4432 u36 36),Z725,Z725⟩,⟨(R u27 Z1559 27),Z5320,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2674 116),(R Z6618 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3563,(R (R (R Z7460 u80 80) u99 99) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u27 Z941 27),(R Z4586 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1903 101),(R Z5767 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2829 u56 56),Z6826,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3783,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z141,Z4066,Z141,Z141⟩,⟨Z1230,(R Z4804 u8 8),Z1230,Z1230⟩,⟨(R u108 Z2275 108),(R (R Z6117 u21 21) u85 85),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3132 121),(R (R Z7011 u70 70) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4296,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1399 27),(R Z5084 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2444,(R (R Z6412 u21 21) u85 85),Z2444,Z2444⟩,⟨Z3372,(R Z7335 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z771 u80 80),(R Z4476 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1598 91),Z5452,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2691 116),(R Z6672 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3595,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z1001,Z4644,Z1001,Z1001⟩,⟨(R u101 Z1998 101),Z5829,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2889,(R (R (R Z6888 u21 21) u70 70) u85 85),Z2889,Z2889⟩,⟨Z3833,(R Z7658 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4124,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1248,(R Z4846 u8 8),Z1248,Z1248⟩,⟨(R u101 Z2322 101),Z6254,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u94 Z3194 94),(R Z7068 u80 80),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4354 u56 56),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1470 u30 30),Z5137,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,(R (R (R Z6448 u21 21) u85 85) u128 128),Z2541,Z2541⟩,⟨Z3434,(R (R (R Z7398 u21 21) u80 80) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z800,Z4520,Z800,Z800⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5487,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u101 Z2732 101),Z6736,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3689,(R (R Z7538 u99 99) u128 128),Z3689,Z3689⟩⟩,⟨⟨(R u116 Z1031 116),Z4684,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2122,Z5966,Z2122,Z2122⟩,⟨(R u121 Z2940 121),(R (R Z6931 u70 70) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3874,Z7757,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3996 u8 8),(R (R Z7807 u104 104) u128 128),(R u65 Z25 65)⟩,⟨Z1167,(R Z4736 u8 8),Z1167,Z1167⟩,⟨(R u108 Z2197 108),(R Z6045 u70 70),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2977 121),(R Z6957 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4206,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R (R Z1332 u10 10) u30 30),(R Z4884 u8 8),(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨Z2381,(R Z6311 u80 80),Z2381,Z2381⟩,⟨Z3265,(R Z7129 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z670,Z4402,Z670,Z670⟩,⟨(R u94 Z1544 94),Z5193,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2584,(R Z6578 u99 99),Z2584,Z2584⟩,⟨Z3512,(R Z7431 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R Z909 u2 2),(R Z4562 u36 36),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u101 Z1890 101),Z5587,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,(R Z6798 u104 104),Z2800,Z2800⟩,⟨Z3747,(R (R Z7592 u21 21) u85 85),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4034 u8 8) u56 56),Z88,Z88⟩,⟨Z1199,(R (R Z4780 u8 8) u56 56),Z1199,Z1199⟩,⟨(R u108 Z2263 108),(R Z6081 u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3074 u52 52),(R Z6995 u70 70),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u74 Z499 74),Z4260,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1385 91),Z4988,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2428,Z6364,Z2428,Z2428⟩,⟨Z3322,(R Z7304 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z731,Z4448,Z731,Z731⟩,⟨(R u27 Z1566 27),(R Z5353 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2679 116),(R Z6622 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3569,(R (R Z7466 u80 80) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u91 Z967 91),(R Z4606 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),(R Z5777 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2837,(R Z6854 u99 99),Z2837,Z2837⟩,⟨Z3789,(R (R Z7620 u21 21) u85 85),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z172,Z4080,Z172,Z172⟩,⟨Z1234,(R Z4808 u8 8),Z1234,Z1234⟩,⟨(R u37 Z2284 37),(R Z6133 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3142 121),(R Z7022 u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4306,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1403 27),Z5090,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2451,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2451,Z2451⟩,⟨Z3378,(R (R Z7362 u99 99) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z775 u80 80),Z4488,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1626,(R Z5466 u36 36),Z1626,Z1626⟩,⟨(R u116 Z2695 116),(R Z6717 u70 70),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3616,(R Z7503 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R Z1013 u52 52),Z4654,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5848 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2916 57),(R Z6899 u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3840,(R Z7665 u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z4154,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1252,(R (R Z4855 u8 8) u56 56),Z1252,Z1252⟩,⟨Z2336,(R Z6261 u104 104),Z2336,Z2336⟩,⟨(R u94 Z3204 94),(R (R Z7074 u80 80) u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u108 Z600 108),Z4362,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1527 94),(R Z5156 u36 36),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2560,Z6469,Z2560,Z2560⟩,⟨Z3441,(R (R Z7403 u80 80) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z830,Z4530,Z830,Z830⟩,⟨Z1760,Z5492,Z1760,Z1760⟩,⟨Z2753,Z6767,Z2753,Z2753⟩,⟨Z3694,(R Z7544 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u116 Z1035 116),Z4700,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z2145 108),(R Z5997 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2944 121),(R (R Z6936 u70 70) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3878,(R (R Z7771 u99 99) u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4006 u8 8),(R Z7815 u104 104),(R u65 Z29 65)⟩,⟨Z1173,(R Z4756 u8 8),Z1173,Z1173⟩,⟨(R u108 Z2251 108),(R (R (R Z6049 u21 21) u70 70) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2981 121),(R (R (R (R Z6962 u21 21) u70 70) u85 85) u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z4222,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z4888 u8 8),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2392,(R (R Z6316 u80 80) u99 99),Z2392,Z2392⟩,⟨Z3271,(R Z7139 u99 99),Z3271,Z3271⟩⟩,⟨⟨Z680,Z4410,Z680,Z680⟩,⟨(R u94 Z1548 94),(R Z5218 u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2606,(R Z6590 u99 99),Z2606,Z2606⟩,⟨Z3536,(R Z7448 u80 80),Z3536,Z3536⟩⟩,⟨⟨Z930,(R Z4572 u36 36),Z930,Z930⟩,⟨(R u101 Z1894 101),(R Z5710 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2804,Z2804⟩,⟨Z3754,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4042 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,(R Z4784 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2267 108),(R Z6093 u70 70),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7000 u70 70) u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u74 Z507 74),Z4270,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1390 91),Z5065,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2432,(R Z6372 u104 104),Z2432,Z2432⟩,⟨Z3335,(R Z7312 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z747,(R Z4456 u56 56),Z747,Z747⟩,⟨(R u91 Z1580 91),Z5388,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2683 116),Z6654,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3575,(R Z7477 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u91 Z977 91),Z4614,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1961 37),(R Z5788 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2850,(R Z6861 u104 104),Z2850,Z2850⟩,⟨Z3811,(R Z7643 u99 99),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z188,Z4094,Z188,Z188⟩,⟨Z1239,(R Z4812 u8 8),Z1239,Z1239⟩,⟨(R u101 Z2304 101),Z6146,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3158,(R Z7028 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z555 91),Z4316,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),(R Z5098 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2488,(R (R Z6426 u21 21) u85 85),Z2488,Z2488⟩,⟨Z3385,(R Z7372 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z781,Z4502,Z781,Z781⟩,⟨(R (R Z1657 u80 80) u128 128),Z5474,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2699 116),(R (R Z6723 u70 70) u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3635,(R Z7522 u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u116 Z1019 116),(R Z4660 u56 56),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u57 Z2067 57),(R Z5870 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2926 57),(R Z6920 u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3859,(R Z7735 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4164,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4859 u8 8) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2348,Z6272,Z2348,Z2348⟩,⟨Z3219,(R Z7086 u99 99),Z3219,Z3219⟩⟩,⟨⟨(R u108 Z611 108),Z4370,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1531 94),Z5165,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R Z2565 u52 52),Z6488,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3460,(R (R (R Z7411 u21 21) u80 80) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R Z878 u85 85),(R Z4538 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1787 u36 36),(R Z5503 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z6780 u21 21) u80 80) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3710,Z7564,Z3710,Z3710⟩⟩,⟨⟨Z1108,(R Z4710 u56 56),Z1108,Z1108⟩,⟨(R u108 Z2154 108),Z6010,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2948 57),(R (R Z6941 u70 70) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3882,(R Z7782 u99 99),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28060 ok28060)
