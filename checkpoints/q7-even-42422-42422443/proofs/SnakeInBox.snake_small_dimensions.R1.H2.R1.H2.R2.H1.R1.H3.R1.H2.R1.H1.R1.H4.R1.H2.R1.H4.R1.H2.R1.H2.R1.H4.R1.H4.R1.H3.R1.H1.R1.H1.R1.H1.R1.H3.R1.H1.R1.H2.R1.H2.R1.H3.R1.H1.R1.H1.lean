import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s24475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116998270033264704) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 1071933685114978316) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120885273) (lf 84671925010446) (lf 8120885273) (lf 8120885273)) (lf 2023655)) (node (node (lf 783713206178758790) (lf 102266661453876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098981675319574692) (lf 1112511165563125808) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12913288357932668993566) (lf 108862657576996) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 2105473)) (node (node (lf 103914654638235) (lf 900822190524940316) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084401006900703232156) (lf 15838576648) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1099008067021611234) (lf 8707755000186771390490) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3227941)) (node (node (lf 1008911880453062808) (lf 1135017069743407162) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1646790) (lf 5903597691702104670220) (lf 1646790) (lf 1646790)) (node (lf 69826438291503) (lf 8560181059691454447664) (lf 69826438291503) (lf 69826438291503)) (lf 3244381))) (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (node (lf 3288719375) (lf 1153057303823384590) (lf 3288719375) (lf 3288719375)) (node (lf 104576584825608357357961242) (lf 8707556835206096961550) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599019)) (node (node (lf 14429642899) (lf 136352327729216) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 135805256138832) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843297) (lf 108864268189756) (lf 1843297) (lf 1843297)) (lf 141304358969537)) (node (node (lf 18144022454287) (lf 900818892795314216) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575583) (lf 999887084514967560) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 7305703374689027883040) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178801)) (node (node (lf 99517413531813) (lf 9150593984532266614870) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925259) (lf 140746884644876) (lf 1925259) (lf 1925259)) (node (lf 16040960177) (lf 8781641074365243818044) (lf 16040960177) (lf 16040960177)) (lf 3244397))) (node (node (node (lf 1543577607) (lf 117658348077086) (lf 1543577607) (lf 1543577607)) (node (lf 1071953480082833550) (lf 2023504) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68725987057693) (lf 8781496933888400261134) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768221)) (node (node (lf 50031738707987) (lf 139653010145376) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416524441) (lf 693631310173929480) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313249) (lf 15838576720) (lf 70925010313249) (lf 70925010313249)) (lf 3326211)) (node (node (lf 122606218076303) (lf 1008905284121002036) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788228421268019740704) (lf 1044931877552914440) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9150634525732254580904) (lf 8707863089876363362336) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408193)) (node (node (lf 11342766215) (lf 120954265763848) (lf 11342766215) (lf 11342766215)) (node (lf 22549364817) (lf 8560027917512914272268) (lf 22549364817) (lf 22549364817)) (node (lf 2007251) (lf 9445777909713082318918) (lf 2007251) (lf 2007251)) (lf 3424633))) (node (node (node (lf 1269899) (lf 12886310976) (lf 1269899) (lf 1269899)) (node (lf 483379) (lf 792721503333777440) (lf 483379) (lf 483379)) (node (lf 8265136760400524181660) (lf 129752707727386) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872510601273245884)) (node (node (lf 8043618172539944263818) (lf 7896161310237346398232) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 846754799297871880) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 720660608143589402) (lf 15504007331) (lf 15504007331)) (lf 3244303)) (node (node (lf 10625756967207516225560) (lf 1026943871886327904) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9445602264933327044768) (lf 999920069864292360) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 200118431989860) (lf 999889283538616356) (lf 200118431989860) (lf 200118431989860)) (lf 3195211)) (node (node (lf 97318121824421) (lf 806241099718197260) (lf 97318121824421) (lf 97318121824421)) (node (lf 958549) (lf 990868890010124300) (lf 958549) (lf 958549)) (node (lf 7852564565) (lf 8707863122861712195676) (lf 7852564565) (lf 7852564565)) (lf 11275427880)))) (node (node (node (node (lf 286727) (lf 1144050654123114616) (lf 286727) (lf 286727)) (node (lf 130304007577741) (lf 806232303759261710) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120967193) (lf 103363622961166) (lf 8120967193) (lf 8120967193)) (lf 113643749955258445950943288)) (node (node (lf 7600842271574514024582) (lf 125356405981236) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515687) (lf 1071955129416925232) (lf 1515687) (lf 1515687)) (node (lf 140202833862863) (lf 127554355527716) (lf 140202833862863) (lf 140202833862863)) (lf 70927023808609)) (node (node (lf 121508719730843) (lf 9371810766343270563868) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298010295745849426076) (lf 792718200033984520) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008066820260004) (lf 8191345245313766752282) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408169)) (node (node (lf 811043) (lf 1135023667752697940) (lf 811043) (lf 811043)) (node (lf 876635) (lf 84671790792716) (lf 876635) (lf 876635)) (node (lf 1648386740300070958) (lf 999895880608383024) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3277151))) (node (node (node (lf 7158066364012550996100) (lf 11544002588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243471) (lf 10737836064) (lf 4228243471) (lf 4228243471)) (node (lf 14832853147) (lf 8560009904213916385294) (lf 14832853147) (lf 14832853147)) (lf 17114816731)) (node (node (lf 18143619768329) (lf 14362935382) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639541) (lf 140754065293392) (lf 8120639541) (lf 8120639541)) (node (lf 53332690051105) (lf 127555966140476) (lf 53332690051105) (lf 53332690051105)) (lf 17249050873)) (node (node (lf 52228882882575) (lf 8265006128515753967656) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 792723697592205320) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 8781442900588476366880) (lf 1908841) (lf 1908841)) (lf 3326257)) (node (node (lf 125906229502117) (lf 98415820259336) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906480269) (lf 8117261023746805940236) (lf 15906480269) (lf 15906480269)) (node (lf 17248919785) (lf 1062958370958999622) (lf 17248919785) (lf 17248919785)) (lf 3162479))) (node (node (node (lf 10134610055) (lf 95668786282536) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 15570722920) (lf 1450033) (lf 1450033)) (node (lf 12839492374438441861148) (lf 8191345238716696985614) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653533)) (node (node (lf 10404369013426366930962) (lf 139654620758136) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228358203) (lf 891789696731021320) (lf 4228358203) (lf 4228358203)) (node (lf 70925010214945) (lf 127558113624156) (lf 70925010214945) (lf 70925010214945)) (lf 3211529)) (node (node (lf 7010483411371519295630) (lf 1135009372222488634) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557171361) (lf 1044938474622779400) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449960547) (lf 8781713116566119088160) (lf 7449960547) (lf 7449960547)) (lf 3178821)) (node (node (lf 11745419399) (lf 129754385448968) (lf 11745419399) (lf 11745419399)) (node (lf 6107603027) (lf 7305703363693911605260) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 1062970465587003472) (lf 2056403) (lf 2056403)) (lf 3391869))) (node (node (node (lf 17985404941) (lf 15302230116) (lf 17985404941) (lf 17985404941)) (node (lf 1532083) (lf 1044933530578911264) (lf 1532083) (lf 1532083)) (node (lf 9298167940976408625308) (lf 96767761055776) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 115457138711704186634616894)) (node (node (lf 18143888236557) (lf 9150548914451132366872) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977629) (lf 1071934784021839880) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930162520101) (lf 738675006653104154) (lf 59930162520101) (lf 59930162520101)) (lf 3162395)) (node (node (lf 123705863954589) (lf 1035953270164340836) (lf 123705863954589) (lf 123705863954589)) (node (lf 1859779) (lf 1153042459476590600) (lf 1859779) (lf 1859779)) (node (lf 15906726117) (lf 8191345250811324891172) (lf 15906726117) (lf 15906726117)) (lf 3342667)) (node (node (lf 128105521160357) (lf 1112497969007476748) (lf 128105521160357) (lf 128105521160357)) (node (lf 1761367) (lf 1071933684510752780) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 8707908159957497610334) (lf 16712114357) (lf 16712114357)) (lf 12080734260)))) (node (node (node (node (lf 1138821) (lf 92369177608216) (lf 1138821) (lf 1138821)) (node (lf 130304812884109) (lf 846775145766289422) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376104027) (lf 122055320911886) (lf 6376104027) (lf 6376104027)) (lf 1153058410315186360)) (node (node (lf 945853788618670227) (lf 13423296570) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466535) (lf 135802974240838) (lf 1466535) (lf 1466535)) (node (lf 140202699612319) (lf 108863462883376) (lf 140202699612319) (lf 140202699612319)) (lf 70926889590849)) (node (node (lf 121508719730829) (lf 9371954881531346681884) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592287) (lf 990876586591076360) (lf 4362592287) (lf 4362592287)) (node (lf 108203214782563847118798886) (lf 8781695098869074690074) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195179)) (node (node (lf 55528088969251) (lf 1117018065336205412) (lf 55528088969251) (lf 55528088969251)) (node (lf 1794253) (lf 103363488743436) (lf 1794253) (lf 1794253)) (node (lf 17114718439) (lf 8191345257408394657840) (lf 17114718439) (lf 17114718439)) (lf 3457381))) (node (node (node (lf 73733) (lf 105563585773596) (lf 73733) (lf 73733)) (node (lf 91277957943850287122137102) (lf 11811577904) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569883) (lf 8707601871202370748430) (lf 14698569883) (lf 14698569883)) (lf 9372081034554964132026)) (node (node (lf 3825410057) (lf 16644636792) (lf 3825410057) (lf 3825410057)) (node (lf 8120639529) (lf 1112511168515915868) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 13288210502) (lf 70925010329681) (lf 70925010329681)) (lf 17249018081)) (node (node (lf 105014166282395) (lf 1117002670025932840) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 999889283538255880) (lf 1581121) (lf 1581121)) (node (lf 66527500738601) (lf 9445624766435030515744) (lf 66527500738601) (lf 66527500738601)) (lf 3506485)) (node (node (lf 8412526037914533249156) (lf 98416625664008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893165199) (lf 6936696424625011425292) (lf 13893165199) (lf 13893165199)) (node (lf 140753462198504) (lf 8560280150977884684358) (lf 140753462198504) (lf 140753462198504)) (lf 3342703))) (node (node (node (lf 13356032135) (lf 13423149096) (lf 13356032135) (lf 13356032135)) (node (lf 167130062790696) (lf 806234503587856410) (lf 167130062790696) (lf 167130062790696)) (node (lf 139103322218715) (lf 8781713106670514438158) (lf 139103322218715) (lf 139103322218715)) (lf 139104664527037)) (node (node (lf 120407194837147) (lf 837764098891923480) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221082) (lf 1044912086343319560) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345474209) (lf 127558247841886) (lf 141302345474209) (lf 141302345474209)) (lf 3178765)) (node (node (lf 8191210140627843072142) (lf 1135012670757371968) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115288670369) (lf 1062958370958917640) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 792723699739787300) (lf 15906726115) (lf 15906726115)) (lf 3293509)) (node (node (lf 22542605918217) (lf 12013633548) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 8560136003903971360780) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1062971565098647632) (lf 1728691) (lf 1728691)) (lf 3383707))) (node (node (node (lf 918828891447050372) (lf 102266258800686) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 806241101328810020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701855) (lf 120957017227296) (lf 69825498701855) (lf 69825498701855)) (lf 141304358756543)) (node (node (lf 51129237069837) (lf 7822176177757792567324) (lf 51129237069837) (lf 51129237069837)) (node (lf 11658630518499585720348) (lf 11006148616) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852630117) (lf 9445471640749164757018) (lf 7852630117) (lf 7852630117)) (lf 3326235)) (node (node (lf 106113677893785) (lf 1144052855360962684) (lf 106113677893785) (lf 106113677893785)) (node (lf 178127595274244) (lf 1153043558988234760) (lf 178127595274244) (lf 178127595274244)) (node (lf 15906676941) (lf 8707863092075386617892) (lf 15906676941) (lf 15906676941)) (lf 3260753)) (node (node (lf 1044936280432255142) (lf 990868891822161932) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1108007568553951382) (lf 8707854071681992327180) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443416757) (lf 12886040640)))) (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (node (lf 1062952877965025420) (lf 1044933529370951694) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376087635) (lf 140747018862606) (lf 6376087635) (lf 6376087635)) (lf 8523833435)) (node (node (lf 10671562903) (lf 138550948364346) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 1153057307581481030) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161194654) (lf 127555160834096) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 14167680482238421270592)) (node (node (lf 8117414157133615939724) (lf 109962706878504) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 1153006175592333320) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777063) (lf 738678305187987488) (lf 131407277777063) (lf 131407277777063)) (lf 3326251)) (node (node (lf 10773348927598900822020) (lf 9150548947436481200212) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1925327) (lf 122055186694156) (lf 1925327) (lf 1925327)) (node (lf 131407411994799) (lf 8707908134668730171440) (lf 131407411994799) (lf 131407411994799)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 13289021510) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555816989) (lf 8560081961807954444302) (lf 53332555816989) (lf 53332555816989)) (lf 70926889361469)) (node (node (lf 12349341849) (lf 123159664394326) (lf 12349341849) (lf 12349341849)) (node (lf 16711622837) (lf 1153049059969204328) (lf 16711622837) (lf 16711622837)) (node (lf 8657838173) (lf 130855172161606) (lf 8657838173) (lf 8657838173)) (lf 3195139)) (node (node (lf 122606352326799) (lf 9298167911833444024360) (lf 122606352326799) (lf 122606352326799)) (node (lf 70922862567457) (lf 891809487940616200) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608430249) (lf 1071944679627030560) (lf 128108608430249) (lf 128108608430249)) (lf 3424567)) (node (node (lf 6912548903) (lf 103366105989128) (lf 6912548903) (lf 6912548903)) (node (lf 1071978770998018190) (lf 8560009903114404757516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753327947952) (lf 8560289158177139441734) (lf 140753327947952) (lf 140753327947952)) (lf 3506547))) (node (node (node (lf 1188972293469052934) (lf 138549740404776) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751766697) (lf 84670381948954) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890863261) (lf 103364428267546) (lf 123709890863261) (lf 123709890863261)) (lf 9445872513900345131196)) (node (node (lf 120407194820755) (lf 9371810764144247308312) (lf 120407194820755) (lf 120407194820755)) (node (lf 1126004372998078618) (lf 9529573384) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589652128) (lf 140753058660456) (lf 140752589652128) (lf 140752589652128)) (lf 3293453)) (node (node (lf 53330676293661) (lf 126457260376166) (lf 53330676293661) (lf 53330676293661)) (node (lf 7121298999747529801888) (lf 127550328799240) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1126030764565946594) (lf 8117459195324550135844) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3227975)) (node (node (lf 57727112224777) (lf 720652914179440652) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 8560181039900245147660) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 1153049056546455632) (lf 8121131109) (lf 8121131109)) (lf 3277185))) (node (node (node (lf 148436083138566) (lf 123156980039726) (lf 148436083138566) (lf 148436083138566)) (node (lf 134702859460773) (lf 1153019921904435236) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825364418591) (lf 130852622024736) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099734106302)) (node (node (lf 51131384602653) (lf 837764099160358940) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472885) (lf 655368) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497681061) (lf 8781442897289941483546) (lf 130307497681061) (lf 130307497681061)) (lf 3244321)) (node (node (lf 864779649745649816) (lf 1135017069340753972) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8486466157489772093634) (lf 1071986461069115400) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906480301) (lf 9445804912619148918820) (lf 15906480301) (lf 15906480301)) (lf 3227993)) (node (node (lf 163834346553390) (lf 1044933529236733964) (lf 163834346553390) (lf 163834346553390)) (node (lf 8120885333) (lf 8781650055176219508748) (lf 8120885333) (lf 8120885333)) (lf 974951) (lf 16644137080))))) (node (node (node (node (node (lf 155653) (lf 1135012668542779456) (lf 155653) (lf 155653)) (node (lf 130304007577765) (lf 1153019920293822476) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120967253) (lf 87970459942926) (lf 8120967253) (lf 8120967253)) (lf 2023639)) (node (node (lf 927828394254614662) (lf 105565196386356) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123072213014) (lf 1044931877552939056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862875) (lf 11006509092) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841401)) (node (node (lf 121506840682651) (lf 900825489059872796) (lf 121506840682651) (lf 121506840682651)) (node (lf 9298023808194401697964) (lf 15972810760) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9003074085041039229092) (lf 999883785980477466) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309861)) (node (node (lf 1335331) (lf 1008916280579457088) (lf 1335331) (lf 1335331)) (node (lf 15570903238) (lf 6493893502061884063756) (lf 15570903238) (lf 15570903238)) (node (lf 1648386740300103782) (lf 8707755012281399296048) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3277149))) (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 10335182874) (lf 7449485359) (lf 7449485359)) (node (lf 14967087323) (lf 6493974567954688507918) (lf 14967087323) (lf 14967087323)) (lf 16980599003)) (node (node (lf 14429708439) (lf 138551351017536) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 129754385449040) (lf 1515577) (lf 1515577)) (node (lf 6510338141) (lf 12617121852) (lf 6510338141) (lf 6510338141)) (lf 17249067233)) (node (node (lf 52229017165851) (lf 8264952085320225423400) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114341567) (lf 1044923081459761160) (lf 17114341567) (lf 17114341567)) (node (lf 9076843046387410583718) (lf 8117360113933724549152) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211569)) (node (node (lf 95119098552453) (lf 76969236594696) (lf 95119098552453) (lf 95119098552453)) (node (lf 8634058124478226382986) (lf 5903651734897633214476) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 17248936169) (lf 8781695117560772362300) (lf 17248936169) (lf 17248936169)) (lf 3260781))) (node (node (node (lf 2617319431) (lf 123155906297886) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176731410574) (lf 14764703795) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 68725718556701) (lf 8560181040999756775438) (lf 68725718556701) (lf 68725718556701)) (lf 139105067180253)) (node (node (lf 10404224882845128286226) (lf 136354743648356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622825) (lf 720652908340805640) (lf 16711622825) (lf 16711622825)) (node (lf 8657838161) (lf 15972810832) (lf 8657838161) (lf 8657838161)) (lf 3547567)) (node (node (lf 122608365592731) (lf 1135006073687605300) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115691323553) (lf 1071953475719790600) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 8781650066171335786528) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 15503532199) (lf 122057803939848) (lf 15503532199) (lf 15503532199)) (node (lf 22549364817) (lf 8707601870102859120652) (lf 22549364817) (lf 22549364817)) (node (lf 2007219) (lf 9445804931310846591046) (lf 2007219) (lf 2007219)) (lf 3449251))) (node (node (node (lf 1155085) (lf 1638572) (lf 1155085) (lf 1155085)) (node (lf 417827) (lf 87966299349024) (lf 417827) (lf 417827)) (node (lf 9298167940976811344028) (lf 130852219371546) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2089087)) (node (node (lf 8043618171440365453450) (lf 8265096191712208519192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 990869989521211400) (lf 33539064504349) (lf 33539064504349)) (node (lf 8634112179769926238370) (lf 8191075029336124031002) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326223)) (node (node (lf 10625756967207516209176) (lf 1117015864433901664) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9445602263833815416992) (lf 1044956066809085960) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 200119438647402) (lf 1044925280483409956) (lf 200119438647402) (lf 200119438647402)) (lf 3244363)) (node (node (lf 128104447402149) (lf 846775145632071692) (lf 128104447402149) (lf 128104447402149)) (node (lf 14765695186) (lf 999876089399083020) (lf 14765695186) (lf 14765695186)) (node (lf 7852564533) (lf 9445732885811436437596) (lf 7852564533) (lf 7852564533)) (lf 1409163)))) (node (node (node (node (lf 286739) (lf 1144052853146370172) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 806234502782550030) (lf 103915460010125) (lf 103915460010125)) (node (lf 1549291054145634328) (lf 108861181181966) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1153058410315284712)) (node (node (lf 10109185075051814371347) (lf 136351522422836) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1515671) (lf 891816092325429308) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 129753378816036) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808577)) (node (node (lf 103914654638221) (lf 1135017067730141212) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808193998979228) (lf 846761396367736840) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008067021611172) (lf 8560280126788628873242) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3424553)) (node (node (lf 11208532131) (lf 1117015866312949856) (lf 11208532131) (lf 11208532131)) (node (lf 22146793562) (lf 87970325725196) (lf 22146793562) (lf 22146793562)) (node (lf 16040943847) (lf 1044931877553176624) (lf 16040943847) (lf 16040943847)) (lf 3318163))) (node (node (node (lf 1089541) (lf 95667980976156) (lf 1089541) (lf 1089541)) (node (lf 7449468943) (lf 12013797408) (lf 7449468943) (lf 7449468943)) (node (lf 14967070931) (lf 9445453619753585475598) (lf 14967070931) (lf 14967070931)) (lf 17114816699)) (node (node (lf 1677910025) (lf 15034024032) (lf 1677910025) (lf 1677910025)) (node (lf 4362543145) (lf 999920069864292403) (lf 4362543145) (lf 4362543145)) (node (lf 6510338129) (lf 129754989428796) (lf 6510338129) (lf 6510338129)) (lf 17249050849)) (node (node (lf 52231030431759) (lf 1008916278968844328) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819226783) (lf 846766893925957640) (lf 12819226783) (lf 12819226783)) (node (lf 66527500755045) (lf 8191201133424225517600) (lf 66527500755045) (lf 66527500755045)) (lf 3375413)) (node (node (lf 6641602578041397330052) (lf 417800) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 129757137707148) (lf 8707556834106585333772) (lf 129757137707148) (lf 129757137707148)) (node (lf 15906709681) (lf 1071965570347958342) (lf 15906709681) (lf 15906709681)) (lf 3211631))) (node (node (node (lf 11208351879) (lf 98967321215016) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 15839158380) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492372788973043740) (lf 8560280120191559106574) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224653501)) (node (node (lf 10404369013426501148690) (lf 139654889193596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094124059) (lf 76971182751752) (lf 4094124059) (lf 4094124059)) (node (lf 141302345490653) (lf 129757136912476) (lf 141302345490653) (lf 141302345490653)) (lf 3227913)) (node (node (lf 8191075032088930599054) (lf 109964049088576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557105825) (lf 1071960072789655560) (lf 106115557105825) (lf 106115557105825)) (node (lf 8255299691) (lf 9445795903220870905888) (lf 8255299691) (lf 8255299691)) (lf 3195205)) (node (node (lf 15503581351) (lf 130853897093128) (lf 15503581351) (lf 15503581351)) (node (lf 6107619411) (lf 8781442889593360089100) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 1071977664975962192) (lf 2056371) (lf 2056371)) (lf 3416479))) (node (node (node (lf 147336437276676) (lf 16644407416) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466531) (lf 1062947929088426016) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 103364830920736) (lf 1826911) (lf 1826911)) (lf 115457138711701987074490430)) (node (node (lf 33537319477275) (lf 9150593950447406153752) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 1152999578522468360) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 8117306067439661121562) (lf 7315726437) (lf 7315726437)) (lf 3195163)) (node (node (lf 106113677910169) (lf 1117018063457157220) (lf 106113677910169) (lf 106113677910169)) (node (lf 21744091220) (lf 1044957166320730120) (lf 21744091220) (lf 21744091220)) (node (lf 16980484331) (lf 8707854084876131860516) (lf 16980484331) (lf 16980484331)) (lf 3178833)) (node (node (lf 828759099802173604) (lf 98415686582284) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6376054855) (lf 1152998479011381260) (lf 6376054855) (lf 6376054855)) (node (lf 16980549845) (lf 8781695136252470034526) (lf 16980549845) (lf 16980549845)) (lf 13087703092)))) (node (node (node (node (lf 1204357) (lf 11543969816) (lf 1204357) (lf 1204357)) (node (lf 846773498580074636) (lf 98415820800014) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6241869907) (lf 127552879132686) (lf 6241869907) (lf 6241869907)) (lf 8523849851)) (node (node (lf 2080579607) (lf 123157785346106) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 1112510067527876678) (lf 1466519) (lf 1466519)) (node (lf 140202699579551) (lf 11811815472) (lf 140202699579551) (lf 140202699579551)) (lf 70926889394241)) (node (node (lf 846764701413228684) (lf 9372062967922403770396) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8523358271) (lf 999883785980035080) (lf 8523358271) (lf 8523358271)) (node (lf 108203214755541699262988326) (lf 9445777885523826507802) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244331)) (node (node (lf 55528894308389) (lf 1144039663100477540) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925325) (lf 108861046964236) (lf 1925325) (lf 1925325)) (node (lf 16040911023) (lf 8560280138883256778800) (lf 16040911023) (lf 16040911023)) (lf 3359079))) (node (node (node (lf 2483134469) (lf 125354795368476) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 12013928496) (lf 97318524477583) (lf 97318524477583)) (node (lf 16846119067) (lf 8781388847497343172622) (lf 16846119067) (lf 16846119067)) (lf 2072701)) (node (node (lf 10738671766) (lf 16913072252) (lf 10738671766) (lf 10738671766)) (node (lf 12953526453) (lf 1153042462899437660) (lf 12953526453) (lf 12953526453)) (node (lf 53332689952801) (lf 120959567364166) (lf 53332689952801) (lf 53332689952801)) (lf 17248821441)) (node (node (lf 122606352326811) (lf 1135017068535447592) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738356260897) (lf 1062939679260966920) (lf 35738356260897) (lf 35738356260897)) (node (lf 1621353597059760168) (lf 990879885126402080) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3522869)) (node (node (lf 8412526040113556504708) (lf 98417028366344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040845519) (lf 720652911562194956) (lf 16040845519) (lf 16040845519)) (node (lf 130857723297968) (lf 8707854103567829532742) (lf 130857723297968) (lf 130857723297968)) (lf 3482023))) (node (node (node (lf 22541666164743) (lf 125355600674856) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879702701) (lf 806241100657721370) (lf 11879702701) (lf 11879702701)) (node (lf 139103053766813) (lf 87971265249306) (lf 139103053766813) (lf 139103053766813)) (lf 139104664395965)) (node (node (lf 102814874558611) (lf 109962706747416) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126004373065261234) (lf 1062926485121237000) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589668572) (lf 129757271130206) (lf 140752589668572) (lf 140752589668572)) (lf 3195149)) (node (node (lf 8191210140077751713934) (lf 1144019870012129344) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695665) (lf 1153030364848504840) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846266603) (lf 8117360116132747804708) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 26940786647049) (lf 806229005090111500) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698602707) (lf 891789697402585100) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 1071978764487606352) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3408255))) (node (node (node (lf 918828892453707914) (lf 105564793733166) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11363716799950966136882) (lf 846775147242684452) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 69825364451415) (lf 122056528871456) (lf 69825364451415) (lf 69825364451415)) (lf 140204578824415)) (node (node (lf 51131384569883) (lf 8264898035527627112476) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187765) (lf 11811553288) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315693605) (lf 7305703371390492999706) (lf 7315693605) (lf 7315693605)) (lf 3490077)) (node (node (lf 123705863938201) (lf 1008916279371497518) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630279) (lf 1062977062656868360) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 8781650068370359042084) (lf 15906676909) (lf 15906676909)) (lf 3293521)) (node (node (lf 1044936280432255140) (lf 999897532962947084) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1108003719927611542) (lf 8781641047976964751372) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9298276040562678857908) (lf 13087801408)))) (node (node (node (node (lf 1204359) (lf 13423018008) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 1062947927880466446) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8255168603) (lf 5903651735997144842254) (lf 8255168603) (lf 8255168603)) (lf 8523833403)) (node (node (lf 10268893319) (lf 13423345728) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 122057803939920) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161129118) (lf 129754184122416) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 14167680482238152835136)) (node (node (lf 990895282651873420) (lf 1008900885806055464) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 738678302235164680) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 8707601881097975398432) (lf 128108608413863) (lf 128108608413863)) (lf 3359023)) (node (node (lf 95119098552483) (lf 9150593983432754987092) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925315) (lf 127552744914956) (lf 1925315) (lf 1925315)) (node (lf 9372022478413690945710) (lf 8117459208518689669180) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3309929))) (node (node (node (lf 11007000709) (lf 95668115193886) (lf 11007000709) (lf 11007000709)) (node (lf 131404458745999) (lf 655411) (lf 131404458745999) (lf 131404458745999)) (node (lf 68725718605909) (lf 8707655914397899292686) (lf 68725718605909) (lf 68725718605909)) (lf 68726792364093)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 1153051258992459884) (lf 12953526441) (lf 12953526441)) (node (lf 6510321697) (lf 14764703824) (lf 6510321697) (lf 6510321697)) (lf 3227907)) (node (node (lf 122608365609119) (lf 109962841129006) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862469153) (lf 96762392346632) (lf 70922862469153) (lf 70922862469153)) (node (lf 16712016101) (lf 8191345248612301635616) (lf 16712016101) (lf 16712016101)) (lf 3522871)) (node (node (lf 6912598055) (lf 135802974158856) (lf 6912598055) (lf 6912598055)) (node (lf 22549364817) (lf 8707583855704349605900) (lf 22549364817) (lf 22549364817)) (node (lf 111830139851395718072385586) (lf 8781650087062056714310) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539315))) (node (node (node (lf 1188972293469052932) (lf 11678351406) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12953460909) (lf 990876588403556378) (lf 12953460909) (lf 12953460909)) (node (lf 139103322218653) (lf 10335420442) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513900345000124)) (node (node (lf 120409073901723) (lf 954873082366558232) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 693632409685573640) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 130857722298476) (lf 6913040483) (lf 6913040483)) (lf 3326221)) (node (node (lf 10625612834976808796184) (lf 136352865026168) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9445602264933595545776) (lf 129749620490248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1941613) (lf 8191246171619522560036) (lf 1941613) (lf 1941613)) (lf 3260743)) (node (node (lf 57727649128457) (lf 738667308125552652) (lf 57727649128457) (lf 57727649128457)) (node (lf 696403) (lf 8707754992490189996044) (lf 696403) (lf 696403)) (node (lf 8121131061) (lf 1071986461069115472) (lf 8121131061) (lf 8121131061)) (lf 3309953))) (node (node (node (lf 148437156880390) (lf 136351119769646) (lf 148437156880390) (lf 148437156880390)) (node (lf 846777897163571364) (lf 98418102501424) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12913288357932669026390) (lf 140748226822176) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 9445881521099733975230)) (node (node (lf 51131384569869) (lf 864785696924631068) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472877) (lf 14764703752) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132901) (lf 891797393983979546) (lf 130307766132901) (lf 130307766132901)) (lf 3277089)) (node (node (lf 1008894837821505688) (lf 1144024268595511348) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7896134315035445444742) (lf 1153051255569743880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590573) (lf 891809488611885104) (lf 139104127590573) (lf 139104127590573)) (lf 3490139)) (node (node (lf 163834346553378) (lf 1044912087350706188) (lf 163834346553378) (lf 163834346553378)) (node (lf 5839167513) (lf 9445732841830971326476) (lf 5839167513) (lf 5839167513)) (lf 974935) (lf 16912572540))))) (node (node (node (node (node (lf 286725) (lf 1144019867797536832) (lf 286725) (lf 286725)) (node (lf 103915728511117) (lf 12013649934) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510256153) (lf 90169483231246) (lf 6510256153) (lf 6510256153)) (lf 2039929)) (node (node (lf 927837190347636870) (lf 13423247412) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1515699) (lf 1044933531652653104) (lf 1515699) (lf 1515699)) (node (lf 123710025195679) (lf 120957285662756) (lf 123710025195679) (lf 123710025195679)) (lf 70927023841377)) (node (node (lf 103914386186381) (lf 8265006121918684200988) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 17180917768) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1062977070778040484) (lf 1044919782925271066) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3326245)) (node (node (lf 303139) (lf 9371954901322555981888) (lf 303139) (lf 303139)) (node (lf 15570903238) (lf 6936615359831718608908) (lf 15570903238) (lf 15570903238)) (node (lf 1648378493627318318) (lf 8781541988576371720240) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3342685))) (node (node (node (lf 1335443) (lf 86871887822876) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 12013748250) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832853203) (lf 6936696425724523053070) (lf 14832853203) (lf 14832853203)) (lf 16980598971)) (node (node (lf 14429642887) (lf 139650862661696) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 135805658841168) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051153) (lf 120958896275516) (lf 53332690051153) (lf 53332690051153)) (lf 17249067201)) (node (node (lf 52229017165839) (lf 7084387486198430908456) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325103) (lf 1062937480237678600) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266164902) (lf 8191147090228696973344) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244337)) (node (node (lf 99517145063557) (lf 98415686025224) (lf 99517145063557) (lf 99517145063557)) (node (lf 15906611405) (lf 7305604284502109274124) (lf 15906611405) (lf 15906611405)) (node (lf 16040927409) (lf 990900775847329862) (lf 16040927409) (lf 16040927409)) (lf 3309933))) (node (node (node (lf 4764803079) (lf 139648580960286) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 14765416540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12839492374438441861204) (lf 8781541969884674048014) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067180221)) (node (node (lf 10404368998033204142098) (lf 138553766936676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622809) (lf 738667307118723080) (lf 16711622809) (lf 16711622809)) (node (lf 6510223393) (lf 17180917840) (lf 6510223393) (lf 6510223393)) (lf 3383707)) (node (node (lf 122606218043535) (lf 864793394579767354) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744817) (lf 891816085010481160) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976939) (lf 9445732852826087604256) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 11745419427) (lf 127555362160648) (lf 11745419427) (lf 11745419427)) (node (lf 22549364817) (lf 8781388846397831544844) (lf 22549364817) (lf 22549364817)) (node (lf 2023603) (lf 999920069864292432) (lf 2023603) (lf 2023603)) (lf 3187075))) (node (node (node (lf 147336437276676) (lf 14228488276) (lf 147336437276676) (lf 147336437276676)) (node (lf 417811) (lf 98417028759584) (lf 417811) (lf 417811)) (node (lf 9298167940976811278492) (lf 140747824168986) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023726687)) (node (node (lf 8043618172539877081226) (lf 9150539907251877609496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 999877188910170120) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 6493992588950267789338) (lf 1876069) (lf 1876069)) (lf 3391763)) (node (node (lf 88521357631641) (lf 1135030262943416416) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630403) (lf 1062970465587003400) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517284) (lf 1062939679261327396) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260747)) (node (node (lf 101716705222821) (lf 891789696731340812) (lf 101716705222821) (lf 101716705222821)) (node (lf 16376307922) (lf 1044912086343876620) (lf 16376307922) (lf 16376307922)) (node (lf 16712114405) (lf 8707908158857985982556) (lf 16712114405) (lf 16712114405)) (lf 11678081070)))) (node (node (node (node (lf 1161947396767268868) (lf 85772107743256) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 130304812884133) (lf 806241099852414990) (lf 130304812884133) (lf 130304812884133)) (node (lf 1549304248956272664) (lf 9530114062) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9445854497302812360888)) (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (node (lf 2023609) (lf 1044938479656304700) (lf 2023609) (lf 2023609)) (node (lf 140202699612375) (lf 130852890460196) (lf 140202699612375) (lf 140202699612375)) (lf 70927023611969)) (node (node (lf 121506840682637) (lf 8265096193911231774748) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592315) (lf 891797393312530440) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 8781641055673546145818) (lf 1892455) (lf 1892455)) (lf 3457321)) (node (node (lf 15235063971) (lf 1144037464077221984) (lf 15235063971) (lf 15235063971)) (node (lf 1695949) (lf 90169349013516) (lf 1695949) (lf 1695949)) (node (lf 17114718443) (lf 1062946276331094064) (lf 17114718443) (lf 17114718443)) (lf 3514795))) (node (node (node (lf 872488965) (lf 98966515908636) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 10738393120) (lf 61026049777679) (lf 61026049777679)) (node (lf 16846151899) (lf 6493992582353198022670) (lf 16846151899) (lf 16846151899)) (lf 16846250171)) (node (node (lf 31338296188937) (lf 15302459492) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120705081) (lf 999920075568562268) (lf 8120705081) (lf 8120705081)) (node (lf 8657838175) (lf 130854501072956) (lf 8657838175) (lf 8657838175)) (lf 17249050817)) (node (node (lf 88521357615255) (lf 1026930677478359080) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325167) (lf 90165322481672) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498665) (lf 8560136014899087638560) (lf 57731273498665) (lf 57731273498665)) (lf 3391797)) (node (node (lf 8412526040113757855906) (lf 1466376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14966972615) (lf 8781343810401557757964) (lf 14966972615) (lf 14966972615)) (node (lf 17248919729) (lf 1153030364848586822) (lf 17248919729) (lf 17248919729)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 102265856147496) (lf 13355835527) (lf 13355835527)) (node (lf 167129056133160) (lf 16577822828) (lf 167129056133160) (lf 167129056133160)) (node (lf 12839492374438441811996) (lf 8707854072781503954958) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224522429)) (node (node (lf 87421711769747) (lf 774704908015468568) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341787) (lf 990868890009567240) (lf 4228341787) (lf 4228341787)) (node (lf 123710025212065) (lf 130856648556636) (lf 123710025212065) (lf 123710025212065)) (lf 3260681)) (node (node (lf 8191210140627843104918) (lf 1008911881190768704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197728433) (lf 990900775847247880) (lf 141300197728433) (lf 141300197728433)) (node (lf 909419) (lf 9445804910420125663264) (lf 909419) (lf 909419)) (lf 3227973)) (node (node (lf 8486285992611741450374) (lf 806222408020246540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107586579) (lf 7305757406889440149516) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 1153042459476590672) (lf 1859795) (lf 1859795)) (lf 3539325))) (node (node (node (lf 774704907278172292) (lf 16912842876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466515) (lf 1153019921635999776) (lf 1466515) (lf 1466515)) (node (lf 69825498701911) (lf 108862389141536) (lf 69825498701911) (lf 69825498701911)) (lf 141304358985951)) (node (node (lf 51129505521691) (lf 9371954879332323426328) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311901) (lf 10334978056) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930430971941) (lf 8191093043734633545754) (lf 59930430971941) (lf 59930430971941)) (lf 3277083)) (node (node (lf 123705863954585) (lf 1135043457082949752) (lf 123705863954585) (lf 123705863954585)) (node (lf 21743960068) (lf 1062971565098647560) (lf 21743960068) (lf 21743960068)) (node (lf 15906726061) (lf 8781641061171104284708) (lf 15906726061) (lf 15906726061)) (lf 3211601)) (node (node (lf 1044931881915957412) (lf 990868890009886732) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 122609976631495) (lf 8191345237617185357836) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 9445804944504986124382) (lf 16980549813) (lf 16980549813)) (lf 12483387450)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (node (lf 1062952877965025444) (lf 990890333842407438) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8255152219) (lf 129751902421006) (lf 8255152219) (lf 8255152219)) (lf 8389615707)) (node (node (lf 5838659603) (lf 125356808634426) (lf 5838659603) (lf 5838659603)) (node (lf 1564839) (lf 999907980940656710) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194702) (lf 120958090969136) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926620958785)) (node (node (lf 990879889489084556) (lf 837764099294576670) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341807) (lf 1062934181702746120) (lf 4228341807) (lf 4228341807)) (node (lf 128108608643271) (lf 9445795899922336022554) (lf 128108608643271) (lf 128108608643271)) (lf 3260715)) (node (node (lf 10773132748219717271556) (lf 1117019164847833190) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1679499) (lf 9395896332) (lf 1679499) (lf 1679499)) (node (lf 17114718415) (lf 8560289146082511536176) (lf 17114718415) (lf 17114718415)) (lf 3408231))) (node (node (node (lf 106501) (lf 136349911810076) (lf 106501) (lf 106501)) (node (lf 105015240155279) (lf 11812134960) (lf 105015240155279) (lf 105015240155279)) (node (lf 9224371956933029675162) (lf 9445471634152094990350) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889492573)) (node (node (lf 12349284502) (lf 17047289982) (lf 12349284502) (lf 12349284502)) (node (lf 12416622761) (lf 1153057309192093790) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329633) (lf 127556637229126) (lf 70925010329633) (lf 70925010329633)) (lf 9482770506747171569856)) (node (node (lf 88521357582479) (lf 8265096200508301541416) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221944865) (lf 1071946878649925640) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108608659657) (lf 999887084515360800) (lf 128108608659657) (lf 128108608659657)) (lf 3359031)) (node (node (lf 8412526040113757855876) (lf 98417296834568) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14966972559) (lf 8117288045344570212364) (lf 14966972559) (lf 14966972559)) (node (lf 140753462198448) (lf 8781641079862801956934) (lf 140753462198448) (lf 140753462198448)) (lf 3391859))) (node (node (node (lf 1188963496369373188) (lf 126455112319016) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879702697) (lf 792718204798894106) (lf 11879702697) (lf 11879702697)) (node (lf 123709890928845) (lf 90170288537626) (lf 123709890928845) (lf 123709890928845)) (lf 139104127525053)) (node (node (lf 120407060603027) (lf 954857689203769368) (lf 120407060603027) (lf 120407060603027)) (node (lf 9224227824150620029082) (lf 1071933684510195720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 130856782774366) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244301)) (node (node (lf 1318945) (lf 116561655726164) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 120952453726216) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040943843) (lf 8191147092427720228900) (lf 16040943843) (lf 16040943843)) (lf 3162439)) (node (node (lf 57727649128485) (lf 720652909616037900) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430134419) (lf 8117459182130410602508) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1153043558988234832) (lf 2007157) (lf 2007157)) (lf 3441023))) (node (node (node (lf 7527046286980775231620) (lf 13423198254) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 98417297195044) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909938719) (lf 127554087092256) (lf 52232909938719) (lf 52232909938719)) (lf 140203773386943)) (node (node (lf 33537319477261) (lf 9297915703657241051164) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399665309) (lf 12616957960) (lf 103916399665309) (lf 103916399665309)) (node (lf 107598678076773038304280612) (lf 792718202181648410) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178785)) (node (node (lf 123708011454621) (lf 1026930677881012270) (lf 123708011454621) (lf 123708011454621)) (node (lf 179226167271430) (lf 1071984262045827080) (lf 179226167271430) (lf 179226167271430)) (node (lf 16980484301) (lf 9445732855025110859812) (lf 16980484301) (lf 16980484301)) (lf 3342673)) (node (node (lf 163831125229602) (lf 999876091076919308) (lf 163831125229602) (lf 163831125229602)) (node (lf 9076798001593970114710) (lf 9445723834631716569100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 991351) (lf 1638539)))) (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1071955127135223822) (lf 1433647) (lf 1433647)) (node (lf 6376087579) (lf 6493947546356924235790) (lf 6376087579) (lf 6376087579)) (lf 8255135803)) (node (node (lf 14429659287) (lf 123158187999296) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 122053777408080) (lf 2023591) (lf 2023591)) (node (lf 9371954918370892693662) (lf 130853695766576) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304359002337)) (node (node (lf 990895282853224588) (lf 1026915284315570216) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953575611) (lf 846764694902669320) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 8781388857392947822624) (lf 131407143526599) (lf 131407143526599)) (lf 3440943)) (node (node (lf 99517145063587) (lf 9298167936022699835476) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925339) (lf 129751768203276) (lf 1925339) (lf 1925339)) (node (lf 16040960233) (lf 8560181066288524214332) (lf 16040960233) (lf 16040960233)) (lf 3178861))) (node (node (node (lf 1105927) (lf 102265185058846) (lf 1105927) (lf 1105927)) (node (lf 855780697969049742) (lf 1466448) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 68725987057749) (lf 7305757407988951777294) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658419772)) (node (node (lf 50029859676187) (lf 136354475212896) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953526425) (lf 639588113840177160) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 14898937936) (lf 70925010313297) (lf 70925010313297)) (lf 3252619)) (node (node (lf 87421577519247) (lf 837768498280611892) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788228421268288241696) (lf 990888681219162120) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241449) (lf 8707854082677108604960) (lf 15638241449) (lf 15638241449)) (lf 3195197)) (node (node (lf 11342766243) (lf 12013142024) (lf 11342766243) (lf 11342766243)) (node (lf 22549364817) (lf 8781370831999322030092) (lf 22549364817) (lf 22549364817)) (node (lf 2056437) (lf 9445732873716808532038) (lf 2056437) (lf 2056437)) (lf 3252619))) (node (node (node (lf 1155211) (lf 12081004596) (lf 1155211) (lf 1155211)) (node (lf 864788446912544936) (lf 806234503990509600) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103053652125) (lf 120956614574106) (lf 139103053652125) (lf 139103053652125)) (lf 9445872513899808129212)) (node (node (lf 6862900449933387776138) (lf 1008916277895102488) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 720654007852449800) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 140753327095916) (lf 15504023779) (lf 15504023779)) (lf 3162383)) (node (node (lf 10625756950164884652056) (lf 139651399909502) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9445602264933595545760) (lf 130849266335752) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68726792478821) (lf 8781541981979301953572) (lf 68726792478821) (lf 68726792478821)) (lf 3293511)) (node (node (lf 89464347826477860678582308) (lf 806234502648332300) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6241820755) (lf 8781541968785162420236) (lf 6241820755) (lf 6241820755)) (node (lf 8389566565) (lf 1153051255569743952) (lf 8389566565) (lf 8389566565)) (lf 10470121500))) (node (node (node (lf 148437157003279) (lf 138550143057966) (lf 148437157003279) (lf 148437157003279)) (node (lf 9002857885867424759972) (lf 999897535378866224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12913153249393756520478) (lf 96768029491236) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 9445881518900173848766)) (node (node (lf 10478164998020239958042) (lf 1135001674567352348) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100905971869) (lf 14898937864) (lf 139100905971869) (lf 139100905971869)) (node (lf 134705812644005) (lf 8117459189826991996954) (lf 134705812644005) (lf 134705812644005)) (lf 3326241)) (node (node (lf 1008911880453079196) (lf 954873084648259642) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486430125394151096454) (lf 1153052355081388040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298226494919463764140) (lf 8117459201921619902512) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178845)) (node (node (lf 1342130966965370914) (lf 1071933684510515212) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8120967255) (lf 8707908114877520871436) (lf 8120967255) (lf 8120967255)) (lf 2040055) (lf 17046790270))))) (node (node (node (node (node (lf 155655) (lf 1135043454868357240) (lf 155655) (lf 155655)) (node (lf 130304812916909) (lf 806229005224329230) (lf 130304812916909) (lf 130304812916909)) (node (lf 8120868889) (lf 96766553096206) (lf 8120868889) (lf 8120868889)) (lf 8658034793)) (node (node (lf 927837191354310794) (lf 123157382692916) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564857) (lf 1044931878560006192) (lf 1564857) (lf 1564857)) (node (lf 123710025162911) (lf 122056797306916) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841345)) (node (node (lf 121506572230797) (lf 9150449837458353291292) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 738675003700232200) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099005867797004452) (lf 1071941381092147226) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3375401)) (node (node (lf 319523) (lf 1026937276695609428) (lf 319523) (lf 319523)) (node (lf 1900745) (lf 8117206980551277395980) (lf 1900745) (lf 1900745)) (node (lf 1648386740300103726) (lf 990888681219424304) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3162463))) (node (node (node (lf 1597603) (lf 92369446043676) (lf 1597603) (lf 1597603)) (node (lf 3154436111) (lf 10335739930) (lf 3154436111) (lf 3154436111)) (node (lf 16846135515) (lf 8117288046444081840142) (lf 16846135515) (lf 16846135515)) (lf 17114816747)) (node (node (lf 1253401) (lf 14228717652) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 140749501890640) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329693) (lf 122058407919676) (lf 70925010329693) (lf 70925010329693)) (lf 141304358772929)) (node (node (lf 52228882915343) (lf 900822191330246696) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 1071944679626637320) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 8560081971703559094304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873)) (node (node (lf 99517413499013) (lf 76973799997448) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832738445) (lf 693631313797922828) (lf 14832738445) (lf 14832738445)) (node (lf 17248936113) (lf 999907975236288582) (lf 17248936113) (lf 17248936113)) (lf 3342701))) (node (node (node (lf 4764852231) (lf 11544100904) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664227982) (lf 14899634270) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839366271999406669852) (lf 9445624756539425865742) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224719069)) (node (node (lf 10404369013426501156891) (lf 138555109113976) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1531963) (lf 846753699786227720) (lf 1531963) (lf 1531963)) (node (lf 8657838113) (lf 122060555403356) (lf 8657838113) (lf 8657838113)) (lf 3178761)) (node (node (lf 122608365592719) (lf 109963646435386) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197744801) (lf 990895278289027080) (lf 141300197744801) (lf 141300197744801)) (node (lf 893035) (lf 9445777888822361391136) (lf 893035) (lf 893035)) (lf 3547567)) (node (node (lf 15503515811) (lf 135805256138760) (lf 15503515811) (lf 15503515811)) (node (lf 5839167571) (lf 9445471633052583362572) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1044956066809086032) (lf 2056419) (lf 2056419)) (lf 3219847))) (node (node (node (lf 17985282052) (lf 15033794656) (lf 17985282052) (lf 17985282052)) (node (lf 1482931) (lf 87968916832288) (lf 1482931) (lf 1482931)) (node (lf 9298154428528259072156) (lf 90170691190816) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 115457138711704186634747966)) (node (node (lf 1286173) (lf 8265105198911463276568) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 1062927584632881160) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693667) (lf 7305649328194964455450) (lf 7315693667) (lf 7315693667)) (lf 3522835)) (node (node (lf 106113677910173) (lf 1144037462198173792) (lf 106113677910173) (lf 106113677910173)) (node (lf 1728707) (lf 1071977664975962120) (lf 1728707) (lf 1728707)) (node (lf 200119438647396) (lf 1071946878650286116) (lf 200119438647396) (lf 200119438647396)) (lf 3293515)) (node (node (lf 128104984289445) (lf 891789700019830796) (lf 128104984289445) (lf 128104984289445)) (node (lf 16376365269) (lf 1062926485121794060) (lf 16376365269) (lf 16376365269)) (node (lf 16712114389) (lf 9445777921807710224476) (lf 16712114389) (lf 16712114389)) (lf 13087653934)))) (node (node (node (node (lf 1106053) (lf 86871619387416) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1112485874513608718) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794139) (lf 120955809267726) (lf 1794139) (lf 1794139)) (lf 1153058410315284664)) (node (node (lf 14161240211) (lf 105565599039546) (lf 14161240211) (lf 14161240211)) (node (lf 1564851) (lf 108863664291910) (lf 1564851) (lf 1564851)) (node (lf 122610245099679) (lf 103365904662576) (lf 122610245099679) (lf 122610245099679)) (lf 70926889590881)) (node (node (lf 121508719763613) (lf 9150593952646429409308) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592303) (lf 84667764260872) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616135) (lf 9445723842328297963546) (lf 61029942616135) (lf 61029942616135)) (lf 3162411)) (node (node (lf 1351717) (lf 1035953272043389028) (lf 1351717) (lf 1351717)) (node (lf 1679555) (lf 96766418878476) (lf 1679555) (lf 1679555)) (node (lf 16040943791) (lf 1071953475720052784) (lf 16040943791) (lf 16040943791)) (lf 3391845))) (node (node (node (lf 2483101701) (lf 102265050841116) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585039) (lf 12013830180) (lf 61027123585039) (lf 61027123585039)) (node (lf 14967070875) (lf 6936714440123032567822) (lf 14967070875) (lf 14967070875)) (lf 16846119099)) (node (node (lf 2214797321) (lf 15436677222) (lf 2214797321) (lf 2214797321)) (node (lf 3825541145) (lf 999920071542030428) (lf 3825541145) (lf 3825541145)) (node (lf 6510338081) (lf 140750105870396) (lf 6510338081) (lf 6510338081)) (lf 141304224555201)) (node (node (lf 88521357615247) (lf 1035937876733116456) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 990882084149297160) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 891800692518862880) (lf 66527500754985) (lf 66527500754985)) (lf 3424565)) (node (node (lf 8412490009117514285188) (lf 974856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040714439) (lf 6051252709085342334988) (lf 16040714439) (lf 16040714439)) (node (lf 17248886961) (lf 8191345269503022563398) (lf 17248886961) (lf 17248886961)) (lf 3309935))) (node (node (node (lf 13355901063) (lf 105564391079976) (lf 13355901063) (lf 13355901063)) (node (lf 167130062790702) (lf 15973376110) (lf 167130062790702) (lf 167130062790702)) (node (lf 123709890978005) (lf 9445723835731228196878) (lf 123709890978005) (lf 123709890978005)) (lf 139104664527069)) (node (node (lf 102815008792731) (lf 900812294651707416) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 999876089398525960) (lf 8254873627) (lf 8254873627)) (node (lf 141302345490593) (lf 140752253354076) (lf 141302345490593) (lf 141302345490593)) (lf 3326217)) (node (node (lf 8191210140627843104910) (lf 1116998272247857216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197728417) (lf 1044943972181000200) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040960235) (lf 7305703376888051138596) (lf 16040960235) (lf 16040960235)) (lf 3260741)) (node (node (lf 1384489) (lf 9395658764) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 8117414146134136815628) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 1044957166320730192) (lf 1859763) (lf 1859763)) (lf 3359103))) (node (node (node (lf 918820095354028164) (lf 98967723868206) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 1153057305031344160) (lf 1482805) (lf 1482805)) (node (lf 53332690001951) (lf 10738073632) (lf 53332690001951) (lf 53332690001951)) (lf 141304358887647)) (node (node (lf 33537051025421) (lf 900812294920142876) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 10737680392) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258149) (lf 8707601877799440515098) (lf 7047258149) (lf 7047258149)) (lf 3293467)) (node (node (lf 123708011454623) (lf 1144050656337707128) (lf 123708011454623) (lf 123708011454623)) (node (lf 21744091140) (lf 1071978764487606280) (lf 21744091140) (lf 21744091140)) (node (lf 139104127639725) (lf 9445723847825856102436) (lf 139104127639725) (lf 139104127639725)) (lf 3244369)) (node (node (lf 1044936279962468516) (lf 990890333708189708) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609976533143) (lf 8560280119092047478796) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547861) (lf 9445804952201567518828) (lf 16443547861) (lf 16443547861)) (lf 13087752250)))) (node (node (node (node (lf 1597573) (lf 102264782405656) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 999897533097164814) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241869851) (lf 130851414065166) (lf 6241869851) (lf 6241869851)) (lf 8389615675)) (node (node (lf 10268893331) (lf 136351925076026) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 1112516664597741638) (lf 1564823) (lf 1564823)) (node (lf 8265145767599913156766) (lf 122057602613296) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14167680482238421467200)) (node (node (lf 990895282853224602) (lf 1026930676807270430) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8523341883) (lf 1071941381091704840) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 9445804907121590779930) (lf 131407277777095) (lf 131407277777095)) (lf 3309867)) (node (node (lf 10773348921001831055364) (lf 8265105231896812109908) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1794255) (lf 120955675049996) (lf 1794255) (lf 1794255)) (node (lf 17114718383) (lf 8781650074967428808752) (lf 17114718383) (lf 17114718383)) (lf 3457383))) (node (node (node (lf 303109) (lf 138548935098396) (lf 303109) (lf 303109)) (node (lf 131403519221903) (lf 12617932860) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810525) (lf 7305703364793423233038) (lf 1810525) (lf 1810525)) (lf 70926889492541)) (node (node (lf 101165808427158) (lf 123159530176596) (lf 101165808427158) (lf 101165808427158)) (node (lf 12416622745) (lf 1062977067421630568) (lf 12416622745) (lf 12416622745)) (node (lf 6510321745) (lf 129755660517446) (lf 6510321745) (lf 6510321745)) (lf 3162371)) (node (node (lf 105014166282383) (lf 9298113868637915480104) (lf 105014166282383) (lf 105014166282383)) (node (lf 70922862567473) (lf 1153011673150554120) (lf 70922862567473) (lf 70922862567473)) (node (lf 15638257865) (lf 1044923081460154400) (lf 15638257865) (lf 15638257865)) (lf 3408183)) (node (node (lf 3154452519) (lf 98418102239240) (lf 3154452519) (lf 3154452519)) (node (lf 16040714383) (lf 8191075021639542636556) (lf 16040714383) (lf 16040714383)) (node (lf 140753462165680) (lf 9445723866517553774662) (lf 140753462165680) (lf 140753462165680)) (lf 3473779))) (node (node (node (lf 1188972292462395396) (lf 136350717116456) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12953460911) (lf 1112485875318915098) (lf 12953460911) (lf 12953460911)) (node (lf 139103322218709) (lf 96767358402586) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345131228)) (node (node (lf 120409073885339) (lf 1008900884732313624) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126003273486450842) (lf 1152998479010824200) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589668512) (lf 129757942218856) (lf 140752589668512) (lf 140752589668512)) (lf 3260685)) (node (node (lf 53330676293663) (lf 117661167353942) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 122052099571720) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846282987) (lf 8707655926492527198244) (lf 16846282987) (lf 16846282987)) (lf 3211591)) (node (node (lf 31338833158153) (lf 806232303625043980) (lf 31338833158153) (lf 31338833158153)) (node (lf 8043744303020015894674) (lf 8191246158425383026700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 1071984262045827152) (lf 8389599349) (lf 8389599349)) (lf 3473791))) (node (node (node (lf 1171471) (lf 116559910174766) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 990890335318802468) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364451359) (lf 129753110380576) (lf 69825364451359) (lf 69825364451359)) (lf 9445881521099734106334)) (node (node (lf 51129505521677) (lf 810742501396086812) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557138589) (lf 13288128520) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108474425509) (lf 8560081968405024210970) (lf 128108474425509) (lf 128108474425509)) (lf 3211553)) (node (node (lf 123708011454617) (lf 900822192135553076) (lf 123708011454617) (lf 123708011454617)) (node (lf 179227241013254) (lf 1153049056546455560) (lf 179227241013254) (lf 179227241013254)) (node (lf 16980484269) (lf 8781695104366632828964) (lf 16980484269) (lf 16980484269)) (lf 3211609)) (node (node (lf 163834346455074) (lf 1044912086343639052) (lf 163834346455074) (lf 163834346455074)) (node (lf 6510272597) (lf 8560289126291302236172) (lf 6510272597) (lf 6510272597)) (lf 1040503) (lf 1638595)))) (node (node (node (node (lf 1597575) (lf 125354526933016) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 1153019920428040206) (lf 3288719399) (lf 3288719399)) (node (lf 8255135771) (lf 6936669404126758780942) (lf 8255135771) (lf 8255135771)) (lf 17114833147)) (node (node (lf 10671546515) (lf 125357211287616) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 127555362160720) (lf 2023575) (lf 2023575)) (node (lf 9371950412022486253726) (lf 140749300564016) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 17249067257)) (node (node (lf 1302559) (lf 1035922483570327592) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 990879885126008840) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 9445471644047699640352) (lf 131407143297191) (lf 131407143297191)) (lf 3457327)) (node (node (lf 99517413499043) (lf 9298185950421209350228) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794187) (lf 130851279847436) (lf 1794187) (lf 1794187)) (node (lf 17248936173) (lf 8191345264005464424508) (lf 17248936173) (lf 17248936173)) (lf 3195245))) (node (node (node (lf 1006706695) (lf 13423067166) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731410598) (lf 974928) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53332555767837) (lf 8560136005003482988558) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792889672658288700)) (node (node (lf 50031738740763) (lf 138553498501216) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 9395339272) (lf 16711688377) (lf 16711688377)) (node (lf 53332555735073) (lf 15570108496) (lf 53332555735073) (lf 53332555735073)) (lf 3318163)) (node (node (lf 105014032031887) (lf 864790096044884020) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788228421268288176160) (lf 999895880608120840) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16712016073) (lf 9445723845626832846880) (lf 16712016073) (lf 16712016073)) (lf 3350935)) (node (node (lf 11745435815) (lf 120952453488648) (lf 11745435815) (lf 11745435815)) (node (lf 2752593) (lf 7305649320498383061004) (lf 2752593) (lf 2752593)) (node (lf 2007267) (lf 8781695123058330501190) (lf 2007267) (lf 2007267)) (lf 3408249))) (node (node (node (lf 1171595) (lf 12483657786) (lf 1171595) (lf 1171595)) (node (lf 434227) (lf 792721498770374688) (lf 434227) (lf 434227)) (node (lf 9298167940976811344076) (lf 127553684439066) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9335178535360133824700)) (node (node (lf 8043492070650799079562) (lf 1117002668952191000) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 738668406630367240) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772475619) (lf 6936696432321592819738) (lf 15772475619) (lf 15772475619)) (lf 3211535)) (node (node (lf 10625756967207516225564) (lf 1008922876307046484) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9445602264933595480224) (lf 140746078945288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1639378441399517284) (lf 990882084149657636) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162443)) (node (node (lf 89464347826474012186542088) (lf 738667312688955404) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 761941) (lf 9445624755439914237964) (lf 761941) (lf 761941)) (node (lf 8389566517) (lf 8560289170271767347292) (lf 8389566517) (lf 8389566517)) (lf 10604339230))) (node (node (node (lf 1215997190170861574) (lf 139649654702126) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1098981675520925874) (lf 999895882286219312) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12913288357932669026334) (lf 103365099356196) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 9408965512754617893054)) (node (node (lf 88521223397517) (lf 900818891990007836) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100905906333) (lf 15570108424) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079461) (lf 8560181047596826542106) (lf 134706081079461) (lf 134706081079461)) (lf 3195173)) (node (node (lf 1008911880453079192) (lf 1026930678686318650) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486466157489704943750) (lf 78074720927756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 8191246178216592326704) (lf 1957999) (lf 1957999)) (lf 3195229)) (node (node (lf 103915728511141) (lf 1071955127001006092) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510272537) (lf 9445804899425009385484) (lf 6510272537) (lf 6510272537)) (lf 2089207) (lf 13423181963))))))
set_option maxRecDepth 524288 in
private def p24475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32ba779c02d1de537e61348df88f071e0c3d6874e9e1b037c00d80829e1718a433d4f098c76158a76cc6371bc538ee01681db00ce38ec128470f9db21c3a783c4e503610b56134832705a93c1636987c70d923c0e05780549e03229444e868911413bfe2cb849a898313042244efd84d20b5277dc335049d3be65ca80fb19751ca639f87289def05f40bd82bd06b53bd61e785d29de7076c70b47b58f6a16ea778c0c9001607ea777c0f919753bb600e81ae9dd702bc40c4ba781d62e9a774c0eb18b53b9e01a84eb1c693b9625d84469dc702bc02c4ee1895e02bc0ae4edf888e3b7675e876c8f3f1e7c3e3876c8d970d6414b80b480b71ef4365805980b6000402c4e579c6613ac72b4edb806a119422f80e707b2383a1a9c09906a5394e3018e529db31f143a442d384d20b4a374c6e90f8a1bd273ac4231ce91bf639f86fc9daf3b541d14e518c06394276ac5570aaa174a769c1391d21021e02f80869da30cd40af461f88463acc30f849a9d23133c7484ecf8cea126a2c7c58f07453b3622983a28c4b18941694ecb86d2174a764c7c71d911cf63e3873c9cef39dc3874ec98f3e158a763c4eb06dd3b1625384489d8738e43ce4ec18e7e1b6a37dc7ad0df53afe38787c50e413af63e3877e87e7180c1f94ebb80be3a9c00780829d731db475bc4c507893a763cf87c71d393ad6211849a9d67108c33784cb09353ac625e83c49d5f13241e24ead8bd61962755c0f908913aa626183c49d4f0e9c02f8ea5821a01ba751c02d00cd3a861e282511d3f1c9c3b94e9d8eda0f1274dc391071a3a6630185ff09293a5e14885cf0a413a5613781b09d2700b402b46ed8f5a1bb2748c66f09353a3e11e859a9c0307fc12e43558c7603ec2b18e0100d10d1e1a3835505413a361c783951d1709b413580289d1338042b14e8783b62142742c4b7098a34ea741c4b717d938f601681db1c793a0631985629cff0b2c42f47278f161c9a6eac139092d12e625c8dd5095612dc6f14dd5897237342518dd4897312b426184b91b8939f60108013075201d273dc135026e0a82405c1b903451e9625f83c4893b1e2c3d24499893a0e5c24c480587320e7424b458d8b2a16341d1480381420fc239ac5ff06521cd233dc5ff0cf50b0e16181f085a309a416848019002202c40186831009202e3458691101539e602a86dd8dba39de3e286c682a70a2c14381529ceb13342324e73807e019c36987c70d9201523b4c769071539c61de8e6f86da39b63a5876c9cd700d4734c0671ccf0ef4732c6db0e7e1dd2168c32705a1398e191835a8c1f17f43074e618f7a1b2a308c5fd0c21397e3e3879e8d4b0c8c35283608f9f1f443e74e5d8bfa0b0c3064e5b883a049c062417582ea0d7a72cc3df06d91d2e3e3874a9caf1e841b74e559c0a1b42707ce0f00c9394e0518e51879e0fca727c0671c1f0db436d873f0ea51f0e3ac87bd0dc11d163a287470f991cbe3e1872e9747018402f805d176e2e8c0938b808ffb0ad40f847338fe21fe434587fc8d8707741418e0f0e0d17b6361873284e7097c13942f984ce0be415985ed04fd1c363d9870c8427017412d821900ba008c008825b0ae606c410947c18f861f02140c2670501187e30f86589c9b099c159827e8f7f03a462c414f8e5a1efa0a5c14b052e053a725c7c70ded392662c80f11949338e1658ce29c8f17b432d4e458d861d123cbc7b30f2d390e2fe85e905721832396c7cb0e591cd6315867a8d8b1b1439a82828e171d0c3e1870a8f271f443c94e418396164c292480981ee314a403c0f101d231c213ec26704f9200640388090d0e2002475c7930fa21c1a121c5470ac5090630f8678839b090414a82428317062c0e64661879e0f9232ec42901bd09ee133827a8a1719842de865c8a0b09a431282d689c309a416841c78c02071c270852086c714142df850a81730f7c60740b381720a2c059435f86c60a1c1af479b858207c21a9c2bd02d602da1a2c353068a0a8235fce3709d61d4429986bf0f3523a602e820f075200e403848e59c6638dc3d0c7a10e9b1ef43a647d7857607c43bbc29506b51ce615f86108e3f1d2c3e387768e3b08c4141871d0f861ce21bec36506f919ae2fe82c30c210f9e15d82c102fd0f8e1f185c107cd0c6e100807083e717dc18d866b04621f5c3d9871e8387070c29241ed83da0a240f948e191c2239447483f711d5239e162861091c30ff447383f911c50ff61fe840311c138fe02f80848bcb17943054e3d80ce093471dc6d30f8e1c8a71cc7c50e1d38de275803106dd38d603386bd8daa1af43a6836e9c6713ac2b04e318f5a1e0a717c4f306dd38b6279803706dd38ae01781d900ad1c5e35f87169c53153c1d14199806e0dbc0cc8e278ea21c0e3c587029c4b10ac2e94e238c9e174a388c7c70e2138860238e1f844a01ea70ec07b1c07380c3884e1b885e0e8a6ffc0331bfe019a70cc03703a6385e02280569c2b153411181f69c2700dc0ea84ef032d1d563e287549c23151c2b04e0f8fa21cd2706c70f0f8a1b42705c04700f5382628789589c0f1f1436e4e058f8a1ba2701c7c70dbd38063d2878b0db137fe0cb86d50e031ef43804dfd89da15826fdc60103860a826fcc3290c560b526fbc3b7011137d60e185209be702741f84df1809e0dfa0d1c4db0a21066e0cd81a30051) (q (ReplayFast.packedGroup 6 0x5160a2808286e300dc27983709fd7151c3724fe9808e01e27f3c7590ebd1e06772877d0f0238143a680c500060db276bc3af1dad3f962a381f69f5f038c7d780de9fc70e9c083806e9fc30aa42fa4e0b8456382a387c70f06dd3f7e7e5865c9fbb1d943be462b88ca11842f586210ba50ca631583290cf1387670e8f429fb708240384fd99c620e2a7ebc3f706e93b961ef8ee48e3f13cc7da440b86da1c7c2054e338a8e38ca79ac0831e6a38fa7eac32505a508e611c823b05413f4e0048e149fa305147e7c14705413cd61958f349f9b0f541f94f519e2e01141f58f509f9704fc1d180e30c5a0b4a7e4c11f01113f1e091841d01893f162a681f69f87012402582a09e2b04fc78a4fc183723c942044fbf8f8e127a7dec01d03613eee701807c9f4b0d947d24fb980a20a827dbc12500f13ed62a285609f67153c70dc0611c353ec623380e31f5f0c9c3124fad83b2385a7d5c6bd00c93ea6110807a9f4f0ea4107803900e93e962a78f3a9f470ea47d0c20900e53e362f48f8c9f3f049c03e4f9d89a21192759c3b71d6538d601a84ef1c693e6e2a985510ba53e661f583749e8715340c28f429f2f15347518ec10ed1388e1d283a308ca154c7114f959c96174c2a983a29f2714842e683f09f23073c02b4f8f831a14541b44f8d8572183a7c5c1ed10a13e2601281ae84ff0ae413f4f13825e02223c5c4310ba513d63ca878b09e93c4632786431c963c442e94ef39de63c4c7514f87824e01e23dac6d90da21c5c70387b49c1b00cc0c2806b1c1a38527c2c6d100d53e0e194862b0cfd137626e85208f2313d43c887609f0308847054f7f84561f627bec08300920a827bdc5ab0a0d3de6376838a9eb710447ad4f779d8201927b8c4ef1ee13dd63aa87489ee713bc1b74f7186de143c3a4875506ed3dbe23e87890eb53db63aa86c69ed700c43a68e5887a300e4100806c81230f440484f698cde125216ac62f05a93d9e70380789ecb04c407182d30c4a17247b1c5bd1ec30f942334f5f80fe380c0fb4f5d830a07da7adc4a3088d386e1d98e1a9eb318d42b14f5784423d5436f807a9eab151c39b4f539e7a0dba7a8c6c70eaa0dd27a7c3b71d753d360fb8f4b8e321da27a4c03f1c3d3d1e3d487949e8b17241f94f43845607da7a0c563071211223c6c42f0f19391672285ba9e7f1ebc2c24f2b882e1b92786c50f06ed3b4e01f80549d9f00b40324eb3846e38fa748c03f00f1396e11b808690170ebc1bd47db846e0edc04347d9807e01ea3e8c3b1009a02223e5c067000201ea3e4c547044207e23e3c62b06520b4a3e2c1271cb61ef600380788f77011c1ba47b98762013404147b79c0e01ea3dac07b001207da3d9c3e906e91eb60168f2a8c3f0ecc30f478d87663a42334c3b71da518261d98ece881317e4405431b80ba0c6a1fec40907f9068e2fc81a28a2717e428945118bf214422fac5f50c11199e2fb866884e317dc333425f84be09c2312c2690c491d1e1da8f0c8e7f0ecc759408b8e8e022a360c73f0d811c6639f87188e0b1cfc38246f18e7e1bc2371c73f0dc51cde3e38736801b1f1c00646ff8f8e1bfa210c78d08411bce3c686f28f231ecc3c847a98f961ed235cc7cb0d711e3e3e587c88f171f2c3c7471b8fa21c6a3c3c78b0fb51dee3d687d88d771ef435d47798f7a1de23acc7bd0eb11b963e286e48d6f1f1435b47678f8a1ea23b2c7c50f0d16ee3dd85ba8ec71ee42dd47618f6e16ea210c77b08410e2e3b2838a8ebf1d8c1c547378ec20e2a373c76707151b963af838a85071cdc141408b8dce022a35cc6e50115003635c800c8d831b0400646bb8d76003235bc6b700193a5e030805f0295390607f806f0722037a401c3d5100509062ff82409bef1804720465d80c21972473c5fd11cd17962fe85e48e7317f439c41c38c02070a070c06101c1037603080dc81c7018407140e580c203921bfc36506fd0de61b283788103017c0404df580be37da044c05f011137c61b28df08cef17fc33b42d984d20b6216bc26905ad19fe2ff867e8cf317fc33c40df80c2037a1ebc36707ad01ce02e807280eb017403a406d80ba01b2306c5fd0c19182e2fe860a8cfb17fc33e409184da024213fc26704fd148e30085228a4f180429345258c0237d2290c6010a41138e300852486f70d941bd436986d2138a041c05f010501c602e807080df01740374df38c0637ca1fac60307e90fc630183f0810b0edc04245c58b8a3a5a3c4c7ad0f113cf63a586c89e770ebc1d14e4b884e392a79cc38d072e118279bc23303150d0e02f812f0cba05f400d808d06860d440408f3584660a823d7c78b0f5d3cce33285869bab0ed421184cd1ba93cc601a84f31c693cbe36486df00aa01e4053811f02f53a9602e83a71d493cb62a285869e573a4c02a8f29855e1b0a793c3b30846133424b4f2591d60772791c36f0f421582790c3fb00a93c7e01a8f1e8d9f1cfc3674f1f80ca1b6e36d873f0eea0efa78ec63b08913c6e0228e929e3302bc25d81629e2f011478141b583d20a820d6c1b5002a06b2042c05f009608e40424f15827a0a82725c4250ba5338601a8e34974f338407a8ba699c32ecc0778ce08ddf1c5c377473b85061d1c39d46eb8f8e1baa3bfc1631c961dfa786c05f085e05047864f138d921b4e3e386d29e230d9c1d14f0f8676) (ReplayFast.packedGroup 6 0x158a3afc7cf0e0d1b2e19284e08d431d343af42bd857e1a847314171857a05c43654e41825e03fc720806f00360e3404146718ce204ec24d5125849a0aac12751238222446a890c10700e9447e0c28e149d2700fc0ed8e928a37146c0c5511d9f52426e703909aa23700e41058074a0db153483651198ede3ada87fc04521fd445e1da81391d75445615b827a87ff0ffc12650f1809a1dcc87887af0712160a889c0471e1944462a68f2a9dbb3b74224510f8b9216f41f2510d874e004c03a439b873600a2885c23720d13d9e7b380548f671ecc24f5109801e01b2883c085200d441633288b49ddb003c7764fad805e3eb2881c7190f61440601f90ff877e406c02b4e93877e406c7494f6d861e1c7270bc0451c2e3db478650fd8e2e07ea87dc10b040a01b287cc2cb01e60322096c08d025a037a87bc10b00d9430e2a690c2a1eb13fc27c85d2a1e70ed404150f187621dcc3b587af0eca11fc23d811f07d202241bf821d0a1a16221e1c4a5078539e61158e78a1df0adc05a50ed837243ae26d8512a00b00c43b6876b0ede1d2c3aa8e61200a0dba874c4c5015e42ea873c54711c943962a2854b0f213b1e8328ec6a1c7151c165838b0dce1bb438b80c91c5f002c83d426f806e38bc3a88717093a13cc0c28547033241ec2b2826f058e18cc18450e18752084403950df866a094286ec41701da031278ec0f90952104478e50db8a8e0f043cf8560a1b300c41b641a3a0a2068a86bc3a5073a15ac23350d5808a0dda869c1d300ad1e0e1b6878308894346041817f0092012c1a350cf81460fc2866c12f0f71432e2248f779eee1e1280cc4230996406218ac31503f5432609c87b8a18f05043dc50c5898a39aa7dcc04f1f714136083904ca18719942c150c186420534145835c9e770d9479d50bf807e3a4436e90a6a17b01341d8837aa17700fc85cd03d00a93ef60078fbca16f047c6fa50b5804a06c2859c4b3077942c625083bc80b7016c36a50af824e3a42856c64f0c8e33724a4c3a7021a01ca197c32f0cf925161d3811100e90ff61f883fc91f323e44a288f705ba23ea4a2c8f905be0b8c49f493d84ce2524856894305ce23da47cc8f9127a0ba44a250ad92920b9417188fc929309a41338949127a0bbc47c50a184d2099c85050aba15625444a182dd129142ae855894505ca24fa855c2e105d624f27a9c0311ea6429a04bc09b012e00a2854ce6d0779429e01880549cf300fc73c807aa14b282c01f89b4a147043c3268462a143043c1a7864d0609427e50d8a1320ce26a284ec0e708c5426e3b583be8f8b381470387c48ee31bb43b84fab806a3eaa84cc04720c5425e050802897fb18042ff859a93232f042798bfc8fa7184c4c8863f0f1f1e3c3e9498185de0b8c4c04fe189560f0a727c1db03aa2cca4d0c5db1fc1266e2f687cc933300d47274997805e238601f8056880303bc03443ff8e4e40421fec8e107fa10041ff83fb133510064cc840513410ff620383fd0802265a84ac5450dc9120608f83e90901424e81383c0a1231db41df508f88221cda772c41701da3b92234c04706ed118e231839108d14236195823ea11712dc1de508981d201a2821c0352085421e332847ea10b044410280729d133a24035508382061972840c783089541fe16587690e3207e283ec36d0f06111a7b2cf6501bd41ee2a381faa0f301141ba4e71896e0f7c7385077806a019283ac3b71c7d41ce38687609fb70ea47ed470b837214b40ef460f8cfa19dc14385bd0c1d188e21780e0838b00a474581c505410d0638583408c43188431183a2a0e3003c00e81b2a0df08ec09b8086a0db088c0fc506b874e04342305069809a26561d88e3e9323184c13849318d0e0c4c19e492f932224c4497852b125926464c885310a5e263a4c8c9950a5a2642833ce3720cb1d343b783bea0c70efc815807a9d8b10447624ff9824e10747fc80789f831b54369874d1c5e3f041b7506188460ecc1d1505f8066019a82ec04520b73c3482cd017077d415e1008074a0ab00e475350538dca1e742b1431b80720c6a402c399100a12541978678a0a3061c0dd81f69f830114364875700aa015c1bb82af1f813ec67d880dea09f04e40bf434382060d0a809c423202541362148460a0970e74230504989963da2823c4c5207a3c0a732ce650f494116016904381ee0192820ce611e2d40fe2628f17207b406c1de503b821a3e8a81cc42901c53da61d98f689ecf3d9c3635037871638c422242f985f206b281ac3b50272020a819c13902f940c62e68558a05f12fc090902da04a0ef2815c6e30ee940a620b90278dca1daa812c76b1c0e3a42811c12100f11c162a384ed0ac2065c38287a6a0431dac1dd501f805e3eb480ec3bf20371b3c3ba46b9801a1ae41415005a00a0dda6ffc1d91bfd4066324845e832f06140cb50178eb21dba80ace6500c9113676e844ca0270ed424b50118ee60efa807c02d201b0efc7328066a017105c39b500982721f6a803c7db046e39ec1a881e504b940162968e16a007132c23250018442381c71c8e1f1fff00247f24ed786ca3b5a7fec42f02a13fee0188e589ff31b8c3b44f3f9e7e1b9a7fbc36f0e071d443a987030d9e065c7fac00900ad3fce0038f029fe33de40644fc9843a3f22713ce27032d0c5618a871c9fdf1b3c02b4fed9e6a))) (q (ReplayFast.packedGroup 6 0x11d623a873687970f2c5c5479589ce13c401883bf21fe1db43b58e5f0e961cdc3aa856321b20f2430a90d50f521e5420443cb973a0f2c10e8abf1d6e00c43b6876f1cc21c448268fe487970edc5ce90691c7e00f42bf83cb23be2e4a1e5c9a713462b241df85470eda1dac3728e5f0e221d547198e110ac60dd41bb84f109ce18541e551df806240fa7e7c74b21b1068e3a58e2d1cbe088c71981a28473198c2cd418b847237d40c58fcea3bb105c84a51db896e105c81045678ea212742b3458f8a8e3844791879d000a38e47f240278362009c2c751d989e61d028ebc3df1929475627991baa3a713141dd876d0e9638b463e51d184ce09ac0d851cf9916332c8e3c0371ce11e4e133826b0b86173c28081b083bf0efc736913083471ebc39387111cbe151c7f281a30e6e002430d91c70b0d068e2a38e111fca09348928009030e077c1bb87070f26068a8e6cb99230a2e227ccc0091f31472e393861b09661ca28b6c12322d9472615781dea38f11cc1ba43cb879647167a381a2a387151c7ae4ec389d6151c76180051e45470688c8e2ca37f39b47164baf975e46f68328e2ca377151479151b99c5a2e323c0c3df082e03b43c051b7882e469e07990e29d8738cc7618fe49d0b12cc74251198e9a44628ccc54d234d45b60758ed08477051c11d87d09f6b0ec48cc475f876a05048b680e48e1718dc2b1461b8a8a1ebc393849d04463ed42b185870b0a093412791250c361d7c38551b1882e46c28dac21d20d1414e2a29052a36303b42235121a35e328a876c3a72241436e11d81471be923ae2a388ea83c742543b541b583c606d2475d1b123511ca6111872921b6093489290ed11d61c2a8d9c1070852119a28cd1850ed5062e28c818a8e3f088c38f51b19d863d728d7c0eb21c546b619a80eb0596093c0648720a357082c8ae5073820e1ec621480e08e3f3f14761871e8e53088c2a28f3f0b0a106420d87ab0f62397c38887290e3e158470a9125049a13c4273818720e6077a8d4c4f30ac142363dc908d20d1469e1118584a34b0cec128514b874e452a404c33902bd201e403880918b93e260098f889f2300f47c88eec8f7f03d43df51a381ea03ec6994145809205128d0c1411bea006c072519f8bfe180c09c849ea33b012c79a519b809a1ee409a8f34a3331804301804d06fd465e09780e0a32b0e9486b857ca32731c407d8c6a9ec703bc5764625825e10a4081865d01c2006c047919105a618947b150fd806a03bc16590fd00d5464611a81370101463e20b84111625463625284bd16e1350e6a684b11a85351625284bd1a89462e27781850e814626300837e9f8b06147e24f95874a3e52802c0452009461e8a490b2a30b10743725183835a41c412a8e3ea30310442a686e49e1b0114786517f83ca4572681c4170822340a8bec41d0246031a8bdc26704d20c228bcc26d04d2038a6f1c4b30992378a8bbc4b1077945d61ef8998a2e70ed40a08082a2e3040c097916f8cba45b600d80828f1710cc3c551678da6459a8b5c39122d30e742be4e659cca410a8b3c76d078545967188ec4a2c70efc38c8774a2c30e1c1be515f876a04e4043515d84ea06b27bec38d073215f273dce7b1ef9456e30180a30541456618180cf06150d061598340a2af13bc89f5155874a19540878e74a2a71d9c3b5515189a605f28a7c36f1c4f39b41e14741806e389a342c6870e8117b634285ec9f7708ac7dd433d8d220cf27b8c0371ee10aa60188f02829f0aa40a750f9882e43e2338c4cf0ce144c601b8f72a24700bc7b9408b84ca022a333c3a92261176e15485da8c370c4c3334317862e186a876c52d21d9428e26890a2a10b0e9c842506f876e41ba3c6c1330f191026296840891970e9c891409d813a3942401c603100523262a681fa914b23244528691119545362a68260a29710a479d51499cda0dba87ec6d90a9a43f2130c26104c607ea8a3c649074a11928a2c33b049d44de32a9136a28700d480651418e2e41ea89fd06506dd44f621d855e88fb104423e513b823e0392843c4a7210d1b061328263007e00c41df86c10ee944e602290a6a26f10a40848466a26b42a47b95133826610bc08080dea2630844038512f875a0e8a896c76b1c0e1db438882211ffe3ea2810d095204144ae06f839701053d6e1ef8f5a9e5f00fc7975129807a3c0a826c0091e053b2e20884489bff06142778dfe86cf0e8c1b38eca9837076c60d8e369fbf047c04140178026005c7ef5025806239c27f8c20f0af91c1601787048bcf179c305470583b21c127f7c0451f31396681287a485ab0e9c82640db81b60b52713ce2706dd34ae0e9803f005e337e66f805699c71d2c72c4cdf8d8e381c7d44c1b9fde1d4a4d0c4110dc9115622a83e2829f176c0a789a08f9f0ea403a47cd859615347f847418c261d04498474580c2338a31fccdf024e34aa2ebc6170c7d0cf615685d705c2185c19e87418e8a18f22edc5db04bd1cb6030805f184a0b2c60d464d821e1932365c0610d95199e34386130ccd0b6619282d88e571954103830a8bdb184c189872b0e5a17b43e787410f9a199c19e84a90c7d032671c8e0503f207d41c4800b01913eee7dd8f428c9b1934232461b8c36199a1aec5f10cc10d06190835c85730aac1a081dc84fb0ae42f4827ca24f17c47264e638f3e) (q (ReplayFast.packedGroup 6 0x1b3c1e3cf1719610dde0188e3706da0dbc27884e71962011478b86c90d8e1c443aa907906ee17ec1e38ca30a8e4484165907b083e41b413191c4879700c471684f303a61c0a164c6b306bd068e5ca80278796068c7a0840b03463d0401382c9077e1dac2108c9d192a460464b44219e82068c0138af305921db43b58e5f0e9643641ec8c9d0a8a108438ec3a7020e10a474084668843151464b918518ad0b261648af308330efc3b6874b1ff63252164cc6915e63adc4658423074e10dc1da846b0062017c3b6876f0e221d2c73090d906de13c4273904d06ca0e8c2a18f0307b6002439b8c8f146228d40fd861d059610843b14027834631a40d18f412006009c16480310832461c2798c7c883347046aa42c983463d048018027059200c474283bd0a8e1db420c908f192910667388d908593232c80181a31e82009c20c804d076e15fc03b8efb1d6e0fa4018876d0ede1c447308779192e12cc16444198e3a3484692857f1fc2151c52f8a6100621db43b587110e963d543aa8e3706de106420d90d509e2139c8e2471d8afe348c75b80311d8e1db43a58e2d0e3a353a691c57f031e3adc0188ec719221c76018876d0e960dbc3b78e610ed61d5402290d52272015c204c409037202b479244fd8a8e1c2a013cf410346009c205d1d318d1062e10e91c2804f400c01883b71e82068c84e804d08163bec0138e711a45009e2a3802711ca349a013c05f074e0d9402680391d163ed41f684231dae0fbc11d83b7036a13f40c58277004e41a2205c04d00620edc77d83e90e3a131405791d708151c7675b88cb07d200c42bf80770eda1dbc3888e610ef21314164cc8f146228d40578f0300b21034004804100863f9483d82b105921c7284ed003034631a4826d1df1921400e0d18af29feb18b416b447f8246107423f4f418346326a77dc37b06fe145c1c34ed18a3e0dfa4d7c0eb134f0b2c8be41a3834626bc4d38e45a37a319a719c9db077d068e1df81a3134e1db4719874b1ff631c2719c1a3134e26bc465876d0e9643641ec876b074e397c2a38f550486103c319846708be041c6358c530c6e461463d84cb18e5276e3b6874b21b21dbc730876b0eaa276a498d14d1261276e83c83fb227127063b689bf8e963fea4d7cc77134f068c4df89db13823adc3b6874b1ff600c43b6874b06de139c86c85e10ede39843b987af0e4e46f44d789a71ad92f1e39d83c90b7527065e38e3303a627043a986cf1dc538ce3d28d6a978f1dbc7308bc70eda1d2c7fd8d6a93b73adc0d18e33137e3914026876f1cc200c478180090eda1d2c86c83d90eea1bf43888e5f237a276c70a8c8c9c8b068c71989bf237a477c6404e33937e38cc0d141959fea0652719ceb70ede39846458bc783a63b8a4dfc9bf1d6d2f060c68368937f2f044df81a300621db43ba86fd0ede39843888bc7015e1314781805900123f9410e824b0fa2047c0b04bc780621db43a5836f09ce43642f0876f1cc21dcc3d78727134e477c65c4bc1937e068c75b8031135f1dbc730876d0e2202bc781805900123f9410e824b135d276e0578f0300b200242a38fe50ac6087412586331bea047c0b0815b094242724dfc1a3137e276c4eac9d5077d2ef6286837c93b70efc3b987271196336c65589d9866a268a4dfc1a3137e3adc4eac76d0e9627067fd8cca937f068c75b8031119632ac19a87730e4e093c10e89af8eea1bf43b78e61015e13147818161007a42da0d1c1a315dd18c6318849a9357108c80141a383461ca6580821fa37a2bc20d1cb01043e068c75b47098c76186e2a285628347063c3b687730ed61d540d1861a8c63198c10e85868c37151c318908f0c362c0a318ce5f1c662d9c4e089bf2395068e465818f0eda1d2c38881a307b20db40028e151605068e2a3876d1cbe158c3198737081e38cc1d3876b0eaa1dcc393845f09422c0c31889ab135e068c394421f843e3ada339c21d2359087e10f8b008c6318cc57a8afd0c6e108c58284cb08bd087e10f80050c61157631d80f91e8111161c4874b1d7a0dac2ae84448c631db438885471fca41ec39b821d058e103c318840f15f6423c20b8afd23422bb2318c76d1cbe151c2b18633058e1dd437e863105960b9c57683a720e6041c08f846509423b42318c8cb15e910ee3398630843f1db42a387370e960db472f85630876185431983c9081e0dbc27385e107b23b1c3ba86fd0ee61c9c0c789ab135e2bec3d483a71196119c22f870915ea039c25083351df6437c0b1821f2391268e111824e8a2314b427ac4db09ea14421e5cb8f173a0f2c5d783cb173a46f45628031134641345e249a3876e15fc8de8ac50062276c4ef82170a8e439c791886317821e5429b85a3177e2f1c02687b906fe1324433848709ad0f2e1e589a3177a2b0c5ce89d513b20efc3b5876d1cbe1c443b987270f5e1d2c86c803106de178427389318a8a088c83686e50ac6093c89285870c2e0b841e48e451261268e1e58b9d134600c45cf904d877e1db43b9876f0e961c9c3d78e6121b20dbc2f084e7134f15143a590d90e22397c111914d1fca07e48cc87370ac6449412790510012185c18685f90792429c3d480a90505268e1e5818f173a269c4d18ad5209a08741df876b0eaa1dcc3b68ec32397068c8e5504d95aa0efc3b587550ee61db483481a31591) (ReplayFast.packedGroup 6 0x153470a919920da414437281890a2618747a345498a9243921ffc039134d06d683481cb2119009e1ff81b5004e1c7c62d858f961239021ffc7950e3e163c01c81b507fd163e013871f036a1e542c78ea70c62105c4d186e79fd61d222c7c0270e3e1e5475381b5134e328c521858f1b0e363c334c3df082e03cc31d90950efa112a2c7ca43036a009c38f89a7194624c43ca8ea70b1e105c07986688b1f372c2a282cb044641b438b8e390e221b9c3ce87ab081e107412185871b8a18dc33183b50b1e3732521c1b5004e1c7c4d389310f2a3a9c1db8087043a328c8db8a4293ab0f7c4ea4a4396aa151c16581f90e261d342054931836a1e5449883fe934738b47fd8b2c9263009c3ca871f036a269c65181391d4e24c44d183df082e03cc31d89d5a1023fea4d1cea7197524c65ab8b55083a469a3cac1b519811dfe3a48ffa8e3f06d45ca4703a12a1d22334d0e3194518c65aa8d5f0796361a1ffc3ff15f11066165906c87ff324c1e58c82836b009c318866900620ffc0da87030832003c01c8b09206a24c45308cf923aa339220ccea7036a1062381c3b70e06003c01c8b09206a38fc10e89a318ae1dfc63e4703a04a3a9c64a41b587fe06d40078039161240d48de8c87077e1db43818c54836b00c473881b507fe1c7c0da8ea707fe33341df87730ed61ebc66383b50272457c10e8f2d212a16d4331840f0b1f133c24d41b5806239c47538e4107fe348c2c7808520de0edc2bf8ea71c8246f40188d6915622aac5568aaf1a1239ec145854721ce3c8c3ca8ddf09ca36bc0da804d1df646ac1f88d9f09c217042e482cb0cbe22642d18ed88b1f15fc75390c922be0e0410e8597116a17dc2a3858f14861e5465943ff99362754007803907fe0efc3b6874b21b2473c1ec8949042a428c2da43ff876e38fc10e8c8b03a60ffa4eacea713a924c66aa91d51b2d1c7e01883bf0eda1d2c1b784e721b217843b587730f5e1c9c0aa8e411d4e1c7c3888e5f168615148c28a5b12612d0e3818d0c9613003c009812f01fe44aa4e0c54d2051268e4758d548f67151c791471f93820f0a334c0270c6219a4580871f16861ecc0078039206a2ca46928b3e8f6739047538b0923b62cf238fc66916021ecc0078039206a1c7c7f0876d0e9638b457847b3960219a47208ea71b221ecc22289a28f6739041da8139219240d48af803d00961eca4cac3f3093d1ece10e823f065a265420784170ce22c3458c87b31d5136467538e41160219a45b38b110a8a36444fa8b609b233a9c5808669076a04e48649035028a457c5a6803d009608fc143832d063e1ecc1dd84a1016a05fa3d9c76d0ed63d543aa840f0f65353e255841d2041348e7f0876d0e06317246ac54d204e3f82334c3b7160219a40078039206a020c71f812f043a348c46a4d25a37e3f82691c54711d62c1c4fac5191fc119a67208d230cd2463c4fa4669a2be08742a38995081e105c3348b19096e3a747ac49958a8e3d543728f4d0eda1e743a48005077626541214d239d4e2bea530c41d09561b3252fc41713eb12dc366c6cd0775269e10590f68e3f2cc438f8b6e93472dbc5898b610a8a088c20b91dd1e9a1d243b59053000a0eec4cac43d06d9236630185ff093123564758b308f43088c2a681851e9918c63188b8e8eff151c20e86a11c5918c63188abf006239c45cb46ed8c6a090a318cb9d157e009c31886ed0efe01341df876d0e9600c43b58e5f0e221dcc39387af21b20dbc2f084e702aa265410e8b9f1e5a17dc498477f97261c567198abe8ddb0efc37689db0efd1bb61db846b077e1dac7198b931df6200c3598547239918c65ce8abf00620efc3b6874b06de139c86c85e10ee61ebc39387111cbe1dac013815513b61dfc38a86310dda0ec409c84cd08461f4424d821d0cc63cb45cf463197ae2f741da8139099a108c2a2863101111dfe0268b928e2b009c55f83bf13b61c545cc83b7004e04e43b1c4cd08463bfc3e84715876e2f5c09c84cd08463bfc6fa4703883a3d52376c9f512622fe2222c3df096e3f843b68445211d1b367aa876c8d6704bc84146af8ede3f821bbc41721c5068e18f835a804f009c0d1837719251a761b785658f4215922fdc1831d290dde637837715f233041e58c83015e02cc3768ca3066a32f42fd8703197517ee05986ed194632f419a80af00620e9c35986c90d8e1b343a586fb06da0f642fd8c5b0852041c16a84670942135c34e86af02c223642a384770dc917ee09185fa8d670e9c6518cbd066a02bc0188f031e2e002401e86b318b610a40838cb107620d94651833500be19cc6618efb10063f2c06f46b381d61aca376c0af11960f8c37646e981d6269c374916c8e0712a478e80f90efd1ace091805502b6001c37b86eb1f8d19ce70a8ebf13450dde6378cc115f20ddc1e580b3190602bc33983e308161d3c37d86ed19460cd477786b28ddb082c65d83df11a91ace78c8cba8ce700e47f18c5a86ef2be41bb8cc08bf703ac0ad4377879617ec1bb8c828bf7102c3a78e311dca32ea205cffb19750dde05783b50062017c1d384231196328c19a80eb06ee0d941d1854308161b243668e5f0e961bec1b6816307b21284740845e8817232c651803108163c0a210c21d1fc9102e003800901d60b2c83d87150dda030c08f86730fa10dde01883770ea6)))) (q (q (ReplayFast.packedGroup 6 0x1b5c37d86d51cc21b6438b854704c23cc42718249153a152a118c1e70daa398436c87af0da200d40ff860f0b5e3e440d68267198a08c42d28cc28463290465e85470f623c54861850d1e6d056e01a8ce109ca019c36a8e610282047c03b852904920f8428d8ca301ea00d403386d70df61b5473086d90e2e3cc405782a91dc60cfc0ad800900860aac19981dd0e0e1c6c118914d21fa29642a5451b83ce07fc2fa8f910a360f1a19fc03500ce1b5473086d90e2e0cfa2fac1ff0c1e06b41338a411fa1152e07a80af05523b8c0ad804100860aac19986c289c703d4770440ba286062c63743e1806a019c36a8e610db21c5c10e833f9fca00241544313859641ec00580c2861f38145a1808880ab450c57c91430316303401a8f310a5209242d28055015e39ca02aca6314ce015469c42b9880a39aa156c6631e021a2c34688bc838704040bc418b8316169c4bd418b8fb20ab48af818b038600d42a38f2309d60ae46eb42ad855a0c3c0ff818b070e218a187c1c303161f6410e82490a8e00d472b8b751b4603240338d1107c204bc3dc8dbe8573268c6f542ad8316070c01a87a2831714a40e1818b0fb209242d7803516fa151c03383e10da2370c86487b91bda04bc8c28d1683872d743ec82b920d200d42058545031605541248d0707060d5c2a5831305b607fc6e2894b1276070c187833f12b23c8c3a1858109e21f044ae869f12b60ab42fa43138fb2457c01a840b09c604bc043838d0c4a450c1898ca289c700d420591431b9e328c3bd8d048627373c5848dc68573062c5ae8d0706ae1f642a5818f046608742a28155049200d412982551e4613942758eed206a1eac271838312b224644a581b905720c3418989471f0625723d5c7d90a96151401a87b90f5604bc65480c922863412683c545006a3c8c27591431bb1152e6708035201a152a5aec5af12f52a8655091709613460407d8f8495430e34312497b8316450c66247ab9f6a0ec40ff8f2309ca460c8bf826723351dfe8c0877e8c3b348c8dd418b8316450c3d587d90c3a00d43da87db025e02145508a9f1a0a401c2a381ff16111eae8a1818b0f56375c8738b5c8f57062c8a18035237613ac65f47a39aee1eca3bdc41d01de438a3b3d005077d1a5e31b861a8c1f07fc8bf46058f5e40422a0c4f30d39062e2d280350f661f640c584e50f56079c68383811b1e37142a08d912286328c6cf85470c6e3b243ab45418fb2062c0f384e50d021eac68383811b1e371401a85452286328c31b8e890ac61e743d187670ef632f433285830a1a15043028f8d0c1e1a5c174897a9b8b0d2c7004b099612328a6c7c68104a608d412b81ad0cfa252c7c6895d0d16256a683c7d9006a0ec47da87b920d204bc09b821d04a608cc0d682671cf645fc6c78d911346341c0648ca29b1f15148068ca31612316a3d5c1e7206a457c1298eec831716943ec87ab1b8a363c0c54dc5806a46ec27991431905365e129915e9b1f1f6412990688f571f643d58d970317363c71687510e921d3438b87550ede062c6c891771b3f2d747f78daa8317062c8af4d978fb243242a38d91006a3c8c27989a31acd36465218dd28f571eac1c088628f5700d48dd84f30a8a1a043ec90c90f7241a409b821d0cfa36443328f3312ba1eac12b853f1cbe254c4b786910c3536468a18d609b1f359c59a8d5d13b63aa26bbc4f309d635da6b1cea301f6459436b49c78c6a186a225c49d0c350e2e1c58e3108951f6677387d9152527164e389c5054134962a2855e9a4713cc2758c8899f300fc7b34b43823e030a0f1c1e3077d2ab607d8cce8acf13cc2b38e2c8fb31f64318d1430c611f6655691431686079c6628af91d4633e436886371c0e328c1a581ff0fb2087412e4cf99d461b64672c49d0485015602a8ea29687450c6064b098c6e03bc7444ab18eda397c30d4aaf8e9a1dbc7544aad8b5e00d43da8a93806a403465f440b89d646ea02ac03f0da21b547038e6100f201ec2058054947f060404c817c9477151447249a785d621723dac5471cad1eb611587638f6a019a260c0670db21b4438b8e0709811cee73783be89833ffc03d4421806a0f7c07d8e0e8817024c18c822d0f590f8601a8fc081930b2c07780c91f090b3e14480b4859b18d426041898bee17e42c141878852042423240b19f6a2a4a055d0a92261009e4d38c93134e33044d38189076e009c210803508161d8c0268efb10062be4751899919c21b6436a83e107be0f6c27387171cc228ec51f8cbb0d66316c83a821d0a8e3f940fc8009030e0b3c16680550b7602c4055873a8ec72be475186d119621d547f78cbc8817108409c89a703120edc013803500ce1b543a68af9081637541f48763006a019c368875520f232c20c4c02719c2009c4d384eb09e2330c57c8ea313322ab436c86d107b60dcc3d78717147628fc0c44aad806a019c4cc86d10daa2be46588aab8eaa39845554421934e1084660405b83a6016c82f4421804e00d44d380670daa398436c8717155a2be478b8f03196200242109068955b269c6374aaba0f2011479044a989523b2a52dc2cb0191290e2618e6a934f450c01349a3895639aa498c70d03b91ec665e918518b51e5608187b08e3f040c21491968c633cc4641461d99c2152e27984eb1ac5144e08984628837152c20d86e48313) (q (ReplayFast.packedGroup 6 0x8141378a2e82bf175c0908796824b28ac05b8a33051e0a4c1348267024a0c4405d814907c2273409087bd0f9e081c32a83090606039c198834d140613240af86f51c0e1d823e7c9e305961e5a3dec121017627bc076811510491e5e134883c87c303a41f080688ef3381c70287bc8623049451580b706211d8603e822b0b4227fa386c28f052609a413680dd1ffa45e2188c311074a09a413689d1140a289403083db0852039c072811f00d21b447038fe900fa28e41158fa5149d0c464e88e651489049605b8a2b146608244d681250622291426fc4df14490c461478293017605240928269140a291409083110e1a28da092c125144a40bc502412584d209b45028e59023e04943afc0e5085e291a386c2cb12290cce0f38332816f28ac05b90c513a1160e1d28fa4816f160c5198269016e08dc7599069001e1c3423989c323be2a52386cfdb0b9e170c148828f050a0a4c1348a25149a151c3af8a45210a0e9c51b831b059614243868a2e8ebf40a43d2470d89e6225205bc269016e11cc52340b7850a0a4c05b8a25149e258413489ad148a02bc84288170baf0b2c51b458394660a3c149846b0b0605343ed87b9149e0f1c51c45839466160c52283c30eda1dac36985d713a21c347ed800f1d664604527470d88220a44147828505263d5452645d7a08a26b22c1c3db01ce041c25989ad13a2399c76744df820e0f6a239c42f0ebd107e08483da8837177c2eb440d84221f3a1edc42922f10c460888655042245ea158c03500d643f4368800b03cb381487c41e1809a0ec47da81e103ca3f4404142ab89be148202cc2ab1482016401880551d8e2e6a02cc0590557015455f405994820f1c02c80bd80aa2e4a02cc545006201548de83bf0eda1d2c1b784f109ce273c01883bf0eda1d2c1b787730f5e062486c87750dfa1dbc3bc8e610ed601342948249098a02bc15483db00b2010c02086e506220ac45cc9173171202f420f81610ec20aac49842b18dca062420d87610f2e1c3487581dd0b060ac4239840c8623058c0ae82ab06221b0a520c05517291e7e24e8773211502563cf869681170254045496193821e9228dc39708cd12a620e8f7922f90f1e28d8aef0952146c1e3804518ce31dc7b885ab18e912a6254851b078e3912225c44b0ea1146e1e384a90a3625848ef8af1006e2c0457f9135099216b4582451b92c2146c6df496189520f1c4b049c7897e18ec55883ba92c3477c10f43c792c223a452083c718ee2bbc68b8c74878f29044b084a911d231dc18d83a718e2271c1e34a4192c20c6c1d38391071a0f4447484a90a362c0457d8545097e0eec3b6876b211e1d548ee8afd15da29048b983e9007a0dd228dd1df095312a46838c828953258447484a915f232fc68b8cc0895312a4272896106360e9c4748af919763304018836f0ea21274688851a948304140a08fbf0ebd12a64b082010072079c199831b074e0f4407388e91dda16bc6628a4118de32ec6608635095232f48b98da30c1e045a4b0c961172a258457c8dc3005a011478280669b8731bc4b0c9611b86367c5614dc3a3be25845c54da3876a3fb24b0cda312c200d481f8dc29bc719544a54dc3a0ba31d26d1c0551b4636fe2d58b009b4700d481f80550b5631da4b0c96115fd367e8ef8abe830f0e940c349c79d621e7c4e346af8d5e3fba3c4c7af21851d6e1f58fef0cca1d6c3c4847a9a0f341c57c80451ee233042d58cbe9b2310bc0a080de9aef00bc6bb4d8f85962322166c41701da0b326bbc1d91c2d34962088d1d9fce3fba68bce371eea3c32688c6351a4923de00581fc802f0e9c02f8fe30852041c00b48cd919a445447b4d07976e320a254d1810efa12a2670c0e900ca1b4c3b690b298f700cc03546af8eb21aba4b0d00d0002416a4a0c9411236064c4b048c9830a2322377c6ef018529365268a4b054105161da8144976f00dc8ea470f806e1c3c7e2496b881e3cfa4b4c4bf094a2eda48ec36d07be2e5a297c969123a14bc4b54a939526443c79c41c3825e070a5bed1810ed5114e229857c96eb0d5c268818096d3392407780fb18b9252e01a86d30e9601941b7836d01ce252a5a1c423074a132c5a14b5d81ca037c08082d2830f19540c34b438c923b6a54ec4bf1bc523f617588fc95270e5c1c68f391d5a1192130c26115dd29de52e80f714ed299e7b18af4818f030c063800b071207ea52cc035201a2962531c3df1995296602a8cc092f7049c669495d83ca078415047bd82421ef486e47c18f822a4a4acc36f06da252e27283d923291f062d587c08393064c42e41c5838a0724150494781ee329249dc3df197524667388afa8fb302bc63b47c18f820154660805505722c023e0c05518291ec6103854a8f5746345b084b116d11e8e0c290fc8ef700d407d8f770c723b1219fc54d067d0ae64cc8035057239ca3a1cf3d1ff51c6e854836e8cc71d4c3678f028c6319541d2857c8beb1dac754454b8caa465228dc5af1989138e34b879f1d510fde1fb87ba8817019c1f0c6d31d710f1e2d78c7a867f00d43d6433384ce09ac0d5426181ea2bd20cbc1d9032d08c64758d1c80ab3b9c8a18055197d056e02681e10a3e3cda02ad14315f2015420586312286056c1f087d1006a019c36a8e61078d056e01a806719c21394294815b0462328c08f803500ce) (ReplayFast.packedGroup 6 0x1d541fb47eb80023ea23f3c21d04990b3e01790d2831b063428e82ce8fab074c4cb47d3844a418a3e7c3bf20363b4a3a1c7431c311f2e7a489bf0dbd1ef631a863b195d0fe64aa895b07f2255a3cbc0fb18f51e3e4c884eb09de2f0a0a9c15307cd16662cc81cb05551de63248f9c8ec700c487444c1844213023afc11d0c451cc634f86788e5f10bc0308365225d1c3610889448de7103c89d46b1820a1d1a355c53b0ed11aa609990828d4b050424d46639ff600c401f86628abb12fc3d2876d1d7a397c2ae46a3820a446a34fc3a5203109ce0908fe881fb0fac7b787ba813709cc07e86f30e61026604c809b01051a0634188a28cdf0ab446042cf8aa20da204fc29b059d024604f80cd0121195e2118f691ca61cfa195ce3f0656020a244c48909060e8a325c3b1233517b607880648bb700e482b453b8de21c6477841ffa0b243520abc1c90ab6007c2e585c304d2099c1a5815703fe043c32b8302800b1e740028e3920f500ce019900c883f01341d8837c85f7074c20f41c994960bec8a185cf0b8614ec7bd81c9041227420e4c53b0bb628bc1338847039221a22edc53b05220a142d581ee8a7723a44e8441f807e337a1a6c1d523150bee52585cf0b860a4414282fb0a5207c420d820f0a0e0d3453889b709de0764429434d88360d3420f801e84d7076c880420f84d6099c01c820f0355107e14882850a5207c42e785c3051e23a41ed8507135a076c429859f09de29e41ad8a73066e213a1a6c291051e08fc1a6906914721d9c4d6441ba28627421acd02b1c150bee17d8359135a38cc51c43db821643821acc291211a0d364d6834d143a0bfc544434d877e1dac7038f7f14090c5e1df902b1e910c268808a0485f70bec52542ff807e447217dc59d149109c601889ac842f040c1ed41b18a9e0e94830415784d2099c1a581ff060103a61348267040a03a20a7c893110e0b9445f40e986960c0205bcebf0499007e05b824901d2009c00f80b7029e055c11089cc82af055c50481b10eda1b4c034908901ce1c3450341b182ae3adc5044157816e08840a7c01f016e09240748291051e08f442d8219029e1c9c3b981b10d020f1410b82db016e092442d826910e2099c4378285097e12cc0ab887305f61a9443e887f08361e3c18b4157842e1c8470387230da6007c0ac815700d201f44e641b1829e085c39186d3016e0924148828f047a0a141b08873036209c210bc7211c0e1c8c369801f13ae1f2c50441b1803e02dc19d815900d2280a0a7c0b70492007c148828f047a03a442d82190526093c12681cf029e09c40d89145097e0c24559841f029106c605b824901d216e400f8291051e08f442d821704d6099c4eb8a6b141229b42a386950ec621ec015853b036109c607480b704e20cec5358151141109c607480b71576287c0a8d12d0781053e05b824901d2007c148828f047a099c437885b04320b6c10b818f224a093c0a7857f04d221c4186824d0d02168c1a681db1366054443c86a30d621aac43f887b10fa184c13885db0e5e1f520a8c6810afe02dc1348871049e0c3416d885b04ce21bc147829302b212fc184882b02a20bfc337887d10fe177c3e9434d81d2007c05b8a69156e27e450c85470ec644b400280010782055c7af414f8b6616d42948681029e21ec354869f0d6221f443f88790bbe17b412f4309849e055c41d40e98db60d341ac8a2b016e0924034905f0c96039c074841f06120834528464b869a0d6405b824900d2417c0738a77041a0c222ebce9f078914f6057881c86b302dc5158a37066a092429e828f050a0d642bb85d68af700fc7d4453d946e02dc5158249051e0a141ac833510c10d3600f89d086673f5c1de401f816e092400f83330a7a08441a689b51392009c4d4822111d50d3605b801f066614f41088249069a009c2bd434d803e02dc199853d04220a14148824903d606140e9824905220a3c01391d9047a0d3450d453d935a0a1414880b70492007c0f5853d145d15ee50590a5223914f60e98846866728dc05b801f06660a14148824903d609a4133853d066a29740e9884b05ba213229ec0b7003e0ccc124828f050a0d6414881eb00e2213a199c249051e0a141ac829103d6173c2e18267136626d44dc833510c20ccc2eb889f0af61422184c28f050a09a413383010612192c1b0407183a628ba00fc8e9016e0924148828f004e08f402e8039003e3a2c474803d0a7a02dc1248027051e0a141ac807104d2099c437887110e60b748318a1080e30924147828506b2172c2e182210446427c5048a11143a286419a85d70b46196200fc0b704920a3c142853d06b20a4400f8071041e1d7c11e836504d2099c3f787eb0fe61f9c16e824b13722a2c01890fe8ec344b41df475f816e1bd6124802680e300e474680708a7b00e4133826b041606ac0d98291050a02dc124853d03e1175e134826709bf220c44782e511450d3611088488667213c0c9888282bf088484c41258b9e170c1358267040200e41888501036502de51980b7145604940af8a048623080401c833282bf2964188815f069a00fc4d6434d9c0e09a413680791f6e047c3af415f82be2892188c34d13a2137c0afc15f06210f863bc876b0f490d363b587a514890c46522902f1359057e147829301760524148828513a229340af81111196))) (q (q (ReplayFast.packedGroup 6 0x5440abc55b004d05460ab89cb136e26a411281510e41055e018830882a340040e44071947a28cc033801f0392156c2da81572142085c038810d146e28944e886db080101c600f80670392156c2da81511466055c85081c90ab6293c51b8545041e158c2b0863309ca24f410c826d00e226b2107c01f042e28943ce87a71c0e3b0420089d1135a3d240e98a0520aa28ba0abc1c9003e293c5228545041e09144e88355146e055c319861b0f3a1e9c24e8ec10ee642540348439078109160e4801f04d2099c1228a37069e055c18086330416186c517879d1c72447a122c1c90a8a2914784879d0392477484a8a25081e45e2107c1c9148a007c10789d101fe042c5128669146d083e07380690da61db4845415784d2099c1a7830482a328cc0338a3d02a2088c52741518392156c148828f004e091442440678b9e170c148828502a2019c0ab855b0b42167c0e4850711d207c453d860d153e130453a820f0a462a3c7d686c90dfe065c27286f2841f055c03385a102a20a1414881f1041e0ebc0ab855b0392019c2d088e914ea054453d84c1153e167c14285c30c1a0a440f8850704b6013471f85930de5096e0178a7b05f6284a0abc78902a2055c00f89bd21ce2a7a0abc151050a170c0ab85a70c1a019c2e785cb052203a4092865903de140c149825b09da1e4c53c8a730c6e216212dc26904ce222444a8869118a230c12d82e510ae227a3c9c26904ce14c427688971116231c1728a728527099c55c8a8d191218dc42c888d032623120abc06702a20a4414281f105262a143c985cf0b86055a149c285052205440f880670b9e170c47a87eb05261e4c260850310a51e4e01c87928fd7019c0a888f50b720a1414881f104d2099c0ed8847109621343f588c10416328c16e82e5109e1ab442c48c18b9e170c28188c114e91fae0ed85cf0b86007c3f58269109a099c42585cb0b8600e41ff8ea50cbe21641728a3691eb26dc8338a7a918313b442948578d2232ba3f5c50309d6214a0abc4c10a063224279885280cf055c42b806713d6269417f89cc80cf055c42b815100ce07242838a9f118238f2033c15710ae05440338a9f118238f44de406782a2215c0ab900f13520a4c033415790ae055c53d8a0d11ea27820abc9370f1205442d387eb140627ac4d289f90e0a151c4ee8157077d1fae02a878880cf38443ce87a71c0e3b043f5806685270a441478285052613ac4e2485790ae24dc49c8027003e0edc0a885cf0b960a4414785a7046e40243ed90690cf604bc291859b0a8626c44f989f513a526c680789c313ea26c249cc857126e1e244f5805514f524de2ad85a1039229ea42bc6f510ab156c0e48a3c8e171c447ae46f390ae2154295885282af1db40ab8e5f0e16278a283c1c91379130643e8291051e0a1414989c503aa26d2107c5cf0b86083c283426d807247420a8c5a50b3a168c2608789147a24d41368a330ec246f400f85cb0b86287c505854702a212f450a83a7021a232c32c8e7484db09b449b893909621bca49cc761143d24de3b08a168de7151c0a8d1bd078a1db472f8f590ac618dc0a88a0b142a232c508426d84d209b464f8a0d136e29f401f854709623fe4849902d0de6294a49ac59d0beb169401344c18f12009c2fa8a7b13d626f42608a128beb450c50189e1139a269401f8fa91c0e17d247ac2b9136d130601684c091e300d42604899911a0b7444c48c18442284a362c31901261b12060c0c120f512362468f0a917722f445f86831181201e7bd850888870c7c12b836088830c8c33d443d900e10f45cb443f8c523892036c03900d910f65c580ed171106560ca8250874310fc1d08441087a23c221fc937127210fc47a43a1888623ca1cdc3a10735211614e919c9083333c0788ba0872b012c041438f9efa11bc8b4849a837b0e541c781bc859314a4291892e82ef05dc164451b871a146a23ccca301e6316a221c935088624e2237c38d0722126a236c47908de2114236884088e332bc65384b1194511be23784711175273e02883af1da122e61d3831a90872da44e78b9088f3230445c84791085273e5b48b8901e62e5a4e4caad174126fe0258233010106f60e081bc93730efc80b87ba9367155c1d1474189de07643a046bd80621af475141bd837a00a2313c6270ced265e02f83b71c512646268864908c5113625f844d0f491c961c9904a832b00bc39187250dfe39840ca487b92b6354c43d8b2e92b7256c6c981d316c5256e0ea81d916790c4e3758711062510d62e685c70869065e01781968a8300dc2a0463f8c7e30924abccaf0596344a0f5c295050e07aa4a1c03118351e1629d8784927f07648c546439fd240ac1de43678c8615ac3278366926300d46704915805a3d42447c0452171221e47086c911071d2c89142ed85da2544177893e85db0bb417489428a6b099c15a82a089bb14d426e487f9f6e40ac859487990f221f60e9887b83b6322243ccb4903aa2caa3bcc3a50ef121ce0aa83c690e301848a5464b897e351219ecfb50c950c36186833c8fdf13343f7418d89f20632074c10b01d10496474812490df003c7f1483d876a467a050c0a11f9920ee00f8a648f130724551462b873a18aa3aecf0d0a1e1e243ae482b8c4e0e8a390c721049903f6093841d095603f23f9c7c709311fbe211906a87ef) (ReplayFast.packedGroup 6 0x1f0e165841d024e3e7c36f86eb0e221f0c06545018e9a1402460c76d0ed61c447038fd31c3d100625b84008f8b1f143b5483b8c7212f476e83bc8f87002c0fa479f8dde41ea1a0c79f06811aee31782d685070a0c57745bb87be12dc83e44158eda1c4488f4413a2c6447a045c0310a8e011431d869d09ca13c42738eed035e38fc0c1821d1fca3d3438984150826105c3ac86bb0b76022c83c420f8a9a105c165853b041d1cfe02284230e7e132c7b4811f07d201e43e190788f9f08144a247a983fe06ec87f87cf055e20ea35bcfd10db9185e211904889d30cdc12843cda27e1cec2f084f4862b06142a3831523850a0e7198c6c8453406c1e1400d807e00bc88087cf077e418c0e881d70eda1dac72f87111c0e01e40498319050606142a3907b0ac6158430b85dd09d21ea400683cd1ea9089e01f876b0ede381c730807b00f223847698229044e024c7944265878e31b205bc22303a602da131c26304ca1ada45ec2db05ae23e22f7c5ef1de903062a381851c5a1d443a487170dca030435b489f8d0e1a2c4634895a02a3aba415c3651e1620ac33d488d89d6393a033c04d20d20ec410e806706fd222e43e8d9503b607646aa425f85d6097a444c0310f9d221e5be83c28c7b2c545b28b2507c22b9a12fc5df04be266c31e440d820a1032402c4ef09e63662353c28b053607c232bc4f31b190e761ce88048a9708442a545c58996171221fc5ff087d17a61d48ff089ef13dc7c7427f82ce09fa177c6a705dd0f4e1e985e880a30ebc028462b872618aa1a1c4cb0cad0ac607782b080b3055402c4217842e0d0a179c31d05660bcc1ad477789161cd2152c2890eed097e152825e90af0b2c06348538be20a02424c60105320a742ff8e8e90771b1438381dc8fef168452c436586ca0e043fb41a7876a017c21689b2833f067c0d380288fd7381c3dec22b00f90bb632f8caf05da23ec47e88cc8f5b018421485828f4f00c48a7479da1363882397c3f10e5e0fca3c9c2231c791e0e20884a70f051c3e66784b1198d19ce38786730f1303d407c8b968eb710ac87a445b885a43d2228c45108b63eba390c4111ead1c3e8c98b8a8ce71c3c4a38673179d1c3e8c98bb08d4b10bc1da86a4863f0c8418f808684b30aec12c835a8de7108c23246dd9f860222177c48305ed026e2ef82ef013519ce07c8b908cd30cdc339465f8cd2197a213c4270c42119a36dc8bd0d22227235ace6720bd19fe33f86b486f3180c30083788d1b062c65546898b9216f43178f608cd319a44a88683129d19a6345868712d9197e4b889530d2225ba32cc031227d157e1c4855e8c9b00c47fb435583a600bc1aa454b8222152a30ec6211d590a5614a828703e101d61d380748bd3123c86740818d6604bc00d80808b9f0cdc12745cb882240da2e2c4230c9916067528949001e15ae1298e3e8a5f00bc81f450f8f7a267a283c22b1c39140e84d8fe88a031dbc85844ed89da241c4848689120913b627689130d1a243a276c68b0d2a2442260c94b0ed912b6195814c887300fc4a1441b84423b0a028c0510a3e0df2200cedf077502de05b911e86ab00fc47086dd1c3d0d062a38f08862307644434309870e42f2182d0a91c6d01be01c806e85f70afc30642f786463c2a12fc5df05d6097a13fc2f7068107062f4827e814b029484b4097812e43ba0cdc1c1033509b608890e084d3004c06f4247895a1d6a122c5451a49083e2a6876883df15143b44199830a13cc2a38e2d0a8206643a882e5228101c609787da80cf151c2868584803f019c038820f003e07240f78789194616ac10385c5153e09141c18e09048d091600f878900e2091403385ab0b8a099e02683b122c107be133824700ce0a442e7852703de01c400f81c9041e1e242d58203153e0e0c70441ef80ce173c14882670a4e091c038801f039209144de820f05220a143c48a75078e16ac2d68a9f03de2a9c0ec875d0a1e2a6c6cb891e84cf0b6c00f824500be01c42e585c304d2099c1b283b120d2095c12990ab11f21e242d6856b0aea3b3432d4247803e04960e48a8e81d30ed426681391d69007e00f820f176e28ba04ac3b1009a42f429b837e803f01c400f8311041e091412381e70b5e1514133818b13d626940188f2309ca06b450182531b8a457c4f989e3012a45da00fc55b00ce16c4122807101d2094c83485c5041e173c2e585c3051e14041368383003e0bec8af82010cfe348c4c9898f0b0225d2074c55b00e2083c03385cb0b860a44142826904ce16c413682fb003e0494074894906ae07bc691865f04ba42ac10e870f14e50bee2a28055134a23944fc424780b220ea122c245041e284c4de824714ea09c67a18e031efd091e038820f048a284c13889eb137a00b417d806705220a3c123822b10b50bee10187890a8a1eb2149c68b116909c6122820f00e209c42d5831114261e2453a854509e615843ce8e391e8509c603385c500e2173c2e18291050a09b43068271031e201c0f7829304122a7c277852e852709b403385b084e309b403385b111d229d2136c20f00e216b44de8a9f14761e22122c20f00e2072420d8125048a16bc138861c848b007c09280e90392151413684f3048909b61388f230391096e01f822b20c5091653c84e314e5083e0338a4e82a308fc8af4071947a01c40e780670392)) (q (ReplayFast.packedGroup 6 0x25ea4edc4131605274625f828292f7301470c8ad8880325ec630408b8802018c1b9808b00ae1d9c57d436b89d627441b546e796020ea418d440180c60dcc045805705061e94802876d1d7a3b94576408b81160efc4ed8afa811710043738039031e27e45118a2713fe080487d831b18b20e3457680311d8e317c0f38a0301163002501c0311d8e09245138a2303fd27fe2ad802718ae1d8460049f994be1002373d0250dce471c62a46e7882e2bc43738e2c9363156c01389b092a746f463e440188021a8c4a949f582be3052200c95311d231841ff8cab14c610024a9c9f518ba27d466589f913ea254c7ed800f07b608246428ca513fe303c8c884e11cfd27fe01883110b5633224fcc9f512a60cce0228c85066632524fad02512a527ce43e8cf693df0e0c4284401882e03cc20049eb87be229a4f1cc5503be317a4f0c1df1991254e4a98afa93bb426c85743339c321b243638e610e961d543b7833321b1276681289528dff272c8128af315e200dc7c08ce30dbd065e0228e2b0d921bfc0cb488d915a223442849d783be35aa224c4eb0891274672f89d093a7018c1b980570506274c3d290051601274e3b38027167a2b8c3b08b6493a3151c89e8f5491cb13ac47243f7a0ca0fda4dbcb3d069a2cba33ac391071a19d409d849e8aaf0ecc2ab47a9885a0e8a2facb3503322d2a2aecc41033230ca1accd6d033236820ffc0310f5106e6079820e82af00c40ff90ff03a606e202bc9c50506055c6cf8359049217d4141857f031e16943d2876d0ed61dbc3a587551cc212fc02b8afe86b317d414183590aba12fc2bf818f0f4a1db43b5876f0e961d54730912d00ae2bca2aec55d0b4a0e0c10088628abb17d414187a50eda0d642ad85470aba402c4a3c027136d17d61ac85f51992169449ac7611929190e01891008beb17d47198b628beb0d642d2855b004e38cc571435986b223a466b435985060d642fa859d0f4a1dac70385a51f02326a2fac5f51bca0ea4023887f1bbe24242cf8d0b1bce048426486428aaf10b42ab83a286b30d64609859d18290d661418359126a0a0c3d2857f031e2bfc3b58755037243521acc359189a167462545f58b3a332a1acc9470bea37920abc157050627444e984bf13ae0d641e049d7a3be2c0a4e9c9d1118633324e8cc0f1397409456c49b7980201b66048105041601b24cdc5a909b11a8e4748cca8abf276460f440993b2329a1e6c031230d06e601890ff03720f320abc28323be271455f84091336055c27dc3c71605112631d855f12d9102614189b7050613148ef8eb708121db43b983a90b5613ec75e87270892272c3518af3160627364ec8af488933e9c07383890a8617a431984490a9a2d9a4e5caed20162bea4e2c28306ea105475b876d0e9646e45cd91df0b3a2b4a4e1c4cb0b69105620a837505063adc3b58e071c162e7a20ac37516fe0dd45c68b9f078e2e3c14184151d6d26f626484b317f50dd64d48374818f1bac38880c6936b048463049ad80ba06c44d649a9936a0a0c8e089a8936b0a0c4da89b7a3be2bfa4dad1df0b3a2c024d9c027182925c60758970922721bc75948d3859622421bac8d306e914be2978eb691a70a0c48988c311a51e763ce8545077e1dcc3d78189237a00c436087a891a7156c46989b1a37a3012489d1c119190dd64898375008e1c3466d8507191526b68ef8b32927b0a0c05980af0702206a386c91306ea266c581870d0b562bfa386c79d15e514be815827286eb0dd4386852f08123052469c3c7004d1c361ba8c8a88131024013437593521c341ba46e989661ba2386c99b0b522bfa334c93d193e0ce4647437593360dd41088209030a19a21bac99b0de60dd458183c715b11bce832870c86eb0dd4004866995e62c0c57a86691609140637985010e190dd601b828301660e0475b876d0ed61d2c3aa836d06ea0fec469453d898a14f21f5c00106ea0fac64349a993362bc24d2c3a700ba267e21183b50745266e8ef8282853f0a7c14c814911b1265e31991b2927313242598dec8e1b1954108870d022200ac4ac46f3874e195408886f29227244c49c495189e625424c9d1c71915263e8de8c8492e309cc09088f88a5f14bc141426384c60c524b7cd2306c60e0c456496d8c763aaa4a7c2231fc924e614189390f4a1db43a591df15e238b4580488f95ce10261e38b7880af0114018888f21aa015c204836e92730a0c49c894f1d6d1ea602383bf0ed6418c70387a91fd1253e3b6874b23be253a1fbd0d91c320fdc363494f9c5a2d92489c913129e16ac64482830f4a00dc671876c92a7471c57849518f4a00dc8a4494f85062bec2978c84928f16748ef8b6292270a0c48991c723be2bc2489c9391d6e1dbc730891315f524f619a8f0e9273477c597493781f232a248fc0f901da2c2a489ce19192924462a38dfc86cb12ac734419f86ca067a0d3c365034d109e1b284268c3b0d9430e419b86ca066a0e2c3650389025e1b28096814b0d94052490f86ca265a484c3651f6512261b2848883630d940d8490786ca3e52310c3650c4124161b2906091fb0d9471148fb86ca386a2c6c3650b190e8e1b283a280530d940144491892220aa47cc3130dbd23d63258d3e91cb0f7c1b548cd806e0302462cc7718d6066463347c384421f0a461d09b1c15175e25885d70b9d) (ReplayFast.packedGroup 6 0xcce013824380f2057e7198ad88183015c0228429074e0dcc050858f121e1bd44d440a192f601e6121815f00ae011408380c11f4e156c1b980790e7a1c3203cc37300ae0114060815f020e10a43bc8c9f00f2325c0839155014101e6121807700ae011421483a700ba0dcc23584b107720e8c2a183bd008e1db43b58e070eaa01e423a87ba8487057c02b8045020e03047d3806306e6090c39e89c4848703040228057074e041c7d3804708520dcc3bc82430a5207b41c183bf0ed6381c3aa807908d2047c28680df1cfa15dc2b984670bce24ba121c0c102be167464c41ff80ae26b46b840c180ae0e9c022810700de03046458b01193638641fb903c818338cc10f40a18d521334099862301421fca02bc05703fe1a8c060408b89aa22aa02bc06306e60304045824304e6015c0ff906715f509ce07f83d08487156c01381ff181e24d40ffc0c100c60dcc0ff824304e60a0c02b84bf077a4014373427381820f4407f808a848707fc060806306e609cc121805684e70f4407f804483ff09cc0ff80c111d2274a139c0c1011603fc7d381ff204a2c020ffc0c100c60dcc0ff8057011609cc05d837305061e943b68e5f1d7a156c4a384bf089107fe04581ff0b1e272c139c7610ece2bca0ffc0c10116163c4e5818f0ec22bcc51a8a3103fd065e20884a51dba0f0a060c27303be065c060804500c60dcc02b858f181d09ce64281978182065c0ef804506e609cc2c782830f4a401457842738ece2b7a0cbd1c7008a018c1b980570b1e3014060c04500c60dcc060828300ae065c13989d707520dd41b5833286eb018c1b980c100ae065c141827313ae0ea40238045121221fc66342738f4a1db43a5804720b644c4023887f008a322c1d4827286d733346bb8afa8667011c43f905b1ad224246b64273991a322c4848c86832f0dcc0608283032e263c4a88af0832f018c1b980c10ece015a060c04501fe03047d1819704e6077c6454273931e090e1df876d0e960daa0cbc197008a03fc0608fa31996065c02280ff01823e8c4c94197931e471c0cb88c31919065e8de80c102af169464440c18182276419940c180ee1bfc57d4045808a022c45c8156808b055c0459085008a030407ecc5503323162022c0fd0182065c121804520b6318a0cbc373032e0a0c0ab86e90115090e0608c610b42055a0cbc1570182022c81d8c6082af03040ab8c5681fb2bb4060c08b01fa03040cb8243117205541b9906706e9090e0cb80c101fa055c04582431196323c4b8855b0eb1090e0aa837306ea407c63e419781160e9c0cb80fd01820c6c0aa837306ea0efc3b68e5f12222bc20cbc15715e5030604583730506043407e855b02ae0e9c060804704e6416c1df85030ede26e408f81271cc20fa41218fad11a6232c2ed8c9d032e325a060c08b021a03f42ad8157074e1d648428ea50bb600ac29780450182445c530873e818303046024759804e301a139c08b06e60a0c08680fd074e09cc8428ea50bb600ac29789dd0e7e13343f78f2f07b23f3a0cbc10d074e01740cb473f994e1b860cc8c868a5f2bd4178c19915e109ce07e815715e609cc3ce8c9c84e70dcc141808b02ae2bcc08680fd0ab60e9c02e89dd12a6325c46581978fde0ecc39f861d1ce903f60cb888d05e203f40458b0102aa0e9c1398c1506360f1c645908519b63eb465587db0d9203ac165811f018d09ce13986df0dc2381c3758e610eb21dac7d691131d5e322c66d8cdd11961cfc65589af19a5065e44682f101fa055404583a70a5e16844ed831b078e32340cb8b0293b72b6482e8c16911b055c64d88e902ae0bc439ec1df18f90bc604580fd05e21ba61b9815500c622e44e242f181fa05541b98063138a055c29788e905e114be29780fc832f13bc0cb40fd86e60a0c07e8157011617ec64783db193517ee842903b19550bc60138c3a81fb0dcc1418157011603f417885fb222e301c81d8c1485e3022c0ab86af05e103f6045815706e60a0c16d810d074e0b2c1c080fd0bf639d428288908bf7325c81d8cd285e32bcc0e7d03b1601055e37483bf0ed6381c3b987270eda1cf43888e5f02ae022c44681cf0dd209244ff41cf919600e41b98283049209cc2fd833521be03ac0e782f08bf7156c0138c0885e3384416584e520f617ec17849b1804e2b62446c15706e60dd429486e9077e1dac70382830492278c13989b08deb14a41b18249070607b444646e98dd223a44fa86e911d21bd2374c6e902ae0dcc1ba85290706076c12485291f151ba64ed86e911d231824edc6e902ae0dcc50183748dd327e40ab83730506022c4ed88cb049201745038c1518121ba48d68c11044606c460b4a0791d2009a4edc37313b60dd2502c1df180927e61b981570a5e0a0a469cc8d1e4e321a121cb031e4e2bf20abce330486055c2ad8249004e1d8456d42439c66055c045810d074e0efc3b68e5f0ed6151c12191850c6639d457e415791a631844fc81569407077c5834157811604347d388d318aa317c2ce815691a7234c50187671601280e46989f98492022c294810d1f4e07b41b983831d0e276e0ef8af091a7022c08688d300723e9c75389f491a709244fc8027011627e41b983db11a6055c63f8c8d22c610620abc9db1c321b24388911f02ad234e1ed859d1e9e32a41c182d111a527e60af897ba03a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a46968c531a8e0b2c19b8924825312cc09440ab991e327c67b8d950962061416583bd0eda1c448da81f4806f079401b8c810b3a00dc0558af0844318bc16941d5806209aa094c6691d4101fe43e87730e4e0934110859f00fd02ae09480370b4232240188c7d04d6301203fcc2d185e30d443e84e8806f079401b8af7006e00cc03f859d0b3e07940ea8db71b6202ac264878a83ab1e2c65a87a511061db201bc03300fe167401b86670056455c57f40378b3a167c1148cc9006e00bc18884ef0d6a1c6a01bc033075201fc1088037045216844ad8cc90a9e01741d983a30856155c2ad81c91f6a099c286851d0ba619448b584e50a66220c3cc40378e1e2bec019807f0b421c3c2cf859d0f560ba401b87bb03aa0f6c1d041d595fe0f0c3b9872703aa46923ddc0ab16d51e2e1ed82828e1f16744f0803300fe0f6c019807f0b3e167426a85a103da167c32585a1005e084438781d312351c3e38d84ef193101fe03f870f03ca2bda387c59d0e1d1d6619b8ea08e1f00cc0f2807f0eb20ea4387890900ba155c2d0802f0f7620ec16b8d2b0f1520ee61b8c4309de074c32647bb987a36741358c8e8eb300cc1d4890f0eb2242435d81e500fe168441d8b45161a0b2c2ce87bb16711e2e67982cb0f1520ee41d81d300fe16842ce81ed13dd20ee0f2803300fe16843ac8ca1005e0ea44878909081e35f467980f30b751eee0f68b4f03aa21323c5c1ed1b020764426475983ca01fc38781df0b3a2d3a387c1e500fe16842ce802f03da1c3c0e989ee8e1f35f46c087bb1afd01fe2d0859d00fe471c38742e985d22cf201bcb77006e2dc2387c9b716c515be07c8aee88670e1c45543a1963e2c8c01b8b2085d32d0401b8b3e80ff00cc1d4805d0b4201fc7d2840f0b3e16740f6836510fa21ec0ec89f30ade327c079883a82571a0c4ab41298b3a41a42c9826680ff16742cf803300ba0ea47d285a100fe10bc05d802f0252256c8808c4b189e1d646244129805e44fc277812b025101fe2d0859d0b3e00cc02e83a91f4a10cc217802f0b1e1e2c42584d503da01fc2bb8e470e1e192c4a0407f81ce0d7c03f84ef1932074c66482e910a60e82425c4e5227d1e2e019805d07523e94217859f0b1e13542d0859d0f151c3e26a870f12811e2e2c781ed085e1e2c03f84ef1096256c6f38ddf096223ca095cc1302563342174c9370c9634b449182e9125104a65438a83187204a46ca484b8c9623cc43e8c988f1703443dc407f805e193443e81d91116461c693403380fe00cc641407f8b3a01fa167cffb1e7a0b3a39fc78b1f490b7642e885f05ba21821b2c38710a101fe019807f17ca24fc565407f80fe37fc0198cbe80ff00cc71a8b58806700cc5c68033201e2bc202dc0cb000e01fa019c05b00662afa02dc59d0e7e0d942ce805b101238d4668480983621ae61c387f486cb00bc1b24309829a028c184405b80b62bc402d8c8500b62e341eec02d1ce1016e1ee86b900b638d42ce8b628d6b130c627405b87ba168435a83dd1332167c2618c9f080a016a35cc3dd096e1ad223dc49306fd0f765cb8abf045300bc738419187d211ea095c2290fa904a6017803f094a0f0c816876d0ede04a4095874b1cc243641b788e107ba075c0e881910d7112b625680828fe739c45ea4037806e1eee7138f728f5313242598dbc8f3b19a4418478199260d3465f4767993e361c3bd8d888eb7371c6ec877b1b9d1d6601b84ef229245da39fc1df1735000e0798002888f046c42187dc8007105c1ef84b70b76000c223473d8bba1a12303c60711bd1c5601a80c882bf040c0af470d89de3eaa37fc20d22b91ba63108e4683cb16840f24503896a20221b9c1130fb907961b988e90a05000e3be800303c9140e37485028a5f0e9414085f10c9e119a1b9c373008a167429746f59caa26ba374c0451926011457c80450b3a3bcc65f413b82761822373c4a717d5179e0858fa2886b10d41d1456f90f2323a2a9c85910960b94426452f87063e2c234c46916762d641a68b2c8a0701145ca44758f022eaa234c87d1b1607646a84449921e069c3ad441595ea03ec57d41c5838a1b72022d14300890fde1d2913687d708343184045808a1c521dcc009129d0dd600990b48667154c3d441ff8b4a2ffa050c0131f5d01e6175888480af1db43a5891c808f39c45f9404580ae01e402280390141011603c8057074e0ee4199837503fe011c0228fa1111d011602381ff06e6018c1dc8333138a0114141805720ba40144ed90b310de45cc66a404783fe0dcc03183b906662714023905b1606011c82d8031062232320ffc3b9008a0dd403c8057122607fc2d08c1483ff0dcc03183b906662714141804710fe01e41ba85a103fe00dc1888b008773015c083804486eb018c1b98333138a419c10f433380f2015c02282439d4a004c1d3908502bf10a47b240c18d120b4a050c20121da011203cc0790142015c022810700c60dcc1998fa70486163c39e841480f3028403c8057008a10a41d38333121e301a050c057008a041c1d3806f018201e402b8045020e10a41d3806306e602840af84150a5216dc324846508ce26ac25083d9078a1dac3aa81df07d61cea0afc58f02bd0dae0838429074e061c232856f1cfa3eba050c0c1008a018c1b980a10b1e1bd420a40c180ae011408380c11f4e) (q (ReplayFast.packedGroup 6 0x23ec16e81968157168402782950cce01a42ba8fa50b3e15dc01983af0c42391c838848d0cd61f5c05580db108620c441a868b1071036e2cf85a1009e1f5c03485770cce0ebc2ba86211c8e02ac14a8fa5006641c4246865b0b8219ac2a788fb01b603740bc879b1be6273a06ec67309aa13b206dc0db05ba328c26982e881b3204c435840710c9035677c8ca280d316842cf804f0cd61f5c33380330a9e01a408d80d501ae1f1c0698f3b09d215e406c82b5034a06f40f840d9995e21844d3886c81ab01a408d811d0b42167c027866b052a1f5c3538667006621541d7854f069a03548b580d901ca004c01281b303ea14d206cc0e702d2033409980d904520ad40ce81a51f7200a206cccaf08e21b6c0cb40d58a9e15e40d088fb045220ac2748cae80d316842cf804f0cd61f5c333803310aa156c06a84e90f8e01a4421879d093d035665789c9015620c441b81a105d620b2034c66b052a1f5c1d7803300d20384311839122d620ac0d084e9045232ba055ccaf139220a2034c2950066153c1a6806922d6038c009802503660ad40554069852a1f5c1d7857903423e9411480d9092232bc0cd82c309d1013e2d086670b3e0ebc019862f009e239c318806902e205ac0bb8ef7052e0c8c18e90ef02560dd406e40698066167c02788e7075e168431780d5023605cc0b2806922d63e2407287c7071e13a443382ef108d01a606a811b00c215e47d280d70a9e23ec2d08033009e0ebc2cf862f02ca1ee40b980e702aa156c03484ef0a66065409886950d1e228a098c893113a0b8445f40d5809e00cc1d785a10b3e18bc06a916b035a3e240e088291086037c071816d02661f1c15689c9087503560278033075e16842cf862f02aa156c2bc80d51086239c3ee849f0d763e9206ac57900660ebc2d0859f0c5e153c47d91510af201847d2854f0b4200cc1a6804f075e167c31788550262036c06c849101aa0adc7dc819e81ab00cc1d785a10b3e18bc027816d11ce1212027c03302fe013c2bb82f8809f05fc1988033075e16842cf862f0a9e05bc073811b02ce05d403087b901aa15e40278fa511f6070406b8069029e154c17782e704d607643b38e3b16ae129c5aa42ef993e33640ed87ab198901a6238806881ab45ac0d68f8905e60392027c5a10066167c0bf816f023601840ba854f0af23e9447d80d708620bdc17780d5224e013c1fe42ef8b3e0df20b7c17f00660ebc2d0859f0c5e05bc0bd84f5088e14c40d685791f4a1aec1778739025514c60e082b305e60d6c191812a89eb155c21784d282df00cc1d785a10b3e18bc190816f06b60acc15f81ad1f7a084c2bc8fa501b61234242c12b02660df61be84b9029d0df66578471117504ae421812a82ff00cc1d785a10b3e121408d80610c6219bc0bf916b035a3e2477680e503821f1c2748c9f070e0df42c98861108e092c42d417f80660ebc2d0859f0c5e1214337817f0236153c2bc84f4832b039c66c8cc50a620652299c53310b101a66518069191d19be01983af0b3e046c03086310b4218bc2a78169019e03440998f3b0af206b40e0843b09de19bc430869110d919be43488470a62336221dccaf08e210ea242c033075e167c24286310ccf018422344858b4200cc1d7859f0c5e06040bc8667038212148b58f891052210c07187770cdd12162d08033075e167c3178579090a210c030813302623e94785866f89d22724657466780660ebc2d0859f0c5e06040bc81ad090a210c09984d2890b15e42cf87dd1f4a1214269462f86be19cc08e8831104e20cc3ee86690c5e18c441b82eb105a070441a86910a62351a318c5770aea1ba40d6462f991e2c740ed8d2c8aaf037c07082f306e913d647d84d281570e1c02880aa832f328c653819722862f3a0d7c011004606ba06ac0610a9e15e40cf80d51e750b9e25e84b122862fb2172c2e5130225dc173897885cb242c48082e511fd06ee0dd84f48a672134186884e89df225c46382e1114113a6452889f0d02228226fc3af06ca007c0bc842d05e607542e9412b904e20cc4178835106e20e4298812a893f20bc41a8837061a20c221dc96512c61a444a6442d875e0fb4215837f0b22127a0eac42d087501a61e2876d0da601a45e88ac703aa2e12246c3af0b2212341bf447b875e164423d43a1916622c434188b486cb180c8c4434d875e3ed442442ad855a229216fc2df19450c460428e7a85d3329c65784b10cdd0b7e6538caf096222aa135c75b17c908a626f889905c20bac4404211854207d61c3805083b32f843738be2832b3eac5fd8bf50f4e2b5a055d15b00ff3ee44054037953a23d2019c59d0066320c01985a10f0100ce2ce81e5006632040f2803303be32d2019c59d006600dc2a7807f04222514318802b109501fe2a78033006e017443885a1032a02ac0d8807f16622c1c5948b2b0f862b7a03fc5a1032a02ac63e807f077d06560558af10156168463e887d0b4231f402683af077e1dcc39387e71c7d04a68598771135d02ae05585a115e60d3457f40ab806600dc136893f006600dc05581d903a616840f6854f10e201741d48fa503621aec2cf8129021a07d41c381d311de249c17182df032907d66958c3e83b3168464c40ab8b4207b405581d906c902ae2cf803300ba153c01b88710b4207b40d880ab03a60d92094c35f19a2) (ReplayFast.packedGroup 6 0x22c019854f009e17a400885a103ca045403f80d78a9e3df406b82bb056606b206bc31f01ae0d841888601125e2a5a08ac3a11b5a2f7c5a98dc1193e3a4c6234089864617fc1db859701121b7415d8eec806f022c2ad80370229021604283b70b2e38fc83887fd1dd90456019808b0a9e013c2f4801103ca218c03fc20d074201fa06ecbd91b6236e43bd8d9c81b30ad406b407f9b5a36dc5ef807f195d022e00883851c8600cc2a7804f0bd200442d081e501b21cd4045820d057a08a46518bcd1b360f745a240d98066013c00885a1031e156c2bf80d9057e0bec2ea85bf015608343eb82a50346148c06dc8ad13de21d40db8511115d03660198e43014b063c2ad80979166221445a889b0c261a1c12f408b9c86036c0d685bd052a19ea03fc0fb1e3d01e66ce8bcd191e38f45a2404f83ca00442728079009e0e0c2b8807f0fea0e8417b858c80ff013c00883830ab601fc01bc735023a055401b407f83ca00442728079009e13a203ccdad1b6e2d4c3d38dbc809f00cc4748573006613fc30682a305f6390c008838309ca07942ad804f1166226c442803705b60c0c2ef81550e6a1a1445a404f9166226c03c804e80a302941fa404f99462f346cd8ca7006a453a008c59d002100661ae845e80230044404801f0b3e00cc0088019009e0ebc2a78051051a110c5fe40518a9e16841af83eb09fe08340c68e4b0fc6160a027c01f0b3e168400c80110f5a0e94019818d075e153c028804f00fe3c4402f8e970a0a1f7c3f887ed0cd21cb4629863f024e1d1203fc03300221eb4028804f0b4200640c6854f00fe17a40458e4b0d76135c1c382df045217c4289408b8f5a0e942c1890f1d2e1fc43ef866918a62e8c31f80ef06e501fe01987ad009e0e940c684ff1c96160c4878e970fbe1fec3f886690c7e0bac3f481a90fc5014600c8011006606342a783eb0caa13fc03f83af0bfa17fc7da836509d200f45378ab5155221fc5104019802200cc2a7805107d6167c2d080d900320a14147835a80330044028859f01b200cc2d0854f07d61f5c1d7808b0b820e1c08a835b052e0fc41bd800f003200747de80970be2229c45483fb1035022e028854f002200cc2d083eb0b3e03643eb808b009e06347258e4d0426160a06cc03300a2022c00887ad0a9e0fac027859f02aa036414781310c9e141406e413181b20a1c00880510b3e184401985a1052a0a3c045854f07d605543d6855b026216f416b8387023904c601980110f5a013c0c68e4b01ba160c6fc86cb10021f943f087f10496327a06cc01f0066014404580110f5a153c1f5804f074a16842cf8155031a0ebc09881a10d4e19ac06c839f084a392c7858f1107e217cc06b8387089e42f40a940d98f5a13842ad80d8826300cc028808b00221eb42a783eb09c2013c2cf8155075e156c06e864f070e0454308811d9122226c459830d116104562e0828b04ee0fc47de837a81bb00cc008818d0ab6392c30580d98b061fe43f687f1061a15dc3fd408b806600442a7804f074a06341d7857d003e1f8c788404f8532013a028c03309fe00440c6805105320a3c03fce4b0d72160a028c03309fe00440c6804f00a2007c7254051870e00443fa8582809f0ebc2a7829d1f6a2ff42d0823c806f022c011c11d006d0046019804f041a06342a780230b420454098859f015601442be801f0ca2191403f8143002101fe0a783ed0856273c79d81f1035d00462a78033041a15f43228651003e24240c6828d04ea174c838842b085a3cec008848b0e6501462cf811501b213641d78033031a013c10681310b422154011811501ba15d42cf854f070e01441bc81f100fe06b477683ef090e09e405a84df0ba60bd40ea40dd841a0fb44e781f101b90366019804f041a04c42d082890dfe1e6c2cf80ab07c60362098c0230ae2215401983af070e0de43fa81491f4904562d080230066013c106818d0a9e0454098857d003e1944322813b029f0d342e9413b875e0fb421584971e76125400c847a826304ec0118115121200cc027820d10aa059c14f80330a9e04c209dc033009e083408a85a10046153c42a8165069a00cc0a4813b029d059e7da844882cb00cc2a7828d026304c40a4c42b08b504c63f18f3a822b1684011804f00660e442b8859f026204540a18361064218220a1c2bb0dfd045609885710066013c1d4885500463a6c1c8820d0aea05240a7860902860c9c08a830682930ebc145828704ea41c48b085930b2241a42379159029104c6027857110aa008c74d83910aea04ec0a783490261053e1d78fb9029e125c23d8494829f0fbc108413182aa00cc10682db0ab60a8c37f827507ce41c423d8387116a22cc456873d113502ae721866b035901fe33a838700fd008e2cf84d3004501a60188035157d008e019804f041a167c03440118a9e00cc106857d0b3e3cec008802300ba06cc05582fd0fb904ae45988ab0d26226a08ec12b023a32f2095c4c90c9612c469d411d894e32ea06ec3911f1211541eb40db9c8639740d640d7852a1a9c0f88dfb037e166a055c84118c9013e01988e9009d00de01b8cc4809f00cc02784ff0b4206342a7801f0ae20d34055811b1086013c2b988288157018439f40698972219a027c59f00d2168433383af0aea18847238fa50aee18cc02787d70a9e02ac073811b01ae))) (q (q (ReplayFast.packedGroup 6 0x44fc3b78d5909ca16b473082031f2236dc8c890350cfa44146d7427da192067e2d5825880af0a3c8128bf3033e2ed401880571d6d067e0228bd502aa43242a6827d0ed6067c1de428f851e4094666428f80621cec12d80b8851b047c05390be850b10147e786de808f011c02a8031008a1fca023c04700aa0a145cf42879c6e39b43d2428580aa00c42a28059077e1dac738827d976a43248668bed230a2ea2023c0550062011c02a80311ce215141df87730f5e06243b58e070eda397c018913f09ce13c439d89ed170e00fc32188891d2201ec0f182af0ac60c64049822d0c2a2f1a13cc3a700ba24142aa83af021a1fbc2668e750c5618741f6861684ef0fb43154275816620720b1c0e7022219a40b1426b8956325a0e3c03f0a0e31f200cc267070e071c00c90bc84bf13ec57b41fd9d6e0484189876c83831c5c702885680fb08ac2a283bf20c61db43b580090e22381c84a81fd017e01f20d6cabd03822b52089cd590e0a36c2062c02f0fb233e44da8c7681231074062408981d6048447c902280770efc3ba86fd098a02bc0b18c090672306426588d680330e941d8804d00be108c1f68333074615442cc8f9b0a4a1f443278141090e08f400c88fd01220224089839b0076081c0d64259870e0962062c4b3024603ac0624259867a107c85e828b05123e4a125c10f069613348194243883a347211ec42307da121c483864f08bd019e302806683af075c18a4239a1d231e2110c1330f29084e25584c51a8108462558de8833f12ac741413ba26604ea076c0ed082e067a106c12b1d5d03e607c80f318a507d60578c6883e3087411c41e5958e2b048db8ad283b3444458941d5808a2bda0e0cad300b22b0a0dfc41715d906f62a682cb0d5506ee0088b00836715bc57a41af8f720ec4026805f035e12b20d8c301056e06020d7c29b01460dfc29082ab086902ae169862d015506a612d8b7e827704e4879801b028a0ed4217847316ba1f1c2e4813a818b02bc0ae86f70df21bac7308ff30189069e252847c834b00445ce419f833e25b20d1c4170a9a3d2c6c741a184120ea408b8072833f0b2c3c2419da20e08dc5fe419b9e1a405c1e04197a19a0b64834405b883a049c02d419589820efa0c8cf3322a645da0c6c547235105fe140827d04f60acc2de867e82ef134c45b411d8cca04720bac5b9002216da0b9c3df0715036e20880da82e310743d0416f808a2f720b6c045192105ae02291bd177d05a60008f8682cf00fc1674165808a32da027c025009d054e1a08ca6829f39c400087d2829303d401a88948287041c1d280728263189c33b8629074504ae1d8804d0cca12c43b5811b21e21d9410e850d0fa212041bf412589ae061a08ec22301f5046e1d8804d096219943b9876b21e21ebc3b2850d1e660dfc1c48190822b1dac8bb40fb8a9a447c8818586806f18e401b40db830a15341158f4c81b300d458440d780d21cea055c22109c201841d140118b3a0042052c0ff0485026e49c8d42809f004c02740978bca02aa044c6030bdd01461488050810b0c2c176407f803e0d9a03cc2a70135014614d8844806f03ec865403393160a4c4c140118022156c0f28125006615dc1c188628067167c0528037002200cc0f2854f0e720e1402889090b4201fc2f4857d041a1f5c1af807922be1fd404b8489022901fe028803701b201fa028c03300220e140528739006e07941d483a50ae2036c2d085790112014404283a08113168409c808901ad036e2b883a900220e1405287390066063c0f2855b0afe168445888ad022a17642cb859110ea036c45740d980be06c4008803303ca13940954097916622ac458868f012d01fe008838300fd02962cf8011070a00dc08e805f036200cc00881e50a9e04c42f485a101b2014444d80a506760a0c69740d983ca00440198037023a017c0d8854f026217a40a180d9041a15e448481a70b420a5477e811a81b300dc09c85a1052a0ecc2a7916b107a052406c82b50b2e1b720a4c03320e240d20a1c037023a04c40a18579121200cc10681a705ae153c2f4805f036200440f2811b82363284421890112160b844814079843a37dc03c892f17b21c5467f414380660ecc00881e5035a3bb47218e3f1bee165c497865f1b8104ee09c8994826300cc01b811d00be06c400881e509ca15c4095c44913762a440588a99006212f438d411d80220e140198011006e0ecc0f2854f00fe17a444d88b30fea218c2bc8097074604ac3438483116901fe0198011006e063c0f2855b09f213fc2d0857111d201fc21f87f50b1900de2cf803681bb35ec2588d7e81b714ac0dd40a59af62f246be8e651a41025e6d6914317bd022e8a18bc880a336b46db8bdf1cca34c2027c3d500a100de2d080110066063c2a7855b0afe00dc1d283830116013c2be80970b22165c2ca88ad116602942ee81a101b502961c188ad0fea22142f1882b052a036a04bc1e500220e0c04580970742390c39c803300220e0c05240979b5a2f7c4d18dbc811723a4019404f806613fc27c8011006e0e0c1d285a1031e07942ad804f0fea01fc2ff8e4b0b1901fe08a8e4305f6025a027c4ff09f213941d2890f1c9627a435e89ba806f00441c2808b0066153c02785e90b4200440f2803700fe0c8c22085c710c6083412c82a5059203746e0407f806e) (ReplayFast.packedGroup 6 0x34089803b018a033410480fd033a07da07ed03b180503360628113031e0034089803b018a03f4066819d8072232c8768c11181204a460040cd81fa305460880cd180903f607e818f840a080414a8c1481fb252460140c58076044c0068031018a43a4104903b01fa00e48768c53002200fc6398c790a9a3fe207ed03b0022319c1388c78818b1d8c01d8113001a03141028201118a043414880a5026e100471680fd024e321a062c18f1292031463c80311d8e25242d28c74831f024c0628201012609c464540c5929231da01dc00d0226007c0ce80c5031e300c0598209074e14040fb85db01ce00ea0fbc5ab050d063e0628113031e0804023418f803e003408980c5031d067e1d983ad1889063e0ce80b318060e9c02385db01ce232c01d40c5803e0034089819d018a004412d81ae818b007c0068113033e063c1028201033a108c1d38031035e0ecc0fb87d9217633e4250811f0c1202ac83980c51915063e0068113033e007c0ce800d08460e9c01881af031e1f6485d8ed319f21284364811f0e960db41ec846108be044430f8c77099242b20c7c00d074e017448280b3006207dc01c88cb21da3fd48748c532122063c3a5803106da3b1c5148a2d18d6089c16583bd080a23420fbc03121d239120ebce2d18cd06be0188238835338b4646419f803e024c0ce80310fb239e20cec3a72076421408687ef099a0f4473a83d9014a18cc86c87510e96127438b819d034a067c30d85fb1842363c61841a5874e043473a87ef099a108c02e83b31d32187413c8342833f1574628419d80623cba0c4c38709ae22aa0c1c6371cc5055e20e907e8227450c5bf811304b606945cf4137a05a42fc1428e90822f13cc71688eb1ea61d4432681b700821c5c0eb4113822601545bf411380aa00c47638117031e044c4fd89f7044e0efa089c117031e00c4763803f022601541df864311121b04831876b036e0abc70381dd1d221c1c36285a51401045e02a80311d8e0efc32c86c109e6277c11340938a8a0efc3b987af03121dac70380311d8e46f401f864311121b048318e9101260abc117822d0d85044e02a81a88163329c0cc81571ae500a6165897c801b0a3c018804500520034008910b1ce236ca006c28f003e00340149025008a32cc66686a3022602c408b8ccb0752438408285ab035d045e8348233043a0ec43dc81130162017408b81370752082403980d1074616ac1558266826f378469e8d6b21661534385876c822f06846654113808a32cc058819f199502c68128045016236cc4748d5903be16ac6d840b1999a41a4119821d076a017466583a90b56099c2a6850d055625ac1d14029808a0034147801f0052442c08980b1022e274418285a5088a36e208bc3b72216169405f831b04020e4c0ce40b18226442c3ed80451b5e02c42a38137027e0a0c67e85192165044e3ed910b008a40240a380b113a20c142d28cb481db151c07640bf8ab625ba058ceb300920074007823722161f6c05880bf07a208044ae85a7035609fc12e40bf8b4a044a014c00d051e02fc08b9025005104ae02282831b763574066c4f3079900a600f8029040a263c18d83d1071a04146668045016200c42a283bf0cb21dac3b784e51cc2183c7c88f350106028c0338daf230a33f2014c0311d8e04ac18d83d104020e340738299199a0f4418d838d040200e4018805d0a8a0efc32c876d0ede13943888e611f2238fc041821d019a00a40c181f68533011414d829d1a1a33f402687b900ce028c256412b808a0d648de83bf1ab235a4644812b0b5e35ba08bd025022d07e6834821d02a723ac6464117851e02fc022800d003e02c408b8205131e00c41df86590ede1394730860f03f1045e14c8153022e0f4214cc04502821ee465941f99f22368a0a9c04506b246f42a283bf18fe35643b6804d20d21c448b9821d03f20b2c67540bf801a0a3c2c780bf0532054c1ff829e82a7003414780bf053211140a9429f888a33548ed91bd19d90a660188ec70532081487d810b07fe01cc007838d1c7e087414f8d230cb10a7e02285af077e19642798d6d1ab235a408d8d6e8533163c022829907a20804073829b053a343467e83bf0256343c2d78d0a853b10740f190e31b410a6e6848daf194e0b2c3dc82d110bd0a661ac91bd0a8a0efc67585191ad102fe2c790c922be04e481a8381046a20fc00790fb09c2224405f83e313d502fe0228db519fa02fc0f14297870e0f8c4c34295980a0664604428fa04a0a3c0088ccb00623b1c2d28cc8852300c43a6874b0ede42c47974287940a304a13ecc131d8e3052023cc05237a3052006c0470fee011c006827d05220a1a149cec717710a46885804500222f5c20883c30eda3d545ed4287808a442c5ea427d808a08dc008900904fa0a1c5ed8bbb0fa2047c0a08474850f09f42d29009008a0a44141828717b10a462d282370fa2099c02f801107560e1c85e848f0b163cea13ed009002200c45f88bb50b4a2fbc275871b0992169c5fa400da04a011c008803113e227b45c38bf11d8e169c5fa8ea9001a089a02bc54d082e03cc16588f70f99011e1478047003e015c8128ccb199a0114659827d05260a442d68cc7041a333a148cd3b077e04ac148429384fa431c21e8f1e852316b469f427d999a0114018827d0b5636c41c183bf03be)) (q (ReplayFast.packedGroup 6 0x25242bb84670a363aec0b683d30129014e00680990066192404f800d002200ec0868ea70b1e0f6c47484d10ef2003c647839706561aec0bf805305c9027e006900f171d02660fa80b31036014e2d48386807700ec006803300a6027c136801103ea02cc05180991a51028e051835f0cd2206204fc033007626940068053006207d404f80a3193e132475787750e761bf41ec816321ad028e34f83d92232436204fcc6900a7108c08687ef0ef20f6464f8aaf21b100ee0088033001a00ec0298bcb1a522d0c64f84c91cd5014e01d800d0062014c04c90e9180d026612d8c2280a700340228c91001a00cc21183a5076a017c1d185510022007c7da87b9009a06d41bf823d07b2035a01dc011001a3274006803b0062014c045c33f171d014e8068b8280770034019804501d2022c1d283b500be0ccc0089069065a19e411f81cb0b52099a019d025001a325200bc17d051a0602006c01f001a00ec019801700a640ec49e4053803e003401d8033002e026404f80a3008a32dc84283a7063602fc02985a50255014e1d3803100a61cec21481071fc60f640098fb08147026400b90851d4a04342c7800f1d66028c6698cdb0152153410e8e3f152612841dd90930ed610743aa8fef1a0102a6655854d02ae1abc68040a381321604752800f1d66163c0869085074e0c6c54984a101460c14058811281472edc63f83bb0eda1dac72f8697018a02f204fc01f001a00ec0198017013e24f2050c3a70852041c7f180a108c9014e0228053077e15146ad851919cd027e00f800d007600cc04c8017074e0c6c752810d129213441ab800f16ea28fc759856b072e3ce423283d90bd618cc86c874d0ede0e0404f80b507ca0b0416285cd0a4e14242d7892f077632242b382108133005c88b893c80a701148de8cb6802f42141d3805f221601341d890690f720cac00b823300a6082481d807300ce05340518df1217a13742d5859908a60e8a033d069134a16ac0204053a10a0ec400b910b074e0c6c029815500ce02641d8804d06561ee40a6828b04f6028c27080a880cf0554059806703f2336a033c1550762013419584e100ce32ac3ec881705963182033c7b9006246f403390670e7602bc2438c891036207429f8403104102661d8804d06561ee40aa814d051609ec2709069043a054c04c40a980ce0266655906904661ee41d8804d065605340518df1217a137404c821d01521f641098539103e205c4088815077a064c171876b14b633ba029c3a70636421488583b1002e41a410e8053015a013419587b9015214a4834821d210a0ec400b910b074e0c6c066811319b602c60d4874d0ede45dc05841139bde35e40cc8cae819b033405e804319da46f466940cd819a010c65384e319a503366578cdd176e15140ab8d74818b2edc2a291851ae902f668a8bb719e102b688b8c5318d602f4056876d1d52352c5db8d1e817b08c46a440ad8e221d2c0eb8d8f1a35014e84283b1002e013419587b92216014c2d780a984b20c22029d069134a16bc020c59904cd00ce01d800d0062007c019804100a6011405485ad0f520ef43b687730ed61b4c3a587af0f0e1d941b6836f07b21394056907701ce03d43d88ca0815b01143d4801117ae2f745ef866508fe16ac5d28bd907ee2f3419c869b0a56430a054c0530082004405485ad015a24e473540ad815a08340a48eaf194e1db41038de2815b00c484886d30e9641dc1b6836f01ce03d41ec84e50f6232ba054c05302aa01042d585ad137a0622029d1430022014c0b7804100a616ac2d68ba1173212c4054819b172502a63578bd880a700c480680410b562e2c00882588083014c862804500822e4a029c423074a004402082831baa03a4266915f028a394422f82350d3e0902020c0111f6a432400cc5ab003100ce00f800d007600cc0208053218a2e72029c05500a6419c5cd40538b4a016402a8b9e808301040b280410506014c0568055015102b602a80310f6a2fda029c0550b4a05bc05e80ad0b4a151402a80c51542014a062c1e70b5e37145d0821d032102f602a8b98815b01540b540a989561abc1828bd880a7014c5ee854704862eb2029cd4f0d5e2e92020c0410152014c63b40a9a21616bc834821d19a633740218cda808300c402a80410526014e885825880830154020804d015216bc834821d00a502a67598547175a2fe42d79185022a07fa029cba11732010e08d9176808343345c54033808a00cc65b8045017900ce06290c5173a00ec00f804103c23ed406283b500aa01645cf823702b6169411d86b70fa211ac03b84c5015e0e1c85e8487092623744958973131a0b141a981b7006607ca020c0c5008a00ec0208043196d01060628041173a00c42054043808a01dc018805500b22efc4f389e500a5010600f803b018a01347da83b500ee015402c80a9046e169486d87d104ce1e3c1b1811f0a3e1adc151803106de1d4c367874f0df6131405782a9070e0c140b08043008225d44fd89f71ed902a60188a01178a27f4029c1851c5a045c8ec87510e9202a4056805303a21c5c13140c58076003400f80c5019a03f663b8055171503362118139099a20f48af9035028a26fc11a800f003a00f44ae82a106a2413c05382b71e0e3d4a062c03b008a033486480c5196d033663b80c580aa05ac8648bae8077) (ReplayFast.packedGroup 6 0x457781b315ea00ec0dd4001801a0004581400b95b22bf406d8af08003002c029800d002a000c0208aef0f4a2b643b5822b0001010657a804100b62c0c4e38b008083011410483a900e62bdc03083b10f7241a406885ab00820e8a02dcb27050601348b988871641015e52c8ac68017000c00a800d00162c445a382cb163e016c02b8ae3024201ec5b3801116ca022400480070f3d01ee2a6822b0f7a1b7c375871111ee030a02bc045169a2c445a382cb0f7241a4168825310bd002e005800d0006016c00a809900ae004403d863d015200ee31d803a8153003457a407b963a314c1bb8b2480af003400a80030016026402b80a915b62c5c11584bf077a1dac000ce0700f6000473840a9801a0054001800b0132015c4b083e115d1015e56e8b27163a314c20b822b0a9a3d2c02b4099808a016c57a81a10132442c14189d116a203b45864099813202a458b89c7162902a625f820f01da2de204ccb25236e314a005c00d0006016c00a800b01322d1c58f8b11159a2d8437a90768133016c054801100b60262054c0a9015a2c2c5898ac101b22c5a056c0ad158e2b3c56a82cb0a9a12a2056d0430da238140568b4b135e2dba056c93103b1002e0018119001a016c00a800b017e2d1c58f8b1115c6048416580ad104902fe06280be8017000c00a800d001600440658acd00aa2d92065c00d002a000c00580c5818a004473281e4818b004456180551649002e1da805b008a02fc5a38b11159a2d345b3803520ee013416590fd01921b44005821d061d02fe05480bf1cca2b0205fc4bf017e399456a40bf93820ef2054cac3164e2c741588c52813302645668969231e02a204cc05520ee2d948b38b6c80b7016c5a38b1f01d62c4202dc0f9123e2c7201dc3df0899000e00a800d000600ec02d80a50132027e52c8abe81330e94312842902061de40089143159e2af456a8ad70a9a08ac0c84093959e062c5b6405b801a2bd400a800300b604341e8903b001a0bc40068b00811f2c042fa8bb715e1016e01d8015001a016c04f80111696329c585854d230a1dac2d69177195d016e01d800d22862b0456782cb083a023c55e812700b62b540088ad30a8e1da437887191c5e032a02dc41d0a9a08ac3b486e30de2016a047cac1159e1074165808f15a6151c7aa81570ed21d5c10e871920d241ec7cc8ac8811f2b3c20e801111aa2b5201dc0030846133401d810302660884354812d011e1f1c237849b09320e64397403b80060054006801f0076156c04983a71d4a04343f781a5063639d401583d90c6617d4225836c8127005401d800d03162afa01dc003002a00340e78003002a003401d8a5915a500ee04980990076004405f83ad0406133455f84231d320e943e08edb0a520e1c3ff807e8133004405f8099002202fc0498abf0e1a1f0205fc3a500be43246ea80e922be0ed40a2832d066639443984099958a2b7c19f8b348127299c55f4003801a2bd400a8099012600340018273017b0bc45804003801a024c57d8003236e2bb2058d1db15d9000e0018b14815b0b4441740998126005400680a3013102a63668ad2814701a4738409f8d1a2b1a04ccacd03162d92049c053002a003457d8fdb00563e8c07f80e7037e16ea029c00d00a501d620e81bc80a701a40298e711599014e20a8f1e8077011478f8ac880671f045684017875201741da833302821ac42398fd5010d0056579800d801a00ec00b8015193e009c0198031013e326c76386590e760efc27983d90eda1dac72f8e0700a600fc360864311123a4483181b7055e077438386c514fe151c857871d14a9014e61688cb09fa323a00bc00d0076005c01381f51112301a00bc0330846003401d8027003e133402983b31d32005c02e83a7021a1fbc0d28e7507460f643298ed521b20f3c3a48f271c0e047c7488c06802f00ec0068033002a13340138075021e301c44480a702f60ae408f801680eb327c10c84c310cd014e0068015007616d200ac00d00760efc3b78e61002a009c01881f51da6301a00bc13717050056006803b004e00cc018801f09a2005c08680930e760efc32c83d90ed6139485182d520d61c942318e070c8e028c72580150b462014029851d1782348c6ab4053808a360c7638d80802b014c2d9851501320da400a80748147283c54090af14ad026627b8214812704341d3805d003e108c3f785c51cea0694323864100a60eb41d1903107c9005e01984d1001a00ec01380310e760efc1ec876d0da602643568093002e450c5c1409988c6024e0739077171d014e01380451b0630dc0498d84807700cc01883a5013e1cec1ec803b028615dc8d9403b8066027c029800d007604347d38011193a071c603409186fe14dc1bd403b80a600ec0a5800d006207d40598c9704d642ec4078c1d0246308a029c09f001a004401d8033074a01140188053193e16dc1df873b0cb21dcc1ec84e50f0e152c6478099014635fc6c2828301ba199433480910d32265c67940a380a600c4006801100761cec1ec8033013e1964272854b0b6e02641af8c8f00ba0e941d880a31f4e435c21383a3085202a43278577050222f2054c4d708c5028e0298033074a00ec008809f00ba0ec4098800d193e16dc018873b07b202641df87750dfa07d405984d7192e12ac476866502c634a204cc3a5021a)))) (q (q (ReplayFast.packedGroup 6 0x2a019c003001a09240139025181d006600180190019002601d80090492000c013803315b100ee01d87610013000400480150076010408283d10066087a020c009002a0004842803b006602c457d403b806600d60018b00806700240018031001a0efc124876d004e1cec72f83d9006a010401983a7008600ec8d94043801200341248003006a009c02080330a8a00c439d83d9077e1dcc393876d0e22397c3b583170afe010c46585630c66015c2af9185008e102202bcc250832314a023c3a70492108c4e1845e808700341248003004e0c5c0234033a37a0efc3b68e5f062e00cc607870900da3012019c3bf00621db438883170066309c1dc904680670c5c01940418492009c18b8c14806b00c439d83d9077e1db472f8249004e0c5c00c80350082103c0f14041874e0434233803b8c66186a01ac0310e760c5c05c4033a3b6300200cc249136500260048003001a0c5c005c249004e403c5bf4009a2862afa001c019008a2bdc0088019160600cc001826d000600cc00c8001001223a40058429020e02847f184a100260f14071876d00860b1c38888c880130ec40048001000600cc1d4805d0032002c214810707463e9c1b584a1078a1dcc39382230826093c59583351635002e00080190446002c01a91ad15e900d600c8aec801700ec004c033000604347d3800100320024005803508521de402d804100ae2b8202dc001008645dc59b40578446175c0208aea806b00d45958171161500d6111803515b62c1c020c2230f4203ec23b8fba801700240198003021a3e9c008855b0392015c0008019194e2b94598822503be2dac2d48b710b9e1c8c3888f42801300cc00180010ab63a9c01583bf001244fa001c01915f601040198019000623a4005400380060924020804d0762006400881b50f720dfc08f83e9077e1dac3b281a715f9010600c8afb0066016c020803b096e1e943b68ebd003239c41ef802b23621034576405b8082000c00c8afb003212dc01d83c50ee61c9c4e6404391822b7a020d0c90006006457d814f15b1000e001803b098a00542d684d90b5610ca01dc01915dd00d62a681568067450c55f8019803200340228011006632e200cc019008209b402180350076004402d403b8022010c020803500320034018810d1f4e0efc39d87730ed61dbc1ec87271c0e39844c880670faa00ea033c57b1865016e0d78c1680af0e9402e83ad08460e8c2a88333021a13343bc839d1d3209da021c01900861bcc0204043808223a402140538dfa058a021c041006a006400680110086014c65682490022015c04d8c8d078a1dcc39381d321be1d646a640578762163c4a48ebb211a0b4414482a504f615dc1144053806a003400890c9191a32b41df87730e4e074c86f8c788087003412480110b5206d41334041802200d48a18b9e8077074c1288c09066e306200cc019006b0034019c0310ab60efc32c80098e761db43b987270f5e1c4488f85e10a9a00241e4873680131c44111914d233209342968008803340940088ccc801300242a487370b0e161430c84db0f2100262fb85f90b1100160008015001a001404f8abf0caa081c0ca4005801a0012001c00d03aa000400a800d0006081408583ff0bce2c041378af08007000400a800d0006027c1038101000a19541df876d0e9601a44ac4005800a028c5664005806a2462001c01f001a0054000800300320044004803300d20012019c01f001a005400080030b4a0066004801914b22bb455e8ad500fa2b4a00cc10f0caa45541038aed077e1db43b5874b1296381c4ac8abd02d22b3a004d0c9221609642d585af2192024c834821d221600240c58ac11a9e2b52004cb7900862dea001c00d0005001652c80331d8e2b4a001caed00d20efc3b686d3157e17b457d40018002000c00a8005001a2bd41d381070bb602f4003c3a7020e176c21482091cfa037c7d79039064e0b4c05585bd0b8e201c7be4003800600340048ac715de0984003400995de001c07a8abe800f3adc3b686d320ee2afa002c0010006005400680050076001c57a8aed00322bbc075804100222b9c572841d235d001e01d800d002a000c000800515ea01741d389050a8600440038c53162a169c58c81831d5d001e00c8aef01d601741d389050a862b641658121018e1b7c8118009000e1bbc0fd40419d6e1f1457e403b801a00540018001000a2bb457a801915de03ac1658ad9024201ec5814019808a00648858af68033011400c8af7074e0c6c57a83b1009a1ee425682d1051609ec04782090b5a430416e4019808a2bdc1d3831b00ce1ca2002c019002200140018015001a015c00887f715822b0c5698abd01d607f200cc00d0006001400c8b1d16162b1c5708b4b211204843f586d0803300645608ac315aa2af407582cb024201ea00ccf631e3d001600a800d003200440228005159201545a84005846e00443e885a5023e015c01d8ac115a22b4c165854709d6395c002856080773d8c83b80550db21b440e08b14803301140008003002a003400f805315ee01dc00c81ad0f7e00ea00ccfb500320102029c00d00062bba020c04100a62c2c5638931194d014e26283bd0eda014c3698f6320ed014e5608129159d01065618b27163a314c5908f6300e900ee83b86d30eda015475b8b248003003457d800d0006) (q (ReplayFast.packedGroup 6 0xd8c0008d23052d01de01a8387007e030c03380a501720464465814900ee028c21c80c480ef151c03b8ff9015101de3e1807681730e9c033810d210a176c0a483631a461b841c381490172049c165891705a225fa05cc199017102961c380a5022e04661b181ed02ca348c4964117874e043403740fb893a1bb406640d99e563e12061c00b0186043c478801881872964005406180c210a41d14067802a00ac0088066816303b403d83cb00ad01de20d80c280cf01dc0338035021e198c1e5803300a600e44658fe3016101de033800b11e2043a033c01900ee036403340b18292056c05e8035024202c206cc8b9210a0524087819900a502c601f82a906261b22045c6370d39019e033800a80ef00cc331803480cf296400c4041830a014a015c02b01a100ee26384bb01bd00ae19f80350056198c01d402b8056005201dc077007500ae03b802b086e0f8c1ef80670afe08ac02040678162019c015843707c6035c25183df086e16b40bb402b80ee055419f802a80eb16b4066407386c610dc0ba406782aa01dc04580630056019c08b807302321f2c07d407380ee0554031802b01620364251841107be15140f789a10b961c643a4877d0c6618d431d8ffb1eb601d40a4807301ce0d3c1058307058e1f2208bc08b00ce00e403b815500c600ac1ef80b104e60f4487d816301ce05240b581130232128c018907c80cf01dc0aa808b00c600ac1ef80b100ce0364208812d023203ec0b38116825b05bc0f786e302d9036606287cb01b1019e03b81550116018c01580b100ce044c3bf811880cf01dc0aa806300560f7c0588545025a0524085820502e210444d0816f0e923fec033417184de01b20b5c5450c7605ca096c3df0a8a18ec096806d0946172a096c4f30aca0dc2045c15500ee022c19f81710055022e045815500ee02c40968a5901ba00ac09984110e063fea096c16b025902c603b815502f6018c015818b02f6060c05885e7003102c603b815502f6018c015818301623fec3a49111017a03fc7d180188163052403988e91f46019c07f81a3016105d628581748307060c03b815502f6018c015818b8f9600d20c1c10f00ee05540bd80630056151401a8ffb0e921b9420b8183017a44cc0098189a1f600620c1c07702aa05ec031802b029218ec2a28183003209cc2a08052830701dc0aa817b00c600ac2a2803503033fec3a486e5082e02f20bfd1b7017905ee19f800a82eb348c287413ba18e04ea077c349036101460778856809f0a2402840218042013a03fc57500fd05c63e5812c82df1514350837082db01a47a4806682d7062c08c403b805600ec01a4169815e00d20b0c3290ebd00ee01f803b055100ae01980150016010c0868035005640ec7d38169003100ae01a810d074e3a94037802b02d205ac07d80690a8a0584791416b874e043403780a5021e00fc05e88cd00a505a61aa80528003000449d40d5800203520b2c00108d1058e0008d0282c3000432b415b80023ba20abc00108f1054e00091a2829f00045d3414d8002376a0a5c0011bad05260008ca2826f00045f4413380022f9a098c0011a7104b60008aca825700045d9412980022faa091c001197d046e0008aa4823300045ad41178002359208ac0011b51044e0008dd0822300046ee410f8002330207dc0011b1903e60008d8681db00046e440eb8002371a06fc0011b9903760008be281b7000469a40d980022d5a06bc001197903460008cc2819b000466240cb8002374a063c0011b9503160008d888187000468240bf800234ca05ec00118b502e60008ce88163000458740ad800233ea054c00119e9028e0008dce813f000469b409b800236aa04cc0011b4d024e0008cb0811f00045e940898002369203ec001152101ee0008b5480eb00045af407380022cea036c0011ac101a60008d5080cf0004596405b8002346202bc0011abd014e0008c82808f00046b3404580022f92021c001181901060e6887680771b1c11587b6806b000457c4033800232ea00cc001192500560008c6e801700045ca4009874e10a40838464800b16b426940038b320e8a000c001006600d2000c0030012000400a8019000a08143e788cb022200ac763826f1911000e0048001002a0064005800316e600143e788cb0056455c599401980162bec00c803b0ec200d201dc4b7077a1db401d80098012169400a403b8e9600d400588e515fd00d6005803480671d8400cc0030016006412489b08013002c0048b028033002c0228af70012002c00a8b0322162b62006c107085209a47f1400b801a0bfc00682490006009c0188009182e002c2d1827c8017000c0068249004e002c00c84d7016614f4601401980060034124802700160064019893d008a00240cf803b070e05d426588ab098a30a44a181db0d7e00f45de403b80660024001800d0492009c0058019182e46f4059803b074e300c26280af1d6e207460287750996014c037403b807613147358b7e80772e0452185a31855002e00680030492009c0228c0b000600340188249004e09f4004800d000609240138019237a00cc01d8c17075e002c2d1851718220efc3b687731cbe1c9c3c384ab180a30644658c090c6e0cdc2b1824f0d32150c0f8403b8066006401d84cd08460e9c08687ef08ca0f6431990d919ca1d4201dc00d0006) (ReplayFast.packedGroup 6 0x1b543a680472246028c8c0814a808f01b48c0804680b700d404f8dff00b5015e01a80eb1bfe015a02fc043018e0f1c0444059808602fc02c80c680bb01f41e3811a800b001402140498086012409e8082809718e40338ec4802f010c00b8001076a050472d4017808611cc3a380d3002d01060218a59011500fe02a80b8802f010c6c88109028210bc07283b5002e1f1c22c846e8077017c02140379f0611b200ec411006d005e055813f064a021a007c043219200ec014801d1baa003c01d83b5028a3d1400b401d807603a4014400f803e003c1da803b0052108c338803b02720ed41ca8150801f133c09c83b5007600a475a866d1d76108c01f800f11b2017c86483570496085c819814521a20fcc04e81491bf244542e6869f0ab2086c1d1845d2155003e00e800f0cc200fa00ec00f007e432404e8139099e23641da85c321a1003e01f8139099e236401d83b5206a006c007801d009a012c024802907e6108c34f85d10ce20d1c034802722be257482782b704a606aa01fc4cf0272404c014803ba012004401340178cf2051c061400991d200240038011018a00540688041017a014c6c787130e02005c00c8e13024600ec0dc80328077004406880170032010c88b85a901ae04740664017800e02f40628011207600ec0194009800e031416d80430752156c02e815502d2002400c8209002e05540594017817202f41d882cb007e2342004c035049200440644007814a031416d8007028615dc004801700850026021858f001202cc06282db0286041c7d384290a5e02ec1d484d700f20ec42b6806080f310dc16d838105ca1a2416981eb00f216a40b240c9803202de02980b701a10316052826d029101e64778933119e24840b4807881870cb4043407d9f6a01f2028c05f133d00ae0648fc900a100a60158028808700ac02140b9821e024c00880b1878e034204dc059013502b606d8059019502960158011005102460f4915c80ef105c7ec82cc80cf3f7420890868053010c000c001006500160a683c70229000603380050052000201dc1b901a100061f180010702229a014c02902aa02cc0b483e3000200ec2d780768053005402680290b1e40d41f18001021e0244056803481231ee42c7810f026a007c19e804d206a0ec40738157014a08142d784d3012203bc1f885c9032d02b60b180ad0292029408585af0972134c48640ad8c762752014c3e3000200a41c0820912a900a600083e3005205540b480b300ee16a401d40298052433400a4029802a3f6c00783b106560f6c0a484e10b5602f41c38028811704ac0998059026d001603380050116002c01a80ad02d203dc25d83b1009a411436b86fb1fbe0572056c0050029022e03d825f011602a609b83c7011d022e01690450daa4104049407b84ca04c2037c0db019621cc04c4005800a01bc03d90cd02021d1c045803480f7002c03d80348117034408780d7048a024a03dc02d0162034408780bd0a8a0362037c07b219a02a4005803501aa00b403586d10eaa01bc06b400581160d2c056812f020202a400240b181e202f2056c03501a215340c0408b81aa01ec054808b001502a68af9035046a006c09d408b806a4334016806b0da21d5403780cb219a026478685ab014501ee0a4800b01a20ac405e4005800a05f2033c067006500ee01d84d911c5019e0338027002a00041f184bb016605a4471899b00ef0e1c46d407382d20052033c03300ce009a034c05f0389019e033917507b6002a033c02700ce23a4005803308420522033c0d100ce014c0198069006a0524005858f02ae01cc0568743015101ce2a682cb082e14ec3a98ffa80d3014c01980350a9a41a410e8f5d1ed61c4a033c14900a6019c03480f900f602240e9911f1cee3c6a034c7970db21c5c88f801880cf018c0a4806701f203547064067876201342a687970db21e8c38b911f1eba02a410e8f128073151c045402b8056004401c810e807f3fd435d83a2807300e401a803f0186019c03480b9029202c431d8077017a007c0d2878d00e6169400c40b1803e06940194069807200d401f80c300ce02e403480b11ff61d4424e818d00a502c608580f900ae0814137406982160e9c8428e75016201a431985430a8101de20b80f313a900e601a803900ce030c01f801f00ee00cc06f81491ff61d4438b8067018a1e343e482cb0179037e06180350072043446580330b4603167fd80fb0ea100e601f80c300ce007c03b8039029200cc31d801900ee16941f183870b4e142c0008988807300e40c440b180ba0e9c482407791960692039c3e3000201ca037cfef012500fe01a80c300ee16942d1803f0972134c08b81210292142c05880c4807f030c01f8077006a16940378149003202f43e180d680df232c08b403f80ee168c01f814900de02c428584b909a603161f18001133902c631b863b01bd01be01f80c300ee1694033806f074e03fc10a910d02bd01be06183a700ce03fc037403f818600d403b85a50232168c26984b9024200fc03683cb018900fe018803f024e1c84058412781f2327c1ef86350f05048610583e30002257a08cc0c3119600d403b85a5022f006405cc3cb00a501de05c8077006a030c03380a5029200cc0ab863b02c62752052c3ff014902e603b80c300ce02e400c810d8836048a05cc273014b))) (q (q (ReplayFast.packedGroup 5 0x1bec00e811f0282015408885030225007602180050292004c0088017000e03f407a8035005a019436a8e61046e44a46fa401780e2010a009c043000a001c00b8aa101aa004c866800f0292003402d80cc802f010c01f8007008200340668021003e008400b801c8043010c3dc80430076008421483b1074a0e8c0098049000a05240068141027e0cbc055804f00fe15b48558e430cbd008600680cc803f010c0028149000e04bc0108141001a008c26a832f023e004c01a8059003e1994025803700ae080c4b3401f808604bc0a0800d0046135400380050292004c06d801f0672011c02782031299007602187b9008600340028007007200d4016814900be00740374025804a010a02dc03500b200b403586d10eaa017431c805a80bb03ac786808880b71b5c71886d10eaa00d476280991e1a028a02cc0c7019618e46b140398086128401186a502820582010c1530f1204aa003c0070037043c01a8031000a00340a4802109d600e406640058086001400d8eb3020a0814884401b8036002a002c043000a42140004005800a010a022c0a900850096009800d006a003c2c7812f219a03740948045011e1f6c3ae813680371fdc00d40218026048a00dc04300c60016002812f0082010c002812f0052005c0068124800b010c01481090cba006c1d8808d001a004c002834b038602d415b872b0b61001600b800d09ae061c002401b808600a4084916e8027169401480430036020412986b3025e040c12b8179011a05f405a82c5219a003c010801308ae0e041fc40138086020412982550d660094009812f0206095c0bc808d016a0adc0d582c5014e0034007871f0e6a0212002c04300f6003401a801709ae01bc02d8005122a022a027c04304ae41a200dc01b001a005c26b805b0b4a16ac020404980ba010a01bc05901d9006e2d28028801b00342d38028801b010c0308429003600dc2d6804900820e9c0838fe3001a004c09f80e308a20302024c5ad00c200dc8428040800b010c04d8004806f010c48987f70015007e02180ad0225006e021805b00c2005c00d8109016605242d3803707621ee4067804901660054021801f006e0ec40278fb5068a010c01a80af103a206440b84af05c202b44118649022500de021803500f601bc05784af1039006e2d380430852451c00d813d00b6018400f8035006e0ec47da804f068a019c07e80af101a20740ac881880cf018405940378086018400b803500f601bc05784af04e9006e021842900c2005c3dc865d01c2006c0108eb3006e01ba030c043025e0d5c3ed8001020613440be405ba10a0282023c0350022015c02d90450da2) (ReplayFast.packedGroup 4 0xd400780d101ae007400b8803002602f420e8f96803b0024005801d0125006601a812300220024005801f01a1001600c8004804300d40aa80b31dd5007e3c9800c803b00c475189990da22aac36a401b80a2010a00cc31f0085005e04a80428003010c000802680271acc021400d80020062003c00106bd0016000836080070ed40214001800a02f401a80070022000c0078029000200340098149040e02cc00a8053015e16ac5a183870246025c30380cc8027010c001800f0002018c002814f076a001c0088035005a01ac36c86d10daa1c5c7028e61005600f402682a900f500360038035030a1d042d581228007001c2d58007002200a400683a5070e000a006c0070022034406b800d083a001c01a8093048e01d2001c04300760ec485e841f20d21ee41e98002800f043c02a8001800e0004087805309e600d401787b28003001c00588b90066005c002810f017a010c00080130b4e0054066854700ed005e45c800507fe0524087817f00650006021910b11720002009c0b10125003600280bc800f002400540058086001c00980250036004402287b90086004c0128007003600440228137000a0524006812902560ce40a080dd096a0cbc027866509ae2612009c043000e00140a4800d006a00b40098011002e03f407a80650dae)) (q (ReplayFast.packedGroup 1 0x34400f8122800716a401a800d001e02cc0088073074a0054066833b098e008440e800709ae000c00d80050ad215b404880b6801f002400580110032) (ReplayFast.packedGroup 0 0x3014a0002001c0010012002c01a80110006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24475 : (runProg 6 (evenMask 217) (s24475,get4 s24475 0) p24475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h34 h36 h38 h39 h44 h68 h72 h74 h85 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s24475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4542,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1133,Z6095,Z1133,Z1133⟩,⟨(R u44 Z2233 44),(R (R Z7037 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z347 u72 72),(R (R Z4826 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1358 u74 74),Z6476,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2407 u39 39),(R (R Z7206 u10 10) u74 74),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3264⟩,⟨⟨Z700,(R Z5128 u36 36),Z700,Z700⟩,⟨Z1547,(R (R (R Z6761 u10 10) u68 68) u74 74),Z1547,Z1547⟩,⟨(R Z2588 u98 98),Z7367,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3491⟩,⟨⟨(R Z829 u72 72),(R Z5670 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z6886,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2824,Z7656,Z2824,Z2824⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4748 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1151 21),Z6168,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2299,Z7065,Z2299,Z2299⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4856 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),(R Z6616 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2435,(R (R Z7239 u10 10) u74 74),Z2435,Z2435⟩,Z3297⟩,⟨⟨Z726,(R Z5342 u36 36),Z726,Z726⟩,⟨(R u91 Z1585 91),(R Z6788 u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2642,Z7425,Z2642,Z2642⟩,Z3545⟩,⟨⟨Z920,Z5820,Z920,Z920⟩,⟨(R u101 Z1903 101),(R (R Z6916 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2889 120),Z7721,(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4776 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u85 85),(R (R (R Z6204 u10 10) u74 74) u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2345,Z7126,Z2345,Z2345⟩,Z3187⟩,⟨⟨Z637,(R (R Z4888 u8 8) u72 72),Z637,Z637⟩,⟨(R u91 Z1428 91),(R Z6715 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2451,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2451,Z2451⟩,Z3327⟩,⟨⟨Z765,(R Z5436 u22 22),Z765,Z765⟩,⟨Z1631,(R Z6825 u68 68),Z1631,Z1631⟩,⟨Z2697,Z7480,Z2697,Z2697⟩,Z3615⟩,⟨⟨(R u91 Z970 91),(R Z6007 u68 68),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z6955,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2933 121),Z7793,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6303,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2377,(R (R Z7185 u10 10) u74 74),Z2377,Z2377⟩,Z3210⟩,⟨⟨Z668,Z5021,Z668,Z668⟩,⟨Z1504,(R Z6737 u68 68),Z1504,Z1504⟩,⟨(R u121 Z2529 121),(R Z7299 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3385⟩,⟨⟨(R Z802 u8 8),(R Z5488 u22 22),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1657,(R Z6869 u68 68),Z1657,Z1657⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7541 u104 104),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3663⟩,⟨⟨Z1016,Z6054,Z1016,Z1016⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z7010 u104 104),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u57 Z2954 57),Z7834,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z3986 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4726,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1137,Z6110,Z1137,Z1137⟩,⟨(R u44 Z2242 44),(R (R Z7042 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3074⟩,⟨⟨Z352,(R (R Z4832 u8 8) u72 72),Z352,Z352⟩,⟨(R u91 Z1380 91),Z6486,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2416,(R (R Z7211 u10 10) u74 74),Z2416,Z2416⟩,Z3270⟩,⟨⟨Z707,Z5147,Z707,Z707⟩,⟨Z1551,(R Z6767 u68 68),Z1551,Z1551⟩,⟨(R Z2592 u98 98),Z7383,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3509⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5759 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1885 37),(R (R Z6901 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7662 u104 104),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1162 21),(R (R Z6173 u10 10) u74 74),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z2311 101),Z7078,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z570,(R (R (R Z4860 u8 8) u36 36) u72 72),Z570,Z570⟩,⟨(R u27 Z1398 27),(R Z6628 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2439,(R (R Z7244 u10 10) u74 74),Z2439,Z2439⟩,(R u120 Z3301 120)⟩,⟨⟨Z742,Z5366,Z742,Z742⟩,⟨(R u91 Z1592 91),(R Z6794 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,Z7432,Z2647,Z2647⟩,Z3551⟩,⟨⟨Z927,(R Z5958 u68 68),Z927,Z927⟩,⟨(R u101 Z1941 101),Z6926,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2896 120),(R Z7773 u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4785 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,(R (R Z6218 u10 10) u74 74),Z1201,Z1201⟩,⟨(R Z2353 u38 38),Z7158,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3198⟩,⟨⟨(R Z643 u5 5),(R (R Z4902 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1449 21),(R Z6722 u68 68),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2455,(R (R Z7279 u10 10) u74 74),Z2455,Z2455⟩,Z3352⟩,⟨⟨Z771,(R Z5452 u22 22),Z771,Z771⟩,⟨Z1644,(R Z6835 u68 68),Z1644,Z1644⟩,⟨(R u37 Z2712 37),Z7486,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3632⟩,⟨⟨(R u91 Z979 91),(R Z6018 u68 68),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2070 57),Z6973,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2940 121),(R Z7805 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3874⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R Z4807 u8 8) u22 22) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6334,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2381,(R (R Z7190 u10 10) u74 74),Z2381,Z2381⟩,Z3234⟩,⟨⟨Z673,Z5033,Z673,Z673⟩,⟨Z1512,(R Z6746 u68 68),Z1512,Z1512⟩,⟨Z2548,(R Z7312 u104 104),Z2548,Z2548⟩,Z3441⟩,⟨⟨Z807,(R Z5494 u22 22),Z807,Z807⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6873 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2780 120),Z7552,(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3670⟩,⟨⟨Z1030,Z6068,Z1030,Z1030⟩,⟨Z2170,(R Z7014 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2976 121),Z7843,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z3998 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4735 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,Z6126,Z1141,Z1141⟩,⟨(R u37 Z2278 37),(R (R Z7048 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1384 91),(R Z6572 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2424,(R (R Z7229 u10 10) u74 74),Z2424,Z2424⟩,Z3277⟩,⟨⟨Z717,Z5177,Z717,Z717⟩,⟨(R u27 Z1559 27),(R Z6773 u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2616,Z7393,Z2616,Z2616⟩,Z3519⟩,⟨⟨Z887,(R Z5776 u36 36),Z887,Z887⟩,⟨(R u101 Z1891 101),(R (R Z6906 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2837 120),Z7673,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4757 u8 8) u72 72),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1173,(R (R Z6185 u10 10) u74 74),Z1173,Z1173⟩,⟨(R u101 Z2320 101),Z7092,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3155⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1403 27),Z6656,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2443,Z2443⟩,(R u120 Z3307 120)⟩,⟨⟨Z753,(R Z5379 u36 36),Z753,Z753⟩,⟨Z1606,(R Z6801 u68 68),Z1606,Z1606⟩,⟨Z2662,Z7460,Z2662,Z2662⟩,Z3569⟩,⟨⟨Z933,(R Z5966 u68 68),Z933,Z933⟩,⟨(R u101 Z1997 101),Z6935,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7783,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z6238,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2358,Z7170,Z2358,Z2358⟩,Z3202⟩,⟨⟨Z648,(R Z4954 u22 22),Z648,Z648⟩,⟨(R Z1494 u85 85),(R Z6727 u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2477,(R (R Z7283 u10 10) u74 74),Z2477,Z2477⟩,Z3372⟩,⟨⟨Z775,(R Z5462 u22 22),Z775,Z775⟩,⟨Z1649,(R Z6853 u68 68),Z1649,Z1649⟩,⟨(R u101 Z2732 101),(R Z7504 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3639⟩,⟨⟨Z992,(R (R Z6034 u10 10) u74 74),Z992,Z992⟩,⟨(R u121 Z2100 121),Z6988,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2944 121),(R Z7809 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3881⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4814 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1329,Z6354,Z1329,Z1329⟩,⟨Z2392,(R (R Z7196 u10 10) u74 74),Z2392,Z2392⟩,Z3247⟩,⟨⟨Z680,Z5079,Z680,Z680⟩,⟨(R Z1521 u22 22),(R (R (R Z6750 u10 10) u68 68) u74 74),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u34 Z2558 34),Z7319,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3449⟩,⟨⟨Z815,(R Z5508 u22 22),Z815,Z815⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z6877 u68 68),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u120 Z2791 120),Z7558,(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3692⟩,⟨⟨(R Z1040 u68 68),Z6079,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z2219 u108 108),Z7024,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2982 121),(R (R Z4006 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4740 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u85 85),Z6154,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z2287 37),(R (R Z7052 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z544 91),(R (R Z4847 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z6600,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2431,(R (R Z7234 u10 10) u74 74),Z2431,Z2431⟩,(R Z3288 u56 56)⟩,⟨⟨Z721,(R (R Z5317 u22 22) u36 36),Z721,Z721⟩,⟨(R u27 Z1570 27),(R Z6778 u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2627,(R Z7403 u104 104),Z2627,Z2627⟩,Z3525⟩,⟨⟨(R Z908 u22 22),Z5793,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1896 101),(R (R Z6912 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2845,Z7682,Z2845,Z2845⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4767 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R (R Z6198 u10 10) u74 74),Z1193,Z1193⟩,⟨Z2333,Z7114,Z2333,Z2333⟩,Z3174⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R (R Z4876 u8 8) u72 72),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1424 91),Z6698,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2447 44),(R (R Z7263 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3319⟩,⟨⟨Z759,Z5401,Z759,Z759⟩,⟨Z1622,(R Z6820 u68 68),Z1622,Z1622⟩,⟨Z2683,(R Z7466 u104 104),Z2683,Z2683⟩,Z3575⟩,⟨⟨(R u27 Z945 27),(R Z5986 u68 68),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2009 u104 104),Z6942,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u120 (R Z2911 u104 104) 120),Z7787,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4797 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1238,(R Z6263 u104 104),Z1238,Z1238⟩,⟨Z2370,(R (R Z7177 u10 10) u74 74),Z2370,Z2370⟩,Z3206⟩,⟨⟨Z657,Z5011,Z657,Z657⟩,⟨(R Z1499 u85 85),(R (R (R Z6731 u10 10) u68 68) u74 74),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7289 u10 10) u74 74),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3378⟩,⟨⟨Z793,(R (R Z5468 u22 22) u36 36),Z793,Z793⟩,⟨Z1653,(R (R Z6859 u68 68) u104 104),Z1653,Z1653⟩,⟨(R Z2748 u85 85),Z7533,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3645⟩,⟨⟨Z1005,Z6043,Z1005,Z1005⟩,⟨Z2117,Z7005,Z2117,Z2117⟩,⟨(R u57 Z2948 57),(R Z7814 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3890⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4819 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1351,Z6398,Z1351,Z1351⟩,⟨Z2401,(R (R Z7200 u10 10) u74 74),Z2401,Z2401⟩,Z3259⟩,⟨⟨Z687,(R Z5090 u22 22),Z687,Z687⟩,⟨Z1539,(R (R (R (R Z6756 u10 10) u68 68) u74 74) u104 104),Z1539,Z1539⟩,⟨Z2574,Z7341,Z2574,Z2574⟩,Z3471⟩,⟨⟨(R Z824 u72 72),(R Z5615 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1812,(R Z6881 u68 68),Z1812,Z1812⟩,⟨(R u120 Z2795 120),Z7566,(R u120 Z2795 120),(R u120 Z2795 120)⟩,Z3727⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z6086,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u44 Z2226 44),Z7029,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4038 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1134,Z6098,Z1134,Z1134⟩,⟨(R u44 Z2235 44),(R (R Z7038 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z348 u72 72),(R (R Z4827 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1377 27),Z6477,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2411,(R (R (R Z7207 u10 10) u74 74) u104 104),Z2411,Z2411⟩,Z3265⟩,⟨⟨Z701,(R Z5138 u36 36),Z701,Z701⟩,⟨Z1548,(R (R (R Z6762 u10 10) u68 68) u74 74),Z1548,Z1548⟩,⟨Z2589,(R Z7372 u104 104),Z2589,Z2589⟩,Z3495⟩,⟨⟨Z830,(R Z5710 u36 36),Z830,Z830⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z6889,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R (R Z2827 u39 39) u56 56),Z7657,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4749 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1152 21),(R (R Z6169 u10 10) u74 74),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z2304 101),Z7070,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4857 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,(R Z6618 u104 104),Z1394,Z1394⟩,⟨(R u44 Z2436 44),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u120 Z3298 120)⟩,⟨⟨Z728,Z5345,Z728,Z728⟩,⟨(R u91 Z1586 91),(R Z6789 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2644,Z7428,Z2644,Z2644⟩,Z3546⟩,⟨⟨Z921,(R Z5953 u68 68),Z921,Z921⟩,⟨(R u101 Z1904 101),Z6917,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2890 120),Z7728,(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4777 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u85 85),(R (R Z6209 u10 10) u74 74),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2348,Z7141,Z2348,Z2348⟩,Z3192⟩,⟨⟨(R Z639 u5 5),(R (R Z4891 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1429 91),(R Z6716 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2452 44),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3339⟩,⟨⟨Z766,(R Z5441 u22 22),Z766,Z766⟩,⟨Z1640,(R Z6827 u68 68),Z1640,Z1640⟩,⟨Z2700,Z7481,Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u91 Z971 91),(R Z6010 u68 68),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),Z6956,(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56)⟩,⟨(R u121 Z2934 121),Z7796,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3861⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z247,Z247⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6317 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2378,(R (R Z7186 u10 10) u74 74),Z2378,Z2378⟩,Z3211⟩,⟨⟨Z669,Z5022,Z669,Z669⟩,⟨Z1506,(R Z6742 u68 68),Z1506,Z1506⟩,⟨Z2537,Z7302,Z2537,Z2537⟩,Z3390⟩,⟨⟨(R Z803 u8 8),(R Z5491 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1658,(R Z6870 u68 68),Z1658,Z1658⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7542 u104 104),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3665⟩,⟨⟨Z1019,Z6058,Z1019,Z1019⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z7011 u104 104),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2955 57),Z7836,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R (R Z3990 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4730,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1138,Z6114,Z1138,Z1138⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7044 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z429 u10 10),(R (R Z4835 u8 8) u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1381 91),Z6498,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,(R (R Z7212 u10 10) u74 74),Z2418,Z2418⟩,Z3271⟩,⟨⟨Z711,(R Z5155 u36 36),Z711,Z711⟩,⟨Z1552,(R Z6768 u68 68),Z1552,Z1552⟩,⟨(R Z2593 u98 98),Z7384,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3510⟩,⟨⟨(R u65 Z859 65),(R Z5771 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R Z6902 u10 10) u74 74),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨(R u120 Z2833 120),(R Z7663 u104 104),(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R (R Z4754 u8 8) u72 72),Z35,Z35⟩,⟨(R u21 Z1164 21),(R (R Z6174 u10 10) u74 74),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2313 101),Z7081,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1399 27),Z6653,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2440 44),(R (R Z7245 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u120 Z3304 120)⟩,⟨⟨Z744,(R Z5375 u36 36),Z744,Z744⟩,⟨(R u91 Z1596 91),(R Z6795 u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2649,Z7439,Z2649,Z2649⟩,Z3563⟩,⟨⟨Z930,(R (R (R Z5961 u10 10) u68 68) u74 74),Z930,Z930⟩,⟨(R (R Z1957 u98 98) u104 104),Z6929,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u120 Z2898 120),(R Z7774 u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4786 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,(R (R Z6222 u10 10) u74 74),Z1206,Z1206⟩,⟨(R Z2354 u38 38),Z7159,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3199⟩,⟨⟨(R Z644 u5 5),(R (R Z4903 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u21 Z1455 21),(R (R Z6723 u68 68) u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2464,(R (R Z7280 u10 10) u74 74),Z2464,Z2464⟩,Z3353⟩,⟨⟨Z772,(R (R Z5454 u22 22) u36 36),Z772,Z772⟩,⟨Z1646,(R Z6837 u68 68),Z1646,Z1646⟩,⟨(R u37 Z2714 37),Z7487,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3633⟩,⟨⟨(R u91 Z980 91),(R Z6022 u68 68),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z2076 57),Z6980,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2941 121),(R Z7806 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z4810 u8 8) u22 22) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6338,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,(R (R Z7191 u10 10) u74 74),Z2382,Z2382⟩,Z3236⟩,⟨⟨Z674,Z5039,Z674,Z674⟩,⟨Z1513,(R Z6747 u68 68),Z1513,Z1513⟩,⟨(R u34 Z2553 34),Z7314,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3443⟩,⟨⟨Z809,(R Z5496 u22 22),Z809,Z809⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z6874 u68 68),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u120 Z2781 120),Z7554,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3689⟩,⟨⟨(R Z1036 u68 68),(R Z6070 u104 104),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u44 Z2175 44),(R Z7015 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2978 121),Z7844,(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4000 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u85 85),(R Z6138 u104 104),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z2281 37),(R (R Z7049 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4842 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z6580,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2427,(R (R (R Z7230 u10 10) u74 74) u104 104),Z2427,Z2427⟩,Z3280⟩,⟨⟨(R Z718 u74 74),Z5191,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1560 27),(R Z6774 u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2618,Z7394,Z2618,Z2618⟩,Z3521⟩,⟨⟨Z898,(R Z5778 u36 36),Z898,Z898⟩,⟨(R u101 Z1892 101),(R (R Z6908 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2839 120),Z7674,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4762 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,(R (R Z6186 u10 10) u74 74),Z1180,Z1180⟩,⟨(R u101 Z2322 101),Z7093,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3158⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1421 91),Z6670,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2444,(R (R Z7259 u10 10) u74 74),Z2444,Z2444⟩,(R u120 Z3310 120)⟩,⟨⟨Z754,(R Z5380 u36 36),Z754,Z754⟩,⟨Z1609,(R Z6803 u68 68),Z1609,Z1609⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7462 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3570⟩,⟨⟨Z934,(R Z5970 u68 68),Z934,Z934⟩,⟨(R u101 Z1998 101),(R Z6938 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7784,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩,Z3830⟩⟩,⟨⟨⟨Z149,(R (R Z4793 u8 8) u72 72),Z149,Z149⟩,⟨(R u120 Z1231 120),Z6246,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2365,(R (R Z7173 u10 10) u74 74),Z2365,Z2365⟩,Z3203⟩,⟨⟨Z650,(R (R Z4956 u22 22) u36 36),Z650,Z650⟩,⟨(R Z1495 u85 85),(R Z6728 u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7284 u10 10) u74 74),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3373⟩,⟨⟨Z776,(R Z5463 u22 22),Z776,Z776⟩,⟨Z1650,(R Z6855 u68 68),Z1650,Z1650⟩,⟨(R u101 Z2734 101),Z7506,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3641⟩,⟨⟨Z1001,Z6038,Z1001,Z1001⟩,⟨(R u121 Z2102 121),(R Z7001 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2945 121),(R Z7810 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3882⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z4815 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1330 u10 10),Z6358,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2394,(R (R Z7197 u10 10) u74 74),Z2394,Z2394⟩,Z3251⟩,⟨⟨Z681,Z5081,Z681,Z681⟩,⟨Z1527,(R (R (R Z6752 u10 10) u68 68) u74 74),Z1527,Z1527⟩,⟨(R u34 Z2560 34),Z7334,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3456⟩,⟨⟨Z816,(R Z5544 u36 36),Z816,Z816⟩,⟨Z1765,(R Z6878 u68 68),Z1765,Z1765⟩,⟨(R u120 Z2792 120),Z7559,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3694⟩,⟨⟨(R Z1041 u68 68),Z6082,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z2220 u108 108),Z7025,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2998,(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1146 u85 85),Z6158,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z2290 37),Z7053,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),(R Z6610 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2432,(R (R Z7235 u10 10) u74 74),Z2432,Z2432⟩,(R Z3289 u56 56)⟩,⟨⟨(R Z722 u74 74),(R Z5320 u22 22),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1571 27),(R Z6779 u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2630,Z7408,Z2630,Z2630⟩,Z3536⟩,⟨⟨Z910,Z5799,Z910,Z910⟩,⟨(R u101 Z1899 101),(R (R Z6913 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2858,Z7699,Z2858,Z2858⟩,Z3799⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u98 98),(R (R Z4770 u8 8) u72 72),(R (R (R Z87 u68 68) u74 74) u98 98),(R (R (R Z87 u68 68) u74 74) u98 98)⟩,⟨Z1194,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1194,Z1194⟩,⟨Z2335,Z7115,Z2335,Z2335⟩,Z3178⟩,⟨⟨Z618,(R (R Z4882 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1425 91),Z6706,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2448 44),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3321⟩,⟨⟨Z760,(R (R Z5421 u22 22) u36 36),Z760,Z760⟩,⟨Z1626,(R (R Z6821 u68 68) u104 104),Z1626,Z1626⟩,⟨(R u120 Z2684 120),Z7474,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3579⟩,⟨⟨(R u27 Z954 27),(R Z5996 u68 68),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z6943,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2929 57),Z7789,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z4799 u8 8) u22 22) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u120 Z1242 120),Z6271,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2371,(R (R (R Z7180 u10 10) u74 74) u104 104),Z2371,Z2371⟩,Z3207⟩,⟨⟨Z660,(R Z5012 u36 36),Z660,Z660⟩,⟨Z1500,(R Z6732 u68 68),Z1500,Z1500⟩,⟨(R u57 Z2490 57),(R (R Z7290 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3380⟩,⟨⟨(R Z798 u8 8),(R (R Z5470 u22 22) u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1654,(R (R Z6860 u68 68) u104 104),Z1654,Z1654⟩,⟨Z2753,Z7534,Z2753,Z2753⟩,Z3647⟩,⟨⟨Z1008,Z6045,Z1008,Z1008⟩,⟨(R u44 (R u34 Z2119 34) 44),Z7006,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u57 Z2950 57),(R Z7815 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3891⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4823 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1354 u74 74),(R Z6462 u104 104),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2403 u39 39),(R (R Z7201 u10 10) u74 74),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3260⟩,⟨⟨Z691,(R Z5091 u22 22),Z691,Z691⟩,⟨Z1541,(R (R (R Z6758 u10 10) u68 68) u74 74),Z1541,Z1541⟩,⟨Z2580,(R Z7362 u104 104),Z2580,Z2580⟩,Z3472⟩,⟨⟨(R Z825 u72 72),(R Z5616 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1813,(R Z6882 u68 68),Z1813,Z1813⟩,⟨Z2797,(R Z7652 u104 104),Z2797,Z2797⟩,Z3739⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z6087,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u44 Z2227 44),Z7030,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4042 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1135,(R (R Z6102 u10 10) u74 74),Z1135,Z1135⟩,⟨(R u44 Z2236 44),(R (R Z7039 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3052⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1378 91),Z6478,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2412,(R (R Z7209 u10 10) u74 74),Z2412,Z2412⟩,Z3267⟩,⟨⟨Z705,Z5141,Z705,Z705⟩,⟨Z1549,(R (R (R Z6763 u10 10) u68 68) u74 74),Z1549,Z1549⟩,⟨(R Z2590 u98 98),(R Z7373 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3496⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5737,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6890,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R (R Z2829 u39 39) u56 56),Z7658,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4751 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,(R (R Z6170 u10 10) u74 74),Z1158,Z1158⟩,⟨(R u101 Z2307 101),Z7071,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4858 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R Z6624 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2437,(R (R Z7242 u10 10) u74 74),Z2437,Z2437⟩,(R u120 Z3299 120)⟩,⟨⟨Z733,Z5352,Z733,Z733⟩,⟨(R u91 Z1590 91),(R Z6790 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2645,Z7429,Z2645,Z2645⟩,Z3547⟩,⟨⟨Z923,(R Z5954 u68 68),Z923,Z923⟩,⟨(R u101 Z1939 101),Z6923,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2892 120),(R Z7770 u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4783 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1199,(R (R Z6210 u10 10) u74 74),Z1199,Z1199⟩,⟨(R Z2350 u38 38),Z7143,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3193⟩,⟨⟨(R Z640 u5 5),(R (R Z4892 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1430 91),(R Z6717 u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2453 44),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3341⟩,⟨⟨Z768,(R Z5443 u22 22),Z768,Z768⟩,⟨Z1641,(R Z6830 u68 68),Z1641,Z1641⟩,⟨(R u37 Z2703 37),Z7482,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3619⟩,⟨⟨(R u91 Z973 91),(R Z6014 u68 68),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6957,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2938 121),(R Z7803 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3866⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z4804 u8 8) u22 22) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6318 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2379,(R (R Z7187 u10 10) u74 74),Z2379,Z2379⟩,Z3219⟩,⟨⟨Z670,Z5026,Z670,Z670⟩,⟨Z1507,(R Z6743 u68 68),Z1507,Z1507⟩,⟨Z2541,Z7308,Z2541,Z2541⟩,Z3403⟩,⟨⟨Z804,(R Z5492 u22 22),Z804,Z804⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6871 u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7543 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3666⟩,⟨⟨Z1026,Z6065,Z1026,Z1026⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z7012 u104 104),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2974 121),Z7837,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z3994 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4733 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1139,Z6122,Z1139,Z1139⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3100⟩,⟨⟨(R u65 Z443 65),(R (R Z4836 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1382 91),Z6518,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2420,(R (R Z7213 u10 10) u74 74),Z2420,Z2420⟩,Z3274⟩,⟨⟨Z712,Z5158,Z712,Z712⟩,⟨(R u27 Z1554 27),(R Z6770 u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,Z7386,Z2594,Z2594⟩,Z3512⟩,⟨⟨(R u65 Z866 65),(R Z5773 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1889 101),(R (R Z6903 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2834 120),(R Z7664 u104 104),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4755 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R (R Z6175 u10 10) u74 74),Z1167,Z1167⟩,⟨(R u101 Z2316 101),Z7083,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z582,(R (R (R Z4862 u8 8) u36 36) u72 72),Z582,Z582⟩,⟨(R u27 Z1401 27),Z6654,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2441 44),(R (R Z7246 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u120 Z3305 120)⟩,⟨⟨Z751,(R Z5376 u36 36),Z751,Z751⟩,⟨(R u91 Z1597 91),(R (R Z6798 u68 68) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2651,Z7440,Z2651,Z2651⟩,Z3564⟩,⟨⟨Z931,(R (R (R Z5962 u10 10) u68 68) u74 74),Z931,Z931⟩,⟨(R u101 Z1995 101),Z6930,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2900 120),(R Z7775 u104 104),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4787 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z6224 u10 10) u74 74),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R Z2355 u38 38),Z7160,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3200⟩,⟨⟨Z645,(R Z4906 u22 22),Z645,Z645⟩,⟨(R u21 Z1461 21),(R Z6725 u68 68),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2465,(R (R Z7281 u10 10) u74 74),Z2465,Z2465⟩,Z3355⟩,⟨⟨Z773,(R Z5457 u22 22),Z773,Z773⟩,⟨Z1647,(R Z6850 u68 68),Z1647,Z1647⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7488,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3635⟩,⟨⟨Z985,Z6030,Z985,Z985⟩,⟨(R u57 Z2083 57),Z6983,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2942 121),(R Z7807 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3879⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6346,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2388,(R (R Z7193 u10 10) u74 74),Z2388,Z2388⟩,Z3240⟩,⟨⟨Z675,Z5041,Z675,Z675⟩,⟨Z1516,(R (R (R Z6748 u10 10) u68 68) u74 74),Z1516,Z1516⟩,⟨Z2554,Z7315,Z2554,Z2554⟩,Z3446⟩,⟨⟨Z810,(R Z5506 u22 22),Z810,Z810⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z6875 u68 68),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u120 Z2783 120),Z7555,(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z3690⟩,⟨⟨(R Z1038 u68 68),Z6077,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z2207,Z7022,Z2207,Z2207⟩,⟨(R u121 Z2979 121),Z7848,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4738 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1143 u85 85),Z6146,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z2284 37),(R (R Z7050 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u27 Z528 27),(R (R Z4843 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1387 91),Z6582,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2429,(R (R Z7232 u10 10) u74 74),Z2429,Z2429⟩,Z3283⟩,⟨⟨(R Z719 u74 74),(R Z5210 u22 22),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1564 27),(R Z6776 u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2623,Z7396,Z2623,Z2623⟩,Z3522⟩,⟨⟨(R Z904 u22 22),(R Z5780 u36 36),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1893 101),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2840 120),Z7678,(R u120 Z2840 120),(R u120 Z2840 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4765 u8 8) u72 72),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1182,(R (R Z6187 u10 10) u74 74),Z1182,Z1182⟩,⟨Z2325,Z7094,Z2325,Z2325⟩,Z3172⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1422 91),Z6688,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2445,(R (R Z7261 u10 10) u74 74),Z2445,Z2445⟩,Z3313⟩,⟨⟨Z755,Z5383,Z755,Z755⟩,⟨Z1620,(R Z6804 u68 68),Z1620,Z1620⟩,⟨Z2676,(R Z7463 u104 104),Z2676,Z2676⟩,Z3572⟩,⟨⟨Z935,(R Z5974 u68 68),Z935,Z935⟩,⟨(R u101 Z1999 101),Z6940,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z7785,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4794 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u120 Z1234 120),Z6247,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2366,(R (R Z7174 u10 10) u74 74),Z2366,Z2366⟩,Z3204⟩,⟨⟨Z651,(R Z4957 u22 22),Z651,Z651⟩,⟨Z1496,(R Z6729 u68 68),Z1496,Z1496⟩,⟨(R Z2485 u104 104),(R (R Z7285 u10 10) u74 74),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3375⟩,⟨⟨Z777,(R (R Z5464 u22 22) u36 36),Z777,Z777⟩,⟨Z1651,(R (R Z6857 u68 68) u104 104),Z1651,Z1651⟩,⟨(R u101 Z2738 101),Z7507,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3642⟩,⟨⟨Z1002,Z6041,Z1002,Z1002⟩,⟨(R u121 Z2106 121),Z7003,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2946,(R Z7811 u104 104),Z2946,Z2946⟩,Z3883⟩⟩,⟨⟨⟨Z298,(R (R (R Z4816 u8 8) u36 36) u72 72),Z298,Z298⟩,⟨Z1344,(R Z6370 u104 104),Z1344,Z1344⟩,⟨Z2395,(R (R Z7198 u10 10) u74 74),Z2395,Z2395⟩,Z3257⟩,⟨⟨Z685,Z5086,Z685,Z685⟩,⟨Z1532,(R (R (R Z6753 u10 10) u68 68) u74 74),Z1532,Z1532⟩,⟨Z2563,(R Z7335 u104 104),Z2563,Z2563⟩,Z3469⟩,⟨⟨Z819,(R Z5545 u36 36),Z819,Z819⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R Z6879 u68 68),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R u120 Z2793 120),Z7560,(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z3696⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6083,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2222,Z7026,Z2222,Z2222⟩,(R u57 (R u27 Z3003 27) 57),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4744 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z6162,Z1148,Z1148⟩,⟨(R u37 Z2291 37),Z7056,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u91 Z548 91),(R (R Z4852 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R Z6611 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2433,(R (R Z7236 u10 10) u74 74),Z2433,Z2433⟩,Z3293⟩,⟨⟨(R Z723 u74 74),(R Z5321 u22 22),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1580 91),(R Z6782 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,Z7409,Z2632,Z2632⟩,Z3539⟩,⟨⟨Z911,Z5800,Z911,Z911⟩,⟨(R u101 Z1901 101),(R (R Z6914 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2886 120),Z7701,(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3810⟩⟩,⟨⟨⟨Z88,(R (R Z4772 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1195 u85 85),(R (R (R Z6202 u10 10) u74 74) u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2341,Z7119,Z2341,Z2341⟩,Z3180⟩,⟨⟨Z622,(R (R Z4886 u8 8) u72 72),Z622,Z622⟩,⟨(R u91 Z1426 91),(R Z6713 u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2449,Z2449⟩,Z3322⟩,⟨⟨Z761,(R Z5431 u22 22),Z761,Z761⟩,⟨Z1629,(R Z6823 u68 68),Z1629,Z1629⟩,⟨(R u120 Z2686 120),Z7476,(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3599⟩,⟨⟨(R u91 Z964 91),(R (R Z5998 u68 68) u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6944,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2931 121),Z7790,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1248 u72 72),Z6294,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2375,(R (R Z7182 u10 10) u74 74),Z2375,Z2375⟩,Z3208⟩,⟨⟨Z665,(R Z5014 u36 36),Z665,Z665⟩,⟨Z1501,(R Z6733 u68 68),Z1501,Z1501⟩,⟨(R u121 Z2516 121),(R (R Z7291 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3382⟩,⟨⟨(R Z799 u8 8),(R (R Z5472 u22 22) u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1655,(R (R Z6861 u68 68) u104 104),Z1655,Z1655⟩,⟨Z2758,Z7537,Z2758,Z2758⟩,Z3649⟩,⟨⟨Z1011,Z6046,Z1011,Z1011⟩,⟨(R u34 Z2122 34),Z7007,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u57 Z2951 57),(R Z7816 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4824 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1355,Z6474,Z1355,Z1355⟩,⟨(R Z2404 u39 39),(R (R Z7203 u10 10) u74 74),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3262⟩,⟨⟨(R Z694 u10 10),(R Z5100 u22 22),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1545,(R (R (R Z6759 u10 10) u68 68) u74 74),Z1545,Z1545⟩,⟨Z2582,Z7364,Z2582,Z2582⟩,Z3475⟩,⟨⟨(R Z827 u72 72),(R Z5663 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1814,(R Z6883 u68 68),Z1814,Z1814⟩,⟨Z2804,Z7654,Z2804,Z2804⟩,Z3742⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6093,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2229 44),Z7031,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4046 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4722,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1136,Z6106,Z1136,Z1136⟩,⟨(R u44 Z2239 44),(R (R Z7041 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z350 u72 72),(R (R Z4831 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1379 91),Z6479,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2415,(R (R Z7210 u10 10) u74 74),Z2415,Z2415⟩,Z3268⟩,⟨⟨Z706,Z5145,Z706,Z706⟩,⟨Z1550,(R Z6765 u68 68),Z1550,Z1550⟩,⟨(R Z2591 u98 98),(R Z7375 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3508⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5755 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z6895,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R (R Z2830 u39 39) u56 56),(R Z7661 u104 104),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4752 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1160 21),(R (R Z6171 u10 10) u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2310 101),Z7076,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z565,(R (R (R Z4859 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨(R u27 Z1397 27),(R Z6626 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2438,(R (R Z7243 u10 10) u74 74),Z2438,Z2438⟩,Z3300⟩,⟨⟨Z739,(R Z5353 u36 36),Z739,Z739⟩,⟨(R u91 Z1591 91),(R Z6791 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2646,Z7430,Z2646,Z2646⟩,Z3550⟩,⟨⟨Z926,(R Z5955 u68 68),Z926,Z926⟩,⟨(R u101 Z1940 101),(R Z6924 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2894 120),(R Z7771 u104 104),(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1200 u85 85),(R (R Z6214 u10 10) u74 74),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2351 u38 38),Z7144,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3196⟩,⟨⟨(R Z642 u5 5),(R (R Z4901 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1447,(R Z6720 u68 68),Z1447,Z1447⟩,⟨(R u44 Z2454 44),(R (R Z7278 u10 10) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3351⟩,⟨⟨Z770,(R (R Z5444 u22 22) u36 36),Z770,Z770⟩,⟨Z1642,(R Z6833 u68 68),Z1642,Z1642⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7485,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3620⟩,⟨⟨(R u91 Z977 91),(R Z6016 u68 68),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2067 57),Z6958,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),(R Z7804 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R Z4806 u8 8) u22 22) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6319 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2380,(R (R Z7188 u10 10) u74 74),Z2380,Z2380⟩,Z3233⟩,⟨⟨Z671,Z5029,Z671,Z671⟩,⟨Z1510,(R Z6745 u68 68),Z1510,Z1510⟩,⟨(R u34 Z2547 34),Z7311,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3410⟩,⟨⟨Z806,(R Z5493 u22 22),Z806,Z806⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6872 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7544 u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3668⟩,⟨⟨Z1028,Z6067,Z1028,Z1028⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z7013 u104 104),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2975 121),Z7839,(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4734 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z6124,Z1140,Z1140⟩,⟨Z2276,(R (R Z7047 u10 10) u74 74),Z2276,Z2276⟩,(R Z3101 u108 108)⟩,⟨⟨(R u65 Z450 65),(R (R Z4838 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),(R Z6570 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2421,(R (R Z7227 u10 10) u74 74),Z2421,Z2421⟩,Z3276⟩,⟨⟨Z713,Z5175,Z713,Z713⟩,⟨(R u27 Z1558 27),(R (R Z6771 u68 68) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2600,Z7387,Z2600,Z2600⟩,Z3517⟩,⟨⟨Z883,(R Z5774 u36 36),Z883,Z883⟩,⟨(R u101 Z1890 101),(R (R Z6905 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2836 120),(R Z7665 u104 104),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4756 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1168,(R (R Z6178 u10 10) u74 74),Z1168,Z1168⟩,⟨(R u101 Z2317 101),Z7084,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1402 27),Z6655,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2442 44),(R (R Z7247 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3306⟩,⟨⟨Z752,(R Z5377 u36 36),Z752,Z752⟩,⟨(R u91 Z1598 91),(R Z6800 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2656,(R Z7453 u104 104),Z2656,Z2656⟩,Z3566⟩,⟨⟨Z932,(R (R (R Z5963 u10 10) u68 68) u74 74),Z932,Z932⟩,⟨(R u101 Z1996 101),Z6932,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2903 120),Z7782,(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4788 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z6226 u10 10) u74 74),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2356,Z7162,Z2356,Z2356⟩,Z3201⟩,⟨⟨Z647,(R Z4942 u36 36),Z647,Z647⟩,⟨(R u21 Z1467 21),(R Z6726 u68 68),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2471,(R (R Z7282 u10 10) u74 74),Z2471,Z2471⟩,Z3359⟩,⟨⟨Z774,(R Z5461 u22 22),Z774,Z774⟩,⟨Z1648,(R Z6852 u68 68),Z1648,Z1648⟩,⟨(R u101 Z2729 101),Z7503,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3637⟩,⟨⟨Z989,(R (R Z6033 u10 10) u74 74),Z989,Z989⟩,⟨(R u121 Z2093 121),Z6986,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),(R Z7808 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3880⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z4813 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,Z6348,Z1307,Z1307⟩,⟨Z2389,(R (R (R Z7194 u10 10) u74 74) u104 104),Z2389,Z2389⟩,Z3245⟩,⟨⟨Z679,(R Z5078 u36 36),Z679,Z679⟩,⟨Z1519,(R (R (R Z6749 u10 10) u68 68) u74 74),Z1519,Z1519⟩,⟨(R u34 Z2557 34),Z7317,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3447⟩,⟨⟨Z813,(R Z5507 u22 22),Z813,Z813⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z6876 u68 68),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2788,Z7556,Z2788,Z2788⟩,Z3691⟩,⟨⟨(R Z1039 u68 68),Z6078,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2214,Z7023,Z2214,Z2214⟩,⟨(R u121 Z2980 121),Z7852,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R Z4004 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4739 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1144 u85 85),Z6150,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z2285 37),(R (R Z7051 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z541 91),(R (R Z4846 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z6588,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2430,(R (R Z7233 u10 10) u74 74),Z2430,Z2430⟩,(R Z3286 u56 56)⟩,⟨⟨(R Z720 u74 74),(R Z5271 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1566 27),(R Z6777 u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2626,Z7397,Z2626,Z2626⟩,Z3524⟩,⟨⟨(R Z906 u22 22),Z5789,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1895 101),(R (R Z6911 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2841 120),Z7680,(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4766 u8 8) u72 72),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1184,(R (R Z6190 u10 10) u74 74),Z1184,Z1184⟩,⟨Z2329,Z7109,Z2329,Z2329⟩,Z3173⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z4869 u8 8) u72 72),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1423 91),Z6690,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2446 44),(R (R Z7262 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3317⟩,⟨⟨Z758,Z5388,Z758,Z758⟩,⟨Z1621,(R Z6805 u68 68),Z1621,Z1621⟩,⟨(R u120 Z2679 120),(R Z7464 u104 104),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3574⟩,⟨⟨(R u27 Z941 27),(R Z5982 u68 68),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z2000 101),Z6941,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z7786,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩,Z3839⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4796 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u120 Z1236 120),Z6248,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2367,(R (R Z7176 u10 10) u74 74),Z2367,Z2367⟩,Z3205⟩,⟨⟨Z654,(R Z4959 u22 22),Z654,Z654⟩,⟨(R Z1498 u85 85),(R Z6730 u68 68),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7287 u10 10) u74 74),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3376⟩,⟨⟨Z787,(R (R Z5465 u22 22) u36 36),Z787,Z787⟩,⟨Z1652,(R (R Z6858 u68 68) u104 104),Z1652,Z1652⟩,⟨(R u101 Z2740 101),Z7509,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3644⟩,⟨⟨Z1003,Z6042,Z1003,Z1003⟩,⟨Z2112,Z7004,Z2112,Z2112⟩,⟨(R u57 Z2947 57),(R Z7813 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3884⟩⟩,⟨⟨⟨Z300,(R (R Z4817 u8 8) u72 72),Z300,Z300⟩,⟨Z1348,Z6378,Z1348,Z1348⟩,⟨Z2398,(R (R Z7199 u10 10) u74 74),Z2398,Z2398⟩,Z3258⟩,⟨⟨Z686,(R Z5089 u22 22),Z686,Z686⟩,⟨Z1538,(R (R (R Z6755 u10 10) u68 68) u74 74),Z1538,Z1538⟩,⟨Z2571,Z7339,Z2571,Z2571⟩,Z3470⟩,⟨⟨Z822,(R Z5588 u36 36),Z822,Z822⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R Z6880 u68 68),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u120 Z2794 120),Z7562,(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3726⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z6085,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u44 Z2224 44),Z7027,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 (R u27 Z3012 27) 57),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4745 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1149 21),Z6166,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z2296 37),Z7057,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4853 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),(R Z6614 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2434,(R (R Z7237 u10 10) u74 74),Z2434,Z2434⟩,(R u120 Z3295 120)⟩,⟨⟨Z724,(R Z5322 u22 22),Z724,Z724⟩,⟨(R u91 Z1584 91),(R Z6787 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,Z7410,Z2639,Z2639⟩,Z3540⟩,⟨⟨Z914,Z5805,Z914,Z914⟩,⟨(R u101 Z1902 101),(R (R Z6915 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2887 120),Z7718,(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u85 85),(R (R (R Z6203 u10 10) u74 74) u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2342,Z7124,Z2342,Z2342⟩,Z3181⟩,⟨⟨Z634,(R (R Z4887 u8 8) u72 72),Z634,Z634⟩,⟨(R u91 Z1427 91),(R (R (R Z6714 u10 10) u68 68) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2450,(R (R (R Z7268 u10 10) u74 74) u104 104),Z2450,Z2450⟩,Z3326⟩,⟨⟨Z764,(R Z5432 u22 22),Z764,Z764⟩,⟨Z1630,(R Z6824 u68 68),Z1630,Z1630⟩,⟨(R u120 Z2690 120),Z7478,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3613⟩,⟨⟨(R u91 Z967 91),(R Z6005 u68 68),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z6950,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2932 121),Z7792,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6301,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2376,(R (R Z7184 u10 10) u74 74),Z2376,Z2376⟩,Z3209⟩,⟨⟨Z666,(R Z5018 u36 36),Z666,Z666⟩,⟨Z1503,(R Z6734 u68 68),Z1503,Z1503⟩,⟨(R u121 Z2525 121),Z7296,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3384⟩,⟨⟨(R Z801 u8 8),(R Z5474 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1656,(R (R Z6862 u68 68) u104 104),Z1656,Z1656⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7540 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3661⟩,⟨⟨Z1013,Z6047,Z1013,Z1013⟩,⟨(R u44 (R u34 Z2128 34) 44),Z7008,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u57 Z2953 57),Z7833,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4825 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1356 u74 74),Z6475,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2406 u39 39),(R (R Z7204 u10 10) u74 74),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3263⟩,⟨⟨Z699,(R Z5117 u36 36),Z699,Z699⟩,⟨Z1546,(R (R (R Z6760 u10 10) u68 68) u74 74),Z1546,Z1546⟩,⟨Z2585,Z7366,Z2585,Z2585⟩,Z3489⟩,⟨⟨(R Z828 u72 72),(R Z5666 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1817,(R (R Z6884 u10 10) u74 74),Z1817,Z1817⟩,⟨Z2806,Z7655,Z2806,Z2806⟩,Z3743⟩,⟨⟨Z1132,Z6094,Z1132,Z1132⟩,⟨(R u44 Z2230 44),Z7036,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4330 u22 22) u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24475 ok24475)
