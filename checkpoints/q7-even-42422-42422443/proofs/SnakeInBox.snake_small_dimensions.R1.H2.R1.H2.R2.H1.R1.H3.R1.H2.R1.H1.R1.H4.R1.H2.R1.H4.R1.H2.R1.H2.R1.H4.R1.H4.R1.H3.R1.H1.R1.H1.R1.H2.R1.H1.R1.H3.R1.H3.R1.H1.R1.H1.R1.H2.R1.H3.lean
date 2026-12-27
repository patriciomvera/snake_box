import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 90067113590792198824411146) (lf 9372063014101892137072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 876635) (lf 1062934181703188506) (lf 876635) (lf 876635)) (lf 958515)) (node (node (lf 1171595) (lf 139653010145291) (lf 1171595) (lf 1171595)) (node (lf 11215908654132681343016) (lf 990888681219186736) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101255833) (lf 120952453726250) (lf 15101255833) (lf 15101255833)) (lf 2072701)) (node (node (lf 14429708439) (lf 123159530668116) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 8781388846397831544844) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 990900775847329862) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141303956250817)) (node (node (lf 999903581552427150) (lf 9298113870836938735660) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592303) (lf 130851414065166) (lf 4362592303) (lf 4362592303)) (lf 68727060930605) (lf 3457327))) (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 81369229582356) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714383) (lf 1062939679261016100) (lf 16040714383) (lf 16040714383)) (lf 2056371)) (node (node (lf 11745222791) (lf 7084360455804573614104) (lf 11745222791) (lf 11745222791)) (node (lf 434227) (lf 13154803780) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 8781532981377116962864) (lf 6376087635) (lf 6376087635)) (lf 139105067049149)) (node (node (lf 10404368998033136959498) (lf 8855211861385427648542) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 33539064422427) (lf 891789697402585100) (lf 33539064422427) (lf 33539064422427)) (node (lf 59930162520133) (lf 1071977664975962192) (lf 59930162520133) (lf 59930162520133)) (lf 3178761)) (node (node (lf 1351717) (lf 9372026949020989390894) (lf 1351717) (lf 1351717)) (node (lf 4362592317) (lf 8781496937186935144468) (lf 4362592317) (lf 4362592317)) (lf 1080994218402152620) (lf 3440955))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884133) (lf 10335182874) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308434414017740820) (lf 891802891542118436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980549813)) (node (node (lf 1812127763) (lf 123156577878056) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 655411) (lf 103915996881045) (lf 103915996881045)) (node (lf 191323345494106) (lf 8781541995173441486908) (lf 191323345494106) (lf 191323345494106)) (lf 2089087)) (node (node (lf 121506572230797) (lf 8412490009113151242280) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 8707529813608332689422) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074083391570215076) (lf 130856782774366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326223)) (node (node (lf 125905424130181) (lf 9298023806540972556346) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231151792) (lf 1153002877057892372) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 140203907735759) (lf 3342661))) (node (node (node (lf 2617368583) (lf 123156577148968) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 1071946878650048548) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 96762392346666) (lf 1761367) (lf 1761367)) (lf 16712114361)) (node (node (lf 10182981059645083369476) (lf 1080962877085319220) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2023609) (lf 17180917811) (lf 2023609) (lf 2023609)) (node (lf 52232909938719) (lf 13153992772) (lf 52232909938719) (lf 52232909938719)) (lf 70927023841401)) (node (node (lf 6375596055) (lf 6862999537914772619308) (lf 6375596055) (lf 6375596055)) (node (lf 103916399599773) (lf 103363622961166) (lf 103916399599773) (lf 103916399599773)) (lf 7315742763) (lf 3195173)) (node (node (lf 15503581351) (lf 9298239982621621616704) (lf 15503581351) (lf 15503581351)) (node (lf 125357547602052) (lf 792718202181648410) (lf 125357547602052) (lf 125357547602052)) (lf 70926084202545) (lf 3359063)))) (node (node (node (node (lf 548869) (lf 3195245) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 16576544819) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925327) (lf 8707854079378573721626) (lf 1925327) (lf 1925327)) (lf 111830139851395718072385586)) (node (node (lf 1206988890263601156) (lf 774704908015599640) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879702701) (lf 1112497972228702268) (lf 11879702701) (lf 11879702701)) (node (lf 16711852185) (lf 130849266335786) (lf 16711852185) (lf 16711852185)) (lf 70926889361469)) (node (node (lf 1677910037) (lf 131956428996720) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 1071933684510441484) (lf 12416622761) (lf 12416622761)) (node (lf 17248821471) (lf 1071965570347958342) (lf 17248821471) (lf 17248821471)) (lf 9482770506747171569856)) (node (node (lf 19327877150) (lf 1135030262943416364) (lf 19327877150) (lf 19327877150)) (node (lf 12953575611) (lf 84672327663636) (lf 12953575611) (lf 12953575611)) (lf 13429788191944845590572) (lf 3260721))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 12013699092) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 7231970443788607258660) (lf 14698586323) (lf 14698586323)) (lf 9224480056518695862450)) (node (node (lf 7600842271574514024582) (lf 1144037460855996440) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 1112519962998456388) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 11811815472) (lf 14832853203) (lf 14832853203)) (lf 141304224653533)) (node (node (lf 102815008792731) (lf 7084387480700872769566) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 999876089399083020) (lf 105016045559963) (lf 105016045559963)) (node (lf 13134604253569890156580) (lf 1071978764487606352) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3293449)) (node (node (lf 55528894341157) (lf 8855274923874838855732) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567473) (lf 107762072190996) (lf 70922862567473) (lf 70922862567473)) (lf 1957999) (lf 3309885))) (node (node (node (lf 4630814725) (lf 123155503407128) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877965025420) (lf 1071941381091909658) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14295916693) (lf 999889283538616356) (lf 14295916693) (lf 14295916693)) (lf 9298276040562678857908)) (node (node (lf 14161191059) (lf 810742501396086828) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 130849266335795) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053766869) (lf 122058407919676) (lf 139103053766869) (lf 139103053766869)) (lf 141304358985951)) (node (node (lf 121508719730837) (lf 1008911880922071080) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311917) (lf 84671925010446) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407143526599) (lf 140753327095916) (lf 131407143526599) (lf 131407143526599)) (lf 3277077)) (node (node (lf 6641602578041397330052) (lf 1008922877649125440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 129752305074196) (lf 581699) (lf 581699)) (lf 140203773452463) (lf 3260747))) (node (node (node (lf 13355835527) (lf 123156845584428) (lf 13355835527) (lf 13355835527)) (node (lf 131404458762415) (lf 108856349188138) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134471) (lf 1062952873400696874) (lf 14430134471) (lf 14430134471)) (lf 8523849851)) (node (node (lf 117110136348821) (lf 123157785837626) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564839) (lf 78074720927756) (lf 1564839) (lf 1564839)) (node (lf 12913288357382577635358) (lf 8191345268403510935620) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 70927023808577)) (node (node (lf 52228882915343) (lf 7084387488397454164012) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 107761669537806) (lf 139101174472885) (lf 139101174472885)) (lf 16040960235) (lf 3326245)) (node (node (lf 3288670245) (lf 9372081002112122585152) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575865442498) (lf 7305793443383040573466) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 62129722499121) (lf 3244381)))) (node (node (node (node (lf 155659) (lf 3162479) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 12013633548) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794187) (lf 130852219371546) (lf 1794187) (lf 1794187)) (lf 2007251)) (node (node (lf 11611119757) (lf 8855193843688383250456) (lf 11611119757) (lf 11611119757)) (node (lf 11879686313) (lf 12617932860) (lf 11879686313) (lf 11879686313)) (node (lf 1117015867253227672) (lf 15838576682) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 114852675792889672658419772)) (node (node (lf 466969) (lf 1080989265364385892) (lf 466969) (lf 466969)) (node (lf 12953526425) (lf 7305757406889440149516) (lf 12953526425) (lf 12953526425)) (node (lf 106993846205060452603936802) (lf 122059079008326) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3162371)) (node (node (lf 2885984291) (lf 9372026947921477763116) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 738671708118220820) (lf 12819325103) (lf 12819325103)) (lf 132507057873069) (lf 3424565))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 59927477723149) (lf 792718200235491354) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569875) (lf 8781496945983028166692) (lf 14698569875) (lf 14698569875)) (lf 7852564533)) (node (node (lf 11812323468) (lf 123155906789406) (lf 11812323468) (lf 11812323468)) (node (lf 1482805) (lf 13289021510) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 122057602613296) (lf 16846151899) (lf 16846151899)) (lf 139104664527037)) (node (node (lf 8043492070650799079562) (lf 1080987066475347998) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 120955675049996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134706081079493) (lf 1071986461069115472) (lf 134706081079493) (lf 134706081079493)) (lf 3260685)) (node (node (lf 88255274414894044026257412) (lf 1008911881727377460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 891794095449096212) (lf 106115691421873) (lf 106115691421873)) (lf 13503584177088541573222) (lf 3440961))) (node (node (node (lf 11074183301) (lf 94568469520428) (lf 11074183301) (lf 11074183301)) (node (lf 34637904994347) (lf 882803944261713956) (lf 34637904994347) (lf 34637904994347)) (node (lf 16443482325) (lf 1153011673150914596) (lf 16443482325) (lf 16443482325)) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 1080958479038808108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 14765416540) (lf 516147) (lf 516147)) (node (lf 139103322218653) (lf 891820483728162884) (lf 139103322218653) (lf 139103322218653)) (lf 140204578824383)) (node (node (lf 990895282651873428) (lf 1080987067146436648) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11658900734477227950124) (lf 90169483231246) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 1108016365720846534) (lf 3244315)) (node (node (lf 8412526040113556504708) (lf 8855401031261475225664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 738675006653104154) (lf 1630403) (lf 1630403)) (lf 9372026984762365821102) (lf 3211601))) (node (node (node (lf 204807) (lf 123158187761728) (lf 204807) (lf 204807)) (node (lf 1071961176731410598) (lf 16576544810) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631495) (lf 999906875724562474) (lf 122609976631495) (lf 122609976631495)) (lf 16980599019)) (node (node (lf 7822230218758660702340) (lf 1144016570403504186) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023591) (lf 81373255860236) (lf 2023591) (lf 2023591)) (node (lf 123710025097375) (lf 122058944790596) (lf 123710025097375) (lf 123710025097375)) (lf 70926889525313)) (node (node (lf 122606218076303) (lf 1008911881190506540) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971869) (lf 108861181181966) (lf 139100905971869) (lf 139100905971869)) (lf 16846282987) (lf 3162411)) (node (node (lf 828759099802173604) (lf 9372026971011221946454) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486466157489704943750) (lf 8781532969282489057306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192107185) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 98416223141908) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 882795691481841700) (lf 16040714439) (lf 16040714439)) (lf 2023635)) (node (node (lf 1215997189164187654) (lf 7822194189957278826520) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16174686377) (lf 107760126132292) (lf 16174686377) (lf 16174686377)) (node (lf 1794139) (lf 7231970450385677025328) (lf 1794139) (lf 1794139)) (lf 141304224768221)) (node (node (lf 1269787) (lf 1135043456009207928) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 882782498147827724) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 140750776959046) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 11208532131) (lf 6862999539014284247086) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 81369229508628) (lf 17114325167) (lf 17114325167)) (lf 132507057823917) (lf 3408183))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 103915728511117) (lf 84667764465690) (lf 103915728511117) (lf 103915728511117)) (node (lf 64327672045589) (lf 8191237164420267802660) (lf 64327672045589) (lf 64327672045589)) (lf 16712114389)) (node (node (lf 1204243) (lf 774711505353801768) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1112519963132674118) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 7305793462074738245692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345000124)) (node (node (lf 86322065875085) (lf 6641602578033813061672) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026805) (lf 130851279847436) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008066820260036) (lf 8707863122861712195676) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211535)) (node (node (lf 125905692565667) (lf 1080987067951743028) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695665) (lf 999880487445594132) (lf 141300197695665) (lf 141300197695665)) (lf 132507192090855) (lf 3195205))) (node (node (node (lf 1105927) (lf 107215269888064) (lf 1105927) (lf 1105927)) (node (lf 61026049810447) (lf 999889285216452644) (lf 61026049810447) (lf 61026049810447)) (node (lf 134705007206597) (lf 129753378816036) (lf 134705007206597) (lf 134705007206597)) (lf 2023639)) (node (node (lf 46732801155093) (lf 1135002774078980142) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515699) (lf 1062971569863491678) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520860) (lf 8707755023276515573828) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445881521099733975230)) (node (node (lf 2080595983) (lf 8855464068462118993960) (lf 2080595983) (lf 2080595983)) (node (lf 106115557187741) (lf 78070694625294) (lf 106115557187741) (lf 106115557187741)) (lf 9076870067985174806694) (lf 3178785)) (node (node (lf 15503532199) (lf 1135030264285593664) (lf 15503532199) (lf 15503532199)) (node (lf 6778691653) (lf 84667764391962) (lf 6778691653) (lf 6778691653)) (lf 70926084202605) (lf 3342673))) (node (node (node (lf 122891) (lf 136354475368568) (lf 122891) (lf 122891)) (node (lf 35737416622121) (lf 417834) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255893) (lf 1153029265336860714) (lf 15101255893) (lf 15101255893)) (lf 17114816731)) (node (node (lf 10671562903) (lf 1080969474155085888) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 84671790792716) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612319) (lf 130855037943876) (lf 140202699612319) (lf 140202699612319)) (lf 141304224751809)) (node (node (lf 855771350710796430) (lf 9371810775139363586092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808194401632412) (lf 1071934784022380558) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 68726792478821) (lf 3326251)) (node (node (lf 101166882300070) (lf 1135043460572610680) (lf 101166882300070) (lf 101166882300070)) (node (lf 663621) (lf 8781541976481743814682) (lf 663621) (lf 663621)) (lf 132507124990128) (lf 3342687))))) (node (node (node (node (node (lf 90117) (lf 3408231) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 9372081028500401651824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1486246157188874250) (lf 1071941381092147226) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 1007699)) (node (node (lf 1269899) (lf 139653010251902) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126824) (lf 11811577904) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711868569) (lf 122052099571754) (lf 16711868569) (lf 16711868569)) (lf 68727732019293)) (node (node (lf 14429642887) (lf 1135023664799907924) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 882782497342308364) (lf 3825541145) (lf 3825541145)) (node (lf 9371950412022486253726) (lf 999907975236288582) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141303419248833)) (node (node (lf 4362330137) (lf 9371909854331165917228) (lf 4362330137) (lf 4362330137)) (node (lf 8523358271) (lf 140747018862606) (lf 8523358271) (lf 8523358271)) (lf 13429788193594314408036) (lf 3178801))) (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 81371847065620) (lf 59926672416805) (lf 59926672416805)) (node (lf 22549495889) (lf 1071946878649974820) (lf 22549495889) (lf 22549495889)) (lf 1859795)) (node (node (lf 11745353871) (lf 7084387477402337886232) (lf 11745353871) (lf 11745353871)) (node (lf 483379) (lf 13154312260) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 108863462883376) (lf 8255168603) (lf 8255168603)) (lf 141304224719085)) (node (node (lf 10404369013426501148682) (lf 9297933719155262193694) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 67624059232299) (lf 108861046964236) (lf 67624059232299) (lf 67624059232299)) (node (lf 64328745918533) (lf 1153042459476590672) (lf 64328745918533) (lf 64328745918533)) (lf 3211529)) (node (node (lf 29139809902627) (lf 7084387492795500675124) (lf 29139809902627) (lf 29139809902627)) (node (lf 8657575999) (lf 7305793440084505690132) (lf 8657575999) (lf 8657575999)) (lf 1135039063399415980) (lf 3522875))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 12013748250) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509764628) (lf 108862657576996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16443547861)) (node (node (lf 5570256915) (lf 1026913084487008296) (lf 5570256915) (lf 5570256915)) (node (lf 134702859460773) (lf 1466448) (lf 134702859460773) (lf 134702859460773)) (node (lf 1567320846287716436) (lf 12617121852) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 70927023726687)) (node (node (lf 121508719730843) (lf 7084360464600666636328) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 8781316789903305113614) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099008066820014244) (lf 140752387571806) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178773)) (node (node (lf 99517413499013) (lf 1080987068354396218) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231119024) (lf 120956211920916) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 140203907735727) (lf 3375433))) (node (node (node (lf 4764852231) (lf 1080956277062172683) (lf 4764852231) (lf 4764852231)) (node (lf 97318524477583) (lf 103358119960618) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419007622332438) (lf 11811553322) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17249018041)) (node (node (lf 10182981059645284720644) (lf 1116991674104348724) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564851) (lf 1153051258992459884) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 1062957271447371844) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841393)) (node (node (lf 4228112399) (lf 7084360466799689891884) (lf 4228112399) (lf 4228112399)) (node (lf 139100906021037) (lf 7305793436785970806798) (lf 139100906021037) (lf 139100906021037)) (lf 7449960547) (lf 3227941)) (node (node (lf 15503515783) (lf 9372026958916594040896) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276495052932) (lf 96767358402586) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129856716849) (lf 3424599)))) (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 2023475) (lf 1417261) (lf 1417261)) (node (lf 1695883) (lf 8781641055673546145818) (lf 1695883) (lf 1695883)) (lf 2023669)) (node (node (lf 1206988890263601156) (lf 864776900563173400) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879702697) (lf 990895278289027123) (lf 11879702697) (lf 11879702697)) (node (lf 16711950489) (lf 140746078945322) (lf 16711950489) (lf 16711950489)) (lf 68727329366109)) (node (node (lf 204823) (lf 136354475507832) (lf 204823) (lf 204823)) (node (lf 12416622745) (lf 7231916387398939181068) (lf 12416622745) (lf 12416622745)) (node (lf 17248821469) (lf 1153030364848586822) (lf 17248821469) (lf 17248821469)) (lf 9482770506746634698944)) (node (node (lf 158333969612824) (lf 1144037462198173740) (lf 158333969612824) (lf 158333969612824)) (node (lf 12953575599) (lf 8707556838504631844884) (lf 12953575599) (lf 12953575599)) (lf 13429788193594314358828) (lf 3309873))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 1062947928283119636) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 7305757420083579682852) (lf 14295916691) (lf 14295916691)) (lf 8389599349)) (node (node (lf 11879440525) (lf 9372026936926361485336) (lf 11879440525) (lf 11879440525)) (node (lf 1532083) (lf 108859637760070) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 1062946276331094064) (lf 16846135515) (lf 16846135515)) (lf 141304224653501)) (node (node (lf 120407194837147) (lf 9371783745845017919518) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 9395896332) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307497681093) (lf 15838576720) (lf 130307497681093) (lf 130307497681093)) (lf 3178765)) (node (node (lf 88253503491431971867082756) (lf 9150422829054728552500) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8657575997) (lf 8707745989688981749780) (lf 8657575997) (lf 8657575997)) (lf 69826572574827) (lf 3326269))) (node (node (node (lf 10000375941) (lf 1134990677303123992) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763625100) (lf 1153006175592538138) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510330785989) (lf 11006509092) (lf 121510330785989) (lf 121510330785989)) (lf 991351)) (node (node (lf 10403111059) (lf 837764099160358956) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 130853897093200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053766813) (lf 129754989428796) (lf 139103053766813) (lf 139103053766813)) (lf 141304358887647)) (node (node (lf 121508719730829) (lf 8855301938875533361192) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810925) (lf 738668407033200654) (lf 68723570810925) (lf 68723570810925)) (lf 131407143526567) (lf 3326229)) (node (node (lf 8412526040113757855906) (lf 8855392024062220468288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 130851816718356) (lf 680003) (lf 680003)) (lf 9372026984762366017742) (lf 3293515))) (node (node (node (lf 13355901063) (lf 1080958476085649452) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221903) (lf 108863664209962) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967038151) (lf 1071960072789655594) (lf 14967038151) (lf 14967038151)) (lf 8389615675)) (node (node (lf 6641530511650192507012) (lf 1080966175620202554) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564823) (lf 666609716033650700) (lf 1564823) (lf 1564823)) (node (lf 1576329145188302878) (lf 120959433146436) (lf 1576329145188302878) (lf 1576329145188302878)) (lf 70927023743041)) (node (node (lf 87421577519247) (lf 9297996777246626889772) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472877) (lf 8707745986390446866446) (lf 139101174472877) (lf 139101174472877)) (lf 15906726115) (lf 3375401)) (node (node (lf 10920724719606218145828) (lf 1080987070099226708) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 963883583311200390) (lf 882790194729222170) (lf 963883583311200390) (lf 963883583311200390)) (lf 70926083956785) (lf 3277149)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (node (lf 59926672416811) (lf 9529876494) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925259) (lf 140747824168986) (lf 1925259) (lf 1925259)) (lf 2007219)) (node (node (lf 774704907278172292) (lf 6420241640352802766872) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460909) (lf 1071960072789655603) (lf 12953460909) (lf 12953460909)) (node (lf 136353804877976) (lf 15972810794) (lf 136353804877976) (lf 136353804877976)) (lf 114852675792889672658288700)) (node (node (lf 10268893333) (lf 1135032460892930148) (lf 10268893333) (lf 10268893333)) (node (lf 16711688377) (lf 103363488743436) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 8707863110767084290118) (lf 15504023779) (lf 15504023779)) (lf 3195139)) (node (node (lf 6644080675) (lf 9298276000423524368428) (lf 6644080675) (lf 6644080675)) (node (lf 12819325087) (lf 90169885884436) (lf 12819325087) (lf 12819325087)) (lf 139104127639781) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 846775146571595802) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043744303020015894674) (lf 7305793448880598712356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852433461)) (node (node (lf 11812323468) (lf 1026907586928869406) (lf 11812323468) (lf 11812323468)) (node (lf 33538661720085) (lf 13288529990) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070875) (lf 129754184122416) (lf 14967070875) (lf 14967070875)) (lf 139104664395965)) (node (node (lf 8043618172539944263818) (lf 1144037461258649630) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 122055186694156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 134706081079461) (lf 1153051255569743952) (lf 134706081079461) (lf 134706081079461)) (lf 3293453)) (node (node (lf 99517145063587) (lf 8855301945472603127860) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744817) (lf 108861583835156) (lf 141300197744817) (lf 141300197744817)) (lf 13503521126143666995246) (lf 3522881))) (node (node (node (lf 13221666949) (lf 98966516621364) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 891811143516471332) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832803989) (lf 120957285662756) (lf 14832803989) (lf 14832803989)) (lf 2040055)) (node (node (lf 1220629) (lf 1116987276057837612) (lf 1220629) (lf 1220629)) (node (lf 417831) (lf 16577691740) (lf 417831) (lf 417831)) (node (lf 139103053717661) (lf 8117459212916736180292) (lf 139103053717661) (lf 139103053717661)) (lf 140203773386943)) (node (node (lf 990895282651873420) (lf 1117015864165466152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11658900736126696718380) (lf 846754799298101262) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 1108016365720846502) (lf 3277083)) (node (node (lf 8412526040113757855876) (lf 1026943873228505152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728707) (lf 90170288537626) (lf 1728707) (lf 1728707)) (lf 9372026984762097385646) (lf 3244369))) (node (node (node (lf 335897) (lf 131956428636171) (lf 335897) (lf 335897)) (node (lf 1071961176664227982) (lf 120952453488682) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976631447) (lf 13153894442) (lf 122609976631447) (lf 122609976631447)) (lf 16980599003)) (node (node (lf 7822230220957683957892) (lf 954868684588482624) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023575) (lf 8707529812508821061644) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 8707863109667572662340) (lf 140202833862815) (lf 140202833862815)) (lf 70926621089857)) (node (node (lf 122608365592731) (lf 8855301941074556616748) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905906333) (lf 990869989521752078) (lf 139100905906333) (lf 139100905906333)) (lf 1126030764565946594) (lf 3195179)) (node (node (lf 828759099802173604) (lf 1117024664016584816) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436399685) (lf 891797393983979546) (lf 5436399685) (lf 5436399685)) (lf 141303419363505) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 33538124898317) (lf 846775146168942612) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165199) (lf 891802890870800420) (lf 13893165199) (lf 13893165199)) (lf 2023603)) (node (node (lf 1215997190170861578) (lf 1008900884731887640) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 16174817457) (lf 135802840023108) (lf 16174817457) (lf 16174817457)) (node (lf 6376104027) (lf 103365904662576) (lf 6376104027) (lf 6376104027)) (lf 141304224768189)) (node (node (lf 50031738740763) (lf 1144052854287220860) (lf 50031738740763) (lf 50031738740763)) (node (lf 9150449853405299277976) (lf 8191237151226128269324) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15772442787) (lf 999920069864292432) (lf 15772442787) (lf 15772442787)) (lf 3326211)) (node (node (lf 15235063971) (lf 8855301942174068244526) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 9932455956) (lf 17114325151) (lf 17114325151)) (lf 139104396091565) (lf 3424567))) (node (node (node (lf 303109) (lf 3539325) (lf 303109) (lf 303109)) (node (lf 130304812916909) (lf 135800021450778) (lf 130304812916909) (lf 130304812916909)) (node (lf 64327135043605) (lf 107763145932836) (lf 64327135043605) (lf 64327135043605)) (lf 16712114357)) (node (node (lf 1543675923) (lf 810740302372831272) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 135804450734160) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 107764756545596) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 103914386186389) (lf 6862963506918730334248) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026797) (lf 140746884644876) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008066820260004) (lf 129757136912476) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244303)) (node (node (lf 125906229436579) (lf 1144037462735044660) (lf 125906229436579) (lf 125906229436579)) (node (lf 869299194305118384) (lf 9932767252) (lf 869299194305118384) (lf 869299194305118384)) (lf 140203907735787) (lf 3227973))) (node (node (node (lf 122887) (lf 774706001822973982) (lf 122887) (lf 122887)) (node (lf 61026049777679) (lf 11006271524) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330671253) (lf 130852890460196) (lf 121510330671253) (lf 121510330671253)) (lf 1693423836756623476)) (node (node (lf 10182836929063844724740) (lf 837768497206870068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564857) (lf 15839158380) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 8781541999571487998020) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445881518900173848766)) (node (node (lf 4228112411) (lf 9372026945722454507560) (lf 4228112411) (lf 4228112411)) (node (lf 139101174472891) (lf 9529802766) (lf 139101174472891) (lf 139101174472891)) (lf 1925227) (lf 3211553)) (node (node (lf 11745419427) (lf 1144037463540351040) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 10335109146) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129856946257) (lf 3375445))) (node (node (node (lf 221195) (lf 138553498501131) (lf 221195) (lf 221195)) (node (lf 62125695688745) (lf 1466410) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711868629) (lf 108857020432426) (lf 16711868629) (lf 16711868629)) (lf 17114816699)) (node (node (lf 10671546515) (lf 1116998271174115392) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 8707556834106585333772) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 140750642741316) (lf 140202699579551) (lf 140202699579551)) (lf 141304224686305)) (node (node (lf 999886538786652302) (lf 1008922876306948140) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298010295745849426076) (lf 120955809267726) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 68726792478765) (lf 3359023)) (node (node (lf 101166882300068) (lf 1144050659827368056) (lf 101166882300068) (lf 101166882300068)) (node (lf 180325276237892) (lf 990876586591518746) (lf 180325276237892) (lf 180325276237892)) (lf 140753663541424) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622602) (lf 9372081032898448162936) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695939) (lf 1153006175592775706) (lf 1695939) (lf 1695939)) (lf 1007667)) (node (node (lf 1155085) (lf 139653010145347) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678124) (lf 12013928496) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16711950549) (lf 655402) (lf 16711950549) (lf 16711950549)) (lf 70926889492573)) (node (node (lf 7895918115861830975622) (lf 123159664885846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 891789696731267084) (lf 8120639529) (lf 8120639529)) (node (lf 15101321437) (lf 13288210502) (lf 15101321437) (lf 15101321437)) (lf 9482770506747171700960)) (node (node (lf 158333969612824) (lf 1080987067414872108) (lf 158333969612824) (lf 158333969612824)) (node (lf 4228341807) (lf 7231817312605183361044) (lf 4228341807) (lf 4228341807)) (lf 13429734148749317144620) (lf 3211569))) (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 135799618797588) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839167571) (lf 792723699739787300) (lf 5839167571) (lf 5839167571)) (lf 1859763)) (node (node (lf 13892837519) (lf 9371810764144247308312) (lf 13892837519) (lf 13892837519)) (node (lf 417827) (lf 16577495108) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 990888681219424304) (lf 6376087579) (lf 6376087579)) (lf 141304224719069)) (node (node (lf 10404369013426299748362) (lf 9371720695450234617886) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 94905178124558541550665770) (lf 8781541968785162420236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 59930162274341) (lf 14898937936) (lf 59930162274341) (lf 59930162274341)) (lf 3227913)) (node (node (lf 29140078370853) (lf 7896044232040197341236) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575929) (lf 882786896194338836) (lf 4362575929) (lf 4362575929)) (lf 1135037413930598572) (lf 3178813))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884109) (lf 16577151002) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832804051) (lf 8707755005684329529380) (lf 14832804051) (lf 14832804051)) (lf 16443547829)) (node (node (lf 10134659219) (lf 1080956280015552552) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 974928) (lf 134702322458773) (lf 134702322458773)) (node (lf 191323345494100) (lf 120958896275516) (lf 191323345494100) (lf 191323345494100)) (lf 115457138711704186634747966)) (node (node (lf 103914386137229) (lf 1008905283852206120) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977645) (lf 7231817309306648477710) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 9445795937305731367006) (lf 1892455) (lf 1892455)) (lf 3195157)) (node (node (lf 125906229502117) (lf 1144037463137697850) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620096901296) (lf 122055723565076) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 140203773485287) (lf 3162443))) (node (node (node (lf 10134610055) (lf 1080956277062393896) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221927) (lf 107764152565802) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511432038389123694614) (lf 891816085010481194) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1153058410315284664)) (node (node (lf 99516339626131) (lf 1135006072613863476) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466535) (lf 7231763265011608305676) (lf 1466535) (lf 1466535)) (node (lf 1576329145188302934) (lf 1071964470836330564) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 70927023841345)) (node (node (lf 6375596047) (lf 9297969755648862617644) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021021) (lf 882783597659455502) (lf 139100906021021) (lf 139100906021021)) (lf 8255299691) (lf 3260709)) (node (node (lf 8486285992611741450374) (lf 9298276011418640646208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276495052932) (lf 103364428267546) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 70926084186193) (lf 3178845)))) (node (node (node (node (lf 286727) (lf 3309933) (lf 286727) (lf 286727)) (node (lf 26941055131685) (lf 98415686582284) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794243) (lf 122056126218266) (lf 1794243) (lf 1794243)) (lf 2056437)) (node (node (lf 10537246853) (lf 123155772538904) (lf 10537246853) (lf 10537246853)) (node (lf 12953460911) (lf 999902483382517820) (lf 12953460911) (lf 12953460911)) (node (lf 136354475983060) (lf 14764703786) (lf 136354475983060) (lf 136354475983060)) (lf 68726792364093)) (node (node (lf 204821) (lf 138553498763388) (lf 204821) (lf 204821)) (node (lf 16711622837) (lf 792710505600253964) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668572) (lf 120959567364166) (lf 140752589668572) (lf 140752589668572)) (lf 9482770504547611443392)) (node (node (lf 19327877144) (lf 9150666019036560490540) (lf 19327877144) (lf 19327877144)) (node (lf 12953575583) (lf 8781343814799604269076) (lf 12953575583) (lf 12953575583)) (lf 132507057873125) (lf 3326257))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 1112518860265586708) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698602707) (lf 103365099356196) (lf 14698602707) (lf 14698602707)) (lf 8389566565)) (node (node (lf 11812323468) (lf 774706007795662878) (lf 11812323468) (lf 11812323468)) (node (lf 1466531) (lf 135802974240838) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 1071953475720052784) (lf 14832853147) (lf 14832853147)) (lf 141304224522429)) (node (node (lf 120409073901723) (lf 1008911880250982430) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 1062926485121794060) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 130307497681061) (lf 15972810832) (lf 130307497681061) (lf 130307497681061)) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 9297996781644673400884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657575985) (lf 8781532965983954173972) (lf 8657575985) (lf 8657575985)) (lf 62129856929839) (lf 3350935))) (node (node (node (lf 11074117765) (lf 92369446264872) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 90163376373796) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 1062939679261327396) (lf 121510330785941) (lf 121510330785941)) (lf 1040503)) (node (node (lf 14161207443) (lf 864785696924631084) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 135805658841168) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218709) (lf 130854501072956) (lf 139103322218709) (lf 139103322218709)) (lf 141304358887615)) (node (node (lf 846763051944411276) (lf 9298023796645367906344) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11658630518499585720364) (lf 7231862345302922264590) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 127008828350631) (lf 3162395)) (node (node (lf 8412490009117514285188) (lf 9371900858127027437632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 811075) (lf 140747421515796) (lf 811075) (lf 811075)) (lf 9372026984762366017710) (lf 3342667))) (node (node (node (lf 13356032135) (lf 878304193998700596) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 5369126954) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038103) (lf 891820483057057834) (lf 14967038103) (lf 14967038103)) (lf 8255266875)) (node (node (lf 7822122132367603810436) (lf 1116994972639232058) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023615) (lf 8117234002149041668108) (lf 2023615) (lf 2023615)) (node (lf 1576329145188270110) (lf 8707854102468317904964) (lf 1576329145188270110) (lf 1576329145188270110)) (lf 70926889590897)) (node (node (lf 122606218076311) (lf 9371783753541599313964) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472861) (lf 8781532962685419290638) (lf 139101174472861) (lf 139101174472861)) (lf 16846266603) (lf 3424553)) (node (node (lf 97318121824421) (lf 9372026969911710318676) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035941177349128326) (lf 8191237158922709663770) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13577380161132323242032) (lf 3293533)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 33538124898341) (lf 12013649934) (lf 33538124898341) (lf 33538124898341)) (node (lf 1053962173398139018) (lf 9445795899922336022554) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 2056439)) (node (node (lf 1171471) (lf 6641602569237720039448) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 891820490371940420) (lf 16174686381) (lf 16174686381)) (node (lf 136354475983000) (lf 17180917802) (lf 136354475983000) (lf 136354475983000)) (lf 114852565098911132447113276)) (node (node (lf 12416393365) (lf 1135033560404557926) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 8781496932788888633356) (lf 12416524441) (lf 12416524441)) (node (lf 15772459235) (lf 129755660517446) (lf 15772459235) (lf 15772459235)) (lf 3227907)) (node (node (lf 2886000675) (lf 9372062976718496792620) (lf 2886000675) (lf 2886000675)) (node (lf 17114325179) (lf 8781388850795878055956) (lf 17114325179) (lf 17114325179)) (lf 130307900350637) (lf 3522869))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 882803943590625306) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 882795692287361060) (lf 1744981) (lf 1744981)) (lf 16980582645)) (node (node (lf 1441934) (lf 1080950782457413662) (lf 1441934) (lf 1441934)) (node (lf 93091568025198314593337380) (lf 16577511494) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 130853695766576) (lf 14698569883) (lf 14698569883)) (lf 139104127525053)) (node (node (lf 8043618171440365453450) (lf 9372026940224896368670) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 8707863078881247084556) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497435301) (lf 1153052355081388112) (lf 130307497435301) (lf 130307497435301)) (lf 3326221)) (node (node (lf 125905424130211) (lf 9298023803242437673012) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557171377) (lf 8707754996888236507156) (lf 106115557171377) (lf 106115557171377)) (lf 13503584177088541573166) (lf 3547567))) (node (node (node (lf 13221798021) (lf 102265051504698) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060971) (lf 90165322604580) (lf 61026184060971) (lf 61026184060971)) (node (lf 16443416773) (lf 8781641061171104284708) (lf 16443416773) (lf 16443416773)) (lf 2089207)) (node (node (lf 29138736029715) (lf 1135001674567352364) (lf 29138736029715) (lf 29138736029715)) (node (lf 417815) (lf 14898937907) (lf 417815) (lf 417815)) (node (lf 1135030266232520916) (lf 8191246189211708604484) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445881521099734106334)) (node (node (lf 990895282651824268) (lf 1135030262674980904) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115557187765) (lf 882783596853936142) (lf 106115557187765) (lf 106115557187765)) (lf 1108012517094375590) (lf 3293467)) (node (node (lf 1368103) (lf 1080987068757049408) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 882790193923702810) (lf 1859779) (lf 1859779)) (lf 9372022478413690945710) (lf 3260753))) (node (node (node (lf 1188972293469028356) (lf 131956428857456) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 1450033) (lf 122052099334186) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 1062957271447273514) (lf 122609976533143) (lf 122609976533143)) (lf 16980598971)) (node (node (lf 7822230220957885309060) (lf 123158188490816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361316282518) (lf 9445399575458545303564) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612375) (lf 8781650085962545086532) (lf 140202699612375) (lf 140202699612375)) (lf 141304359002305)) (node (node (lf 122606218043535) (lf 9150449846254446313516) (lf 122606218043535) (lf 122606218043535)) (node (lf 7084401006900703232156) (lf 999877188910710798) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1941613) (lf 3244331)) (node (node (lf 96768366002340) (lf 1135039062526099568) (lf 96768366002340) (lf 96768366002340)) (node (lf 581701) (lf 108861986488346) (lf 581701) (lf 581701)) (lf 141303419347121) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 59927477723179) (lf 882803943187972116) (lf 59927477723179) (lf 59927477723179)) (node (lf 16040845519) (lf 90165322530852) (lf 16040845519) (lf 16040845519)) (lf 2056419)) (node (node (lf 9961448981879698046982) (lf 8855211858086892765208) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8855301943827497320616) (lf 999906881429028932) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869907) (lf 882802289357127728) (lf 6241869907) (lf 6241869907)) (lf 139105067180253)) (node (node (lf 50031738707987) (lf 6862963501421172195358) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 107761535320076) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 14764703824) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)) (node (node (lf 15235080355) (lf 1080987067549089838) (lf 15235080355) (lf 15235080355)) (node (lf 9371810785588751483038) (lf 792714903646765076) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139104127590573) (lf 3522871))) (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (node (lf 130304007577741) (lf 990890334647713818) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509879364) (lf 8707745998485074772004) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980549861)) (node (node (lf 1812111379) (lf 837761900137103400) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 122052099571763) (lf 101716973625493) (lf 101716973625493)) (node (lf 1567320846287716436) (lf 8781532987974186729532) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 9335178535360133824700)) (node (node (lf 121506572230805) (lf 7084324435803647606824) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 666610815545278478) (lf 68723839311931) (lf 68723839311931)) (node (lf 1062975421309026468) (lf 130856648556636) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260687)) (node (node (lf 125905692598437) (lf 9372026952319524274228) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933595545776) (lf 1062930883168305172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140203907735783) (lf 3260741))) (node (node (node (lf 581639) (lf 123155906060318) (lf 581639) (lf 581639)) (node (lf 91276186993368266130636814) (lf 12013830180) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134705007206549) (lf 140748495257636) (lf 134705007206549) (lf 134705007206549)) (lf 13872528070710259515448)) (node (node (lf 10182981044251920580612) (lf 864790094971142196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515687) (lf 15972810803) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 990899676335702084) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9408965512754617893054)) (node (node (lf 6375596059) (lf 7822203208151649861676) (lf 6375596059) (lf 6375596059)) (node (lf 103916399665325) (lf 792711605111881742) (lf 103916399665325) (lf 103916399665325)) (lf 7449976939) (lf 3277089)) (node (node (lf 15503515811) (lf 8855464081656258527296) (lf 15503515811) (lf 15503515811)) (node (lf 125358554259650) (lf 1071941381091835930) (lf 125358554259650) (lf 125358554259650)) (lf 62129856946225) (lf 3424597))) (node (node (node (lf 352267) (lf 138553498624124) (lf 352267) (lf 352267)) (node (lf 62126769446959) (lf 129754385449002) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150809) (lf 13288128554) (lf 14430150809) (lf 14430150809)) (lf 16846250171)) (node (node (lf 14429642899) (lf 1135012669683630144) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 738667310071709708) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 8781713136357328388164) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224686273)) (node (node (lf 999903581552459926) (lf 8855392013067104190508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808193998979228) (lf 122055320911886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 68727060930661) (lf 3408175)) (node (node (lf 32438747504683) (lf 1144052858850623612) (lf 32438747504683) (lf 32438747504683)) (node (lf 745539) (lf 999883785980477466) (lf 745539) (lf 745539)) (lf 140753663525040) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 286725) (lf 286725)) (node (lf 90068884532266470469812234) (lf 135802974158899) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794255) (lf 120956614574106) (lf 1794255) (lf 1794255)) (lf 679987)) (node (node (lf 147335430619140) (lf 756690509506084888) (lf 147335430619140) (lf 147335430619140)) (node (lf 11216124835161333661736) (lf 882808893070671932) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101239449) (lf 129749620490282) (lf 15101239449) (lf 15101239449)) (lf 70926889492541)) (node (node (lf 1253401) (lf 125359359230052) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 76971182997516) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490653) (lf 1062958370958999622) (lf 141302345490653) (lf 141302345490653)) (lf 9482770506747171700928)) (node (node (lf 19327598616) (lf 1117015864433901612) (lf 19327598616) (lf 19327598616)) (node (lf 8523341871) (lf 693635711844433940) (lf 8523341871) (lf 8523341871)) (lf 13429788193594314407980) (lf 3244337))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 999897533499818004) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 96768029491236) (lf 14430150867) (lf 14430150867)) (lf 1728691)) (node (node (lf 13892968591) (lf 1080987066072694808) (lf 13892968591) (lf 13892968591)) (node (lf 417811) (lf 1062957276212330564) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 999895880608383024) (lf 14967087323) (lf 14967087323)) (lf 141304224719037)) (node (node (lf 85232590957989897410068490) (lf 7084360459103108497438) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665754) (lf 990868890010124300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13134604257418382426148) (lf 1062971565098647632) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260681)) (node (node (lf 55528894308389) (lf 1008908583192444980) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362575921) (lf 8191237155624174780436) (lf 4362575921) (lf 4362575921)) (lf 1135039063399366828) (lf 3277117))) (node (node (node (lf 4630683653) (lf 774702703288090648) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877965025444) (lf 1062947928685772826) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14295916741) (lf 990882084149657636) (lf 14295916741) (lf 14295916741)) (lf 16443416757)) (node (node (lf 10403094675) (lf 783720903631814700) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 2023504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218715) (lf 8781641074365243818044) (lf 139103322218715) (lf 139103322218715)) (lf 115457138711704186634616894)) (node (node (lf 121506572181645) (lf 7084387486198430908456) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311925) (lf 693632413309550606) (lf 68723839311925) (lf 68723839311925)) (node (lf 13208400238163494748198) (lf 130857722298476) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227925)) (node (node (lf 125906229436549) (lf 9372026955618059157562) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 8707863083279293595668) (lf 565315) (lf 565315)) (lf 131407411994799) (lf 3195211))) (node (node (node (lf 11208351879) (lf 864785690951942188) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155279) (lf 107760126033962) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967038163) (lf 12616957994) (lf 14967038163) (lf 14967038163)) (lf 2056315)) (node (node (lf 99516339658901) (lf 864793393506025530) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466519) (lf 639588118269378572) (lf 1466519) (lf 1466519)) (node (lf 1576312102422495262) (lf 1153029265336959044) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 70927023808625)) (node (node (lf 6375858207) (lf 9371756731943835041836) (lf 6375858207) (lf 6375858207)) (node (lf 106115557138589) (lf 8191237152325639897102) (lf 106115557138589) (lf 106115557138589)) (lf 7449960491) (lf 3309861)) (node (node (lf 1384489) (lf 9372062987713613070400) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 8781496940485470027802) (lf 1630279) (lf 1630279)) (lf 70926084186161) (lf 3195229)))) (node (node (node (node (lf 548871) (lf 3342701) (lf 548871) (lf 548871)) (node (lf 33538393350187) (lf 135799081926668) (lf 33538393350187) (lf 33538393350187)) (node (lf 1925339) (lf 129752707727386) (lf 1925339) (lf 1925339)) (lf 2007267)) (node (node (lf 11610988677) (lf 6346436649659320827928) (lf 11610988677) (lf 11610988677)) (node (lf 16174686383) (lf 12616958003) (lf 16174686383) (lf 16174686383)) (node (lf 123159665344664) (lf 14898937898) (lf 123159665344664) (lf 123159665344664)) (lf 114852675792889672658419804)) (node (node (lf 3825410069) (lf 139653010391166) (lf 3825410069) (lf 3825410069)) (node (lf 12953526441) (lf 7231970430594467725324) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 8707854103567829532742) (lf 6913040483) (lf 6913040483)) (lf 9482761497348356702400)) (node (node (lf 1335331) (lf 9298239971626505338924) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 7231862348601457147924) (lf 17114341567) (lf 17114341567)) (lf 139104396091627) (lf 3391797))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 84665818234906) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 8707709969688055742500) (lf 14430134419) (lf 14430134419)) (lf 8389566549)) (node (node (lf 1163404) (lf 837756402578964510) (lf 1163404) (lf 1163404)) (node (lf 1466515) (lf 13288128563) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 120958090969136) (lf 14967070931) (lf 14967070931)) (lf 139104664527069)) (node (node (lf 6862900449933387776138) (lf 8855301933377975222302) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261234) (lf 1071933684510752780) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 125909316706469) (lf 17180917840) (lf 125909316706469) (lf 125909316706469)) (lf 3244301)) (node (node (lf 88255274414891845003001860) (lf 7896071253637961613364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96718788228421268288241712) (lf 9445615752638705991700) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 69826438291503) (lf 3408193))) (node (node (node (lf 13221601413) (lf 94568470110252) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349415) (lf 846766893926080548) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832804037) (lf 1071946878650286116) (lf 14832804037) (lf 14832804037)) (lf 974951)) (node (node (lf 14161240211) (lf 123156846313516) (lf 14161240211) (lf 14161240211)) (node (lf 466995) (lf 999920075568562268) (lf 466995) (lf 466995)) (node (lf 123709890928797) (lf 140750105870396) (lf 123709890928797) (lf 123709890928797)) (lf 140204578824415)) (node (node (lf 990878240020267148) (lf 1026943871617892392) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11658900736126696767532) (lf 738668409583337486) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 131407143297191) (lf 3195163)) (node (node (lf 8412526037914533249156) (lf 1008923977160769600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 9445795896623801139220) (lf 1614019) (lf 1614019)) (lf 8855513644349823500462) (lf 3178833))) (node (node (node (lf 891803995751956615) (lf 123158188351552) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 855780697969049742) (lf 7986610218) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430036119) (lf 107757508788266) (lf 14430036119) (lf 14430036119)) (lf 17114833147)) (node (node (lf 7822230220957885309074) (lf 1135009371148746810) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1368215) (lf 8191020978444014092300) (lf 1368215) (lf 1368215)) (node (lf 12913288357382577635358) (lf 8781641078763290329156) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 70926889590849)) (node (node (lf 105014032031887) (lf 7822284272944942678060) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 9445615749340171108366) (lf 139100905971885) (lf 139100905971885)) (lf 16040943843) (lf 3457321)) (node (node (lf 101716705222821) (lf 1080987070233444438) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035945575395639430) (lf 107762474844186) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 141303419363565) (lf 3342685)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 16577052686) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 846766893926006820) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 1215988393071165446) (lf 7084324427007554584600) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953460905) (lf 1112497972765573188) (lf 12953460905) (lf 12953460905)) (node (lf 136354475966616) (lf 1153051255569743914) (lf 136354475966616) (lf 136354475966616)) (lf 141304224768237)) (node (node (lf 101165338640532) (lf 1144046257217454192) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711622825) (lf 7305793435686459179020) (lf 16711622825) (lf 16711622825)) (node (lf 15772475619) (lf 130855172161606) (lf 15772475619) (lf 15772475619)) (lf 3293443)) (node (node (lf 6644129827) (lf 9372080991117006307372) (lf 6644129827) (lf 6644129827)) (node (lf 12819226783) (lf 882786895388819476) (lf 12819226783) (lf 12819226783)) (lf 139104396091621) (lf 3359031))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 130304007577765) (lf 891797393312735258) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995510293) (lf 8117450188125295378468) (lf 51132995510293) (lf 51132995510293)) (lf 16712114405)) (node (node (lf 1441932) (lf 1144001177240715294) (lf 1441932) (lf 1441932)) (node (lf 93091568025198314593337364) (lf 1071965570347876403) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846119067) (lf 140749300564016) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131196)) (node (node (lf 8043618172539877081226) (lf 9372080983420424912926) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 129751768203276) (lf 1548349) (lf 1548349)) (node (lf 134705543946405) (lf 122060555403356) (lf 134705543946405) (lf 134705543946405)) (lf 3162383)) (node (node (lf 99517413499043) (lf 9371810779537410097204) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197728433) (lf 990873288056635412) (lf 141300197728433) (lf 141300197728433)) (lf 13503584177088541540398) (lf 3178821))) (node (node (node (lf 882795696851353733) (lf 105563586388032) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 61026184060943) (lf 98417297195044) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295802005) (lf 122056797306916) (lf 14295802005) (lf 14295802005)) (lf 2023655)) (node (node (lf 46732801122323) (lf 1144008873822109740) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123072213014) (lf 14899634270) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329564) (lf 108864805060676) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445881521099734106302)) (node (node (lf 1302559) (lf 1144037461929738280) (lf 1302559) (lf 1302559)) (node (lf 106115557187757) (lf 891790796242894862) (lf 106115557187757) (lf 106115557187757)) (lf 1108016365720617126) (lf 3326235)) (node (node (lf 3154452519) (lf 1117015865776078912) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 891797393312661530) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 3293521))) (node (node (node (lf 106507) (lf 131956428636227) (lf 106507) (lf 106507)) (node (lf 26941189365801) (lf 122057803939882) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 1071964470836232234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816747)) (node (node (lf 5838725143) (lf 1026926278626541632) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 693631313797922828) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 129755526299716) (lf 122610245099679) (lf 122610245099679)) (lf 141304358969537)) (node (node (lf 122608365592719) (lf 9298023798844391161900) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697964) (lf 9530114062) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 68727060930667) (lf 3309867)) (node (node (lf 101166412513444) (lf 1144046261780856944) (lf 101166412513444) (lf 101166412513444)) (node (lf 663623) (lf 8707755000186771390490) (lf 663623) (lf 663623)) (lf 140753663541484) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 891811142442729492) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972559) (lf 11006197796) (lf 14966972559) (lf 14966972559)) (lf 2056403)) (node (node (lf 10671480967) (lf 7822203197156533583896) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 13153894451) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 107763951239216) (lf 6241869851) (lf 6241869851)) (lf 139105067180221)) (node (node (lf 10404224882845061103626) (lf 7084324430306089467934) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638710399019) (lf 8781532961585907662860) (lf 34638710399019) (lf 34638710399019)) (node (lf 1876069) (lf 1062970465587003472) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 1017911383462019235) (lf 1144037462332391470) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 7231970434992514236436) (lf 1581121) (lf 1581121)) (lf 1135039063399416036) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 103915460010125) (lf 999883785980239898) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200348022960848916) (lf 8781532974780047196196) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16980549845)) (node (node (lf 5570207763) (lf 864783497901375528) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025301) (lf 135804584968272) (lf 134702591025301) (lf 134702591025301)) (node (lf 191321265094740) (lf 108864268189756) (lf 191321265094740) (lf 191321265094740)) (lf 9445872510601273245884)) (node (node (lf 103914386186381) (lf 1008900885805629480) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 81373390077966) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099004218327990436) (lf 129757271130206) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3293455)) (node (node (lf 125906229469349) (lf 8855301948771138011194) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 1071938082557263892) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 132507192058031) (lf 3293509))) (node (node (node (lf 1543626759) (lf 810740296400142376) (lf 1543626759) (lf 1543626759)) (node (lf 91277957943850287122169894) (lf 16577232932) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002017000365523092) (lf 9445795905419894161444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249018101)) (node (node (lf 10182981059645284720658) (lf 123157383184436) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1515671) (lf 16577839214) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 999906875724660804) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 2080563215) (lf 1008901985585709100) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021045) (lf 7231970431693979353102) (lf 139100906021045) (lf 139100906021045)) (lf 8255283307) (lf 3326241)) (node (node (lf 11745419399) (lf 9150666030031676768320) (lf 11745419399) (lf 11745419399)) (node (lf 116561454579844) (lf 7231916395095520575514) (lf 116561454579844) (lf 116561454579844)) (lf 70926084202577) (lf 3539285))) (node (node (node (lf 1155211) (lf 138553498501187) (lf 1155211) (lf 1155211)) (node (lf 62126769446953) (lf 1112496871911751728) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711950551) (lf 1062958370958917674) (lf 16711950551) (lf 16711950551)) (lf 16846119099)) (node (node (lf 10671546503) (lf 1144019868938387520) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 90169349013516) (lf 4362543145) (lf 4362543145)) (node (lf 8265145767599913156766) (lf 9445804930211334963268) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224555201)) (node (node (lf 999903581552459918) (lf 9150539918246993887276) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592315) (lf 129751902421006) (lf 4362592315) (lf 4362592315)) (lf 62129722662957) (lf 3440943)) (node (node (lf 32438747488291) (lf 9298276037806919712880) (lf 32438747488291) (lf 32438747488291)) (node (lf 876611) (lf 10335420442) (lf 876611) (lf 876611)) (lf 958547) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p26626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a068c2af01a10b2615482c88aab195c2aa45598cae15622a8c6570aa1353e32b8d4e8aa7195c2a943ef87a20fba1f5c3d107d514761ea851c87bb0f3c1ee43e3879e0f8a1f0c3cf07c1067e156819e88ef196423b43e5879e0f9230dc61b1c05362e1e78dea902b0f3c6c547f5902a1fd2045c077017a376c0454e778a9e07921f2c05508b214dc1f24e7588321052730c4ab1cc139ce28f81cc9ce30f446f54dcf882e373a6cbc2631b2d205e3fb88169cdf0f3c22783e49cdb01dc2b0821f1aa939ae36185b48347068c06d4e69884209ac2e74c17845e087c60b4e678c7a1ada732c3cf089e01541ef48218d1a13023ccc5090e19074e16b860910421e620e5c1d30042072a731c16b05e9398625486289cbf001c72ec00d00e937d66fa85889b631c643aa479d85ae1ed43ce474f90621d3a3f5c02f01e11f9e6d887e68e4f1c9c3f5472d90621cb20dec1bd03e9396e1e984149cb30f3c02a83e09caf0eb46674e558fd620543de4e538cf20cb2728c68d0b0d393e366826d0ba138fe1888e3f022d0cc615583309c9b1d740c2474d8e9a037441787429c970e9c142478d8f5a1e32213c4270c51375e2828dd69c93012c09c80c701e5391e01481cc9c8b25cc04888f88e4f20543934e43897e390670987d09013202441887d08e8b20c43a24e3f85d60eea451c3cf1146135271ec39b065938ee398875d0319228e22c844b1c651d1e4138746914322841a088a28fc720a43f1432f85560cba71cc1851c6f1d3441787589c231b2c7084e358a1613623afc7ad0ebd38ce20a8e318ae215bc3144e2f874e0622716c2bd05e938ae05e80da9c531b4c2804e278c1e187435e4e258d961742711c675065d38861ea86289c3f0c841a74e1d857a03c270dc10d17611e9e40a87a68e6b1eb439a4e19889e135a70bc3ad031138560c4875d902a1d723b8c771105e1e0a709c8310fcd201640288291081384628485009c1f129c2804e0d8106031c35f4e0b84ea02da704c0370111381e32c86550a05381632c865509f9380e17286250aa538066d480bd1bb51d4e40a87529bff17cc2e84dfd88d613f2353c69b0d4e18a26fdc26f0ba9355e6ab80889bf3115c0764df78b0e37d640687ec9be70abc15680329aaf355c2c34df183d206aa6f7c6810b0d1e2e3fb878a9bdb00ac00f80929bd7014c22d83de9b5301dc01f80869aab00fc0458d570b0920363fb880c8db301541f145c18812103c27f45bb8b8216ec20a435d8caa0e546d4432d8caa1b62163c2ab06ba0b24163832d00a206dc063803290fb06446aa487990fa21e23e6c7cd080537a639a87ad0fb11c9641387249bcf20c44044de5810602041c6810102f1378e2408502864f0a8c1934de185be0b6c0bc483d907e20f26efc4a502d204826eec2eb07851ee641887b89bb704846eccd5d0e55375e22984d690771cd43d687c08f671ecc3da883a8f2320a43c84dd581b20ada3cfc83f0f3d374e18481f89ba30bac08b40f781ee10942314da78ca6369a0f9c1f305d20f0a6e7c46b09fd0c5618a81169b9b11143144dcb8c3e1ae26e4c653062e369a6e3c3990b9d21d643c886f0de621d26dfc2e905b607e2441c88310f1199632983170cc936ee32986648f2f0b5c3cb876a910736ec4414795872a36fa38ec71d0f290ade15082b69b8b195433786d49b870a6c1e04dc185520da4183864105911ebe32b87ae8edf20743b74dbf81060aac33d83349b7b18f435c42cd85520b326ddc6e910dd36e63b7881d105536de1548307059121f643e86ef10dd05fe22980f282f705ec175817e9b6b061c6d9c72d1b6320c43ad4daf8c821ae26d6c6410cde1ae26d5c71d0f65207e329863b061a199238fc71f103e18223d7c5130aa91e3e3d788370f1d36a633d86d88edb1ec4414876c9b4f18d4332481b903a206a6d2c62105e9368e040807f015d368632282ca9b3f0aa416342cb85520b2a192c66b05460c926cec081016701fc0594d9b843e15842c347e1907e1f826ccc66f0dad365e0cc81e48e9320543a446bf895a04c235dc6bf0c1a1aea6cac63d0d7a364e30e853a94030aac19645438c7e1af229ec65703ba14642a943c58a7a183c2a143c1878a0b6c1e049ff93b627dc37989fa93bf277c4ff86e51401364632185389b1f0c540fc43b387720ecc17a4d8d88d60faa405c80b0f77209c3dd43bd85d20ef26c5c04f07c136261308d8785ae1dfc414879a87db0f441f64781903a1e022abc2af01f635420fdc1d90aad07d60fa82dd03f536160f085130aa5080e03e82029b0720bc3b84d81860e0efa6bfc7311afb20543f547778ad21ddc0188021033e155429a85cb07ca167c33c863f085218a23bbc1dd03b6173a38cc7190eed35ee2b484148ecf1fdc3b34d79895e18a23b9c8310ee535de12b80989aeb02646accd590ee535ce25984149aab01046aa808980ee02226b8c56704aa080a04cc079013135be18883c2904320dc4104d6d8ec220c43914d6b8bba16126b4c5610b091e5e41f87969acf04340c34d658ee220bc3954d6380c602626b0c07d0131357e3958737905e1cda6aec82f0e99356e3a78d5990621ce26abc80d0fee1cca6aac1ad1aa71cbc3b1c8270ec5354632b81d905e9070621080a8836b06d40e080329a9f07642a94d4d812205526a5c2f906720eba32dc64b0cb5) (q (ReplayFast.packedGroup 6 0xf6a7cac5610e253e4e03180969f2311bc1f54dd7894e051c6eb4f8f838a367a7c6c5610f893e2e273846107d538ce20c8e328407158410982029f1315841014f87826a3c440984f858026080a7c1c6850989358e12c8d629f03129c2358f7d082a3dfe28b83f09efb11ac2a983f09ef71f2c3f24f7989b2135c31f86710c513dde253846b0a0a0fc42e284fc8cf702f47a143958cf60e5436b4f75872604d27b9c157030d3cae0b28f2a9ee312dc25a8f6a9edf15bc75f4f6d8a3e06c27b5c52b0a6218a27b4cde71ad53d9e75d8f1f0e821fba7b2c1591ae13d8e22783de9ec301d415881e7039114660ee8519033d3d7e28284d49ebb1abc22884da9ad715746b54f5b8e5a36a27acc49f1e86357474a4f578c7a14ea3a5c74b0fdd11362268f029eab05d40bb82f49ea710d475d4f51827a3d3e06381349e9b105409a867d065d3d2e3968dda88e711cc2194f4982ae02a27a3c0b9002603cc15881b09e8b06ec019482382ba129441147a38f4618227a1c15d094a04827a0c50b09a9068e0d187109c3b045470e4f3f80ca019c17a4f3d82de398a78ac0c71e2a377a79dc23703953ce678184149e2b04d40b78f1487cb363429783e51cc20f3c2298081083e141420a84d50ce239f40648f1c9e6f014c22b83de9e6b38dc0c34f33893e056475281209e6338c46b94113822a044c17a4f2f8ac2087c1038d651c113cb66ac809a9e130f447844f2b9e3e3ca60c38f278eba1cf2792c06d05e93c8e0ac80969e4302f406e4f1f82ca025a78ec46708653c6e03181591abf025c6af80869e33096404d445d8d5e117426d4f178ad235ce0418d729e2b1ed426d4f1389b604d4788c3930f693c3e29a8ec69ac3094c6b04f0d8e321c5a06ac191041a06ac06a87149e17090c02680929e1315a473a483b907639ea3a4c7490e613c1e0b4809a9e0b03ac32380ec9e0715b4780c56b0c513bfe07580ed0c8e367a77ec64505993bee05e88009df3085c748c56703223a4277bc7350f993bd673086290ada1052779c7c50fe53bc61e784149ddf11a42194df980a637e272cc0c9086503d629a8e5881df03d400f80ee9dcf14cc2968ee69ddb164c20a4eeb896a18a2774c59f1cb71abc34e8e611cb618a2773ce6109b2135c34e8dcc9dcb0e443da4ec78ad208dc7634ee382d2025a737c0550a6a39ba770c3e107be10542958531085212c43144edf886e037276ec6a90b3d2096399872b0e321cdc4124edb8e223b5a76ccd831daf1cac0444ed580aa14d41f14ed39d7e0f72768cd5f01111b76387870d0cde1b723fec3950cf61b723e4c5130aa5149e29387fd0f913b3e12c8d4a9d9b10242d04ecb88ae0f8a764c5691d8f17c42d04ec58ea6100a761c51f0b413b062b6856b1d7f111c22a86289d7b127c0924ebb893612fa3e0c7c11d731cd40434eb78e56021a739c18f1ce53ad629885a50c7e0f8a759c72d010d3ac62fa85a51d5f18fc35c4ead809603ca755c6cb09f93aa607d80ff00653a9e39b80969d4b1d4c39e80969d4702f40904ea1809e39ba74fc191040535ce20e8d729d3b15241f083df1d37190c29d4e9988d60fa274bc77300f2158412987c5002e080a38dc56103221c6c3e64e958fca12fa749c05b1aed3a4612c82029d1f126c3e64e8d883601a4745c24d01513a260cc80329d0f127c0914e85807e0222741c05307c53a062c38e7f8802130273ec52f0a6e18a273dc43707b539e631b85130a75393e40b85b29c07357424f8e0302410b5e16b88409c5310d425f4e239aba127c0928e03802a1c4a700c49f1bd702f40924ddf818e04c26edc037010d3636029845b07c5022e252808a9ae3016c04b4d5588320faa6a5c05b013120fe20d8069015120de24c87c4906b19ec1ca832e9063095c6b1482f82d22004414c00b012d209e2ae82570b69209604c800d04051dde2038776904701ec700481d80ee3552045c03f011520462108e4e8ca3107471440f78ca203da400c07b1bbd1ffe20b8d8c840301f4100420780fa081a2a3c64f0a8d082603e8208840b01f4102465d80fa35c21edc3c707b5119632884648c97192c32e44638ca2118a363c64d0d8d1b1632686c4824f01ec093411f80f6047a092c07b0249048e03d8122824301ec090409b80f2026a15ac2a10569027603c809c812f01e404b47dd86fe352a043c077010d1ed61558e228f471ed43d142d790520b5a3d6c8290fb91c6e3d6871a8f571eb43d547798f5a1de23b4c7ad0ed11d5e3d687568e971eb43a547418f5a1d023e2c8310f89006641880188ec320c43b047fd903a20023fdc83710691fde41b87fe8ef720fc3bd47a98fee1ea23e3c8270f8d1c5641387148e2720bc3894711905e1c423f8c82f10211f2e41787f08c13209430447c990461822288c7fd0a211f1e3fd851088071f2420147c58f8e100a3cdc7cb08051c4e3e2840285af1e6c16b40198e26006238dc71b00311c5e38b80188e2b1c5400c47118e2200626b1c0791ac5366632a8d988db30f3c36c46bf81061afa6c2c6571b0907ee32b81fa8267020c099412f810604ba09ac083026904de041813687e30f441f843e987a20fa20e0c081038102a604080a88dab195436a433585560cd2199c2ab06651b7632a86dc8daf195436b4131810604c2219c3d30865024e03f809287bf0f3c1ef46db8caa) (ReplayFast.packedGroup 6 0x38b2419c05b1e3d1a4e38f88330d25388620a83d387a63882789c147018e12b47898fc2a1d3090c2d241ad80ea00340d650e78792174a872c51f07b93b2e0298ecaa1c7043444350e1809e3d8a849c1650936424a86fc133026e031c0aa50dd8096024a86dc1411bda1afa86cc7210e6e35822e9c49b0e2517362e984090b99435e063812e9d130f440368e88a1ab11b427f50d38db60d741c78378a1a318c415b50cf8c56192a3d9c7b30d21433618386411b3d432e117821f18391b1e1cc86da8cd319a436350c987220cd2753cea71bb53cb67968e909aa702246a981b09bcb1a74843440b810602040bd84110816379437f86f509f9431e35684d8984317c461050c5861219140df82ca9bd337a470450c3871a0efa186c30d05914306186863b1b3d0dbe1b784daa17f0c8404483510f4f1e9c3984413882608dc2d150bd8bea1aac2d150bb9012161a6b6c1ab1ada01d285cc391140142de35a85a2a16b087c0445093a126139a859c7410ff142c604d8fa9050942be0a5909ca15b050404950ab8322197284cc6a5213142a63598628a14f01a401950a588de428e2a782f4a14307a403a509f9d26095c7d48282a13b013484e43d58c5238c41ea8fd4a13b08fc049509b873e0df27efc5671fbd426634c862881ab01f406a45b780d21f5c2db8817080216c274cc4171d31425e23590589c8301ec19085671c45057e72084c080bf017c0af80969c8f006c72350958e7e205c2da4819805214f41f647798ef220622a8c5130aa1424e3fc8741012d424624f815902451d5630e86d687ff0ff400a83ff211a0c843aa908f8e32081a846c3210249422e16081c8a11335fc70450878a6614b431450859ff236a22dbc41b0fae1f3c40b87cb09d613940ab846101520fc412685450b6d420e2878546a103058c6b8507f884201a42a483eca0fb176c211507b8a6614b4730507984220222293c55d0aca149a161c1cd0396066c16186288f3701ec2b0821d0642100c3cd87530e3204940098ff4a0ef0c74340837aa0eb0e9c143507389362082838c2130bd2158421188090b093e2e24d87cb0e6e3c7c0b280591f1541be207858f09b541b629585311cc21352835c4c11d733ae43f74dd3839a07440ec8dd2a0d33764043506780d21ffe1e887fea0cb0ed414e50638d56169a802d0051c1117fe253876e870b0e14103444384fa062221fc4430bfe10fa792c06b1e4941860a08fcaa0bf0bbc0fc505d82e204da82dcd2b07e6345282cc4a7082e13f282bc04f07c50086017802101e11fae02887eb03a141560c68f4b0eb5414e0558b36a0a30e340be82df077d39d61e88e74a09f04340c6504d80d2412e20d83eaa09323cc1ec88f6a08f0c441df4dd1862237441df504585260f02821c159023d222e44588dd01b223ca820c1691ae140fe1158088a07b13cc81dc39b0db5232e0a580929193232c4648339119925961188964984308dc7ec496b92d632441188c6692d7087c10d8cca82ff0aa4157817e92cb086c1158c2092c325844bb8965067225aa4b0c96112d20d044b14961867a0d1c4b05039958e0fcc55a503796e205a45fa50358d4a14ea819c043011140c61fc8aa09d5b0aa41578eaca05f1ab426e502d905a192a815c7cf084520be6ae8737105d40a62f78fd8a04f1d9c0d5502581fa00ca811c7530e620222810c6570caa175280fc8df11d20d04486501d97520fe45dd479f8f3e20ca80dc40f080e406632b86550b95405e03583eca02b0144075501397c617a45ff48019ab620027cfc05101de03b41548f9e815b0f443ff8069015940462ae8712a01f17a42114ea780b63a9c395500d8a3e0f8a6ffc6cb1bfd13b60ab846109d9402e4148120a013127c09050079b5240166bf84bea0071a1426050018d1a3ffe24f84c09ffb126c3e24f8d983e1dee03e8f8c8ed711ec1f5425f84be1dec3b54fef9fde0222114c2291c113fee36184ea9d47127c7514ff99bd2108a7fbc2bb01d53fd62b082069fe7010c0434743821a02f406e87431fe31cdc7b243638036009c2568141026a1afc04984d907260d8c3da4fef843e307a7f6c81f03913fae2df8fe983c2154a7f3c4b30265076e0198df303b60bd27f2c6710ce610527f1c0a303013f861c386c49fbf09541024fdd86ce0efa7edc6690d8916ee2dd86d69fb315a42d1466f8cde0cb27ebc49b09813f56253841d08293f4e020822f01113f462f884210b9d3ede11a80928f2710cc780476f8a163eda2e0c55b0d02168a17dc4090b8213f41cd86d6856b0bec0d382b503d61dbc3c94f759eea377a7e7cf1302613f3620785a09f9712b426b4fc98096051c0494fc7888a11447814fc589663f0e09c8dde9f8312b409a4eab883a3aaa7dfc49f097d3c062d385a10ce23c0276dc077042e064476d4fbd8e2a1cba7ddc56d0ad6116422586289f73064400c47698ed2203a43ec21710f93ede35484d49e7714d479d4fb58f6a04da7d9c535046e0f8c76085a09f6306440d64faf9bd2021a7d6c41f09fd3eae24f87c49f531cdc3c14fa7801a080a719c3d11c653e9625981809f4715a42e84e4f8bba393a7d0c407014a377a7c7c6451f1d3e7e06282f49c9f0954727879a9e9309347a44d898d0216921c2c3851b113e7628986289f3707a44474f99896212bc7b5482d8f3a20b27cbc0490a4a))) (q (q (ReplayFast.packedGroup 6 0x3fdc038820b0086022439989a9078e01dc15282a70e561c4402c87cb13560fe45648abd04d610842f885690382174424d81570d8213aa4d5c41f02e20a2405449a98f521c64105860505a60b4430082a3054a0a842ba8a8b14e60d441a6910f04020eac130868f0ff61df24d2c07104762a0a4ccc7330f5243cc54748f1818e04ec02882c101e521b625b8eea8c0f0a8c152865d0402181c54947a799861db67f987a721e5181e12681c08b1b28c46ec8a808aaf0a8c15280430422359483c407180e20b3a18bc40f0b490b3e04280b6853f1f4421141e59afa3f5a038ca1300e217c40f28ae085333fe404341e580e217c414c828f05361db42c68597059e0a7c52081e50aae0de20f2c29f14820ca40f2429f878e01dc75e831683cb0a7c04080a5013e0c5c520816b08ca04b415c81bb082a181c0f283d10aa120ae15c81ca8f03031c09b45578276155a3b6c2cf03960b042abc043010e1cbc3a383f921f22882202c4090b4907de3228d9e83b3183430e853e835f03ec219407180e20764570407180e207640d78a7900860f1c03b80871f7a1ccc38c81f7053f20fc89441f780b20a8c152824d014e361410483ed0ace28da0d7c29f066e01c40ec81af034209d42d381cb03ee1a7c355837106be0da413386d70ed90a7e03881af078e01dc1458ebd03ee20fc040829f01520c5c2028409148206d42d180cf0d3e281c84341f7878e01dc7de80591d9a02a2038c1d915c2028c0ec809f062e02940ab81af03ee29040b7816b0aae01c23bfc44509b5181e14f8a0b05e9155e14f81ef03da353c16a82f507e2281a0fbc0a3035e169c55b85a70d561ad405181d9013e0c5c05281af03de07b414b8dc903ee0e6c2ab41f7853e07dc16a85a107e215ac2a9455782de05dc5248a4b147e143436189fe85ab196408082f483ef055c14f88f1140e398a0ecc3c700ee09ac0fb826b035e055c0ec82d500e30a741cf8043078e01dc0438fbd0e621d74038818485ab15a4210826b0ba20e6c04f8fd101020a7c15182a103de35442ab816b14023b1c0df886d036907662b4842104d617441cd90191fa206bc303829d076a076416a8c208c0f15a4210826b0ba20e6c04f815720323f440d78081053e07bc6a8855703b205ac16a88f10b4e0f440da41af835e0b3e56e8043010e1ccc38c83f914a906be50483c700ee07dc0d78569084228242e88fd10b5209d47fb82cf05a60b4415182a107ae0e6c2d085130a7e183431e86370c8a0cbc4d58999135226b486782610f0220aa0d7ca09078e01dc0d781f79d7a07020d7c569084228242e890191fa20e6c0d7829d076a076416a8fd883b3055c14f817102ea428c47841af8ad2108450485d107363f4414b81d903ee0b7c18481af02fa0b54232c37702520df216ac6ab0cdd06be13a8ff70b520b441698a090ad23f440ec8a4d04c21dfc3f181f70612055c21085d10c0e0b5415182a109be05c427d81af11e226941f38464949b07dc18482a3054206bc4cc4a0985460a94126826b14122b74526851f14f2159c104877514b61d8c56a4a4d8086169c35580870e661cb438c87d114aa449c2114a0980862932503ca0907ee281a527c307218529365279115011244243998a6122222932527c2a3054a010c5498a63149e159c10b911295c30fe45644ab783960da414e4a3780ba2ada478c2a70546010c043872b1aba047c51c83f3146d1db616782d305a20a8c47588f1117a239c0f586eb0eda0eba56ac21721fd295652a8a6d042e446a471c5df08450c5e15382a30086021c3958d5d023e3d0c0ab80a9083e2b520d7c1e7052e07dc184831711c6147c0d748e38542169c35583651db2238c46e86f315c106be0d783f914a906be15282a1008606bc3b38733010d1c8638887209db30d941af88e09593010c5368cc31db22b22894cac107e62aba893c5df15c1284e7fb8a12a213010c04387330f520a8c150822b22120d4428f86810b4d3b66887821b1db1449616081caa17f086c85f4edb80823b6a74bc2131d2d388e03d8e229c0701ec70150d39b8a434a796c2591e593df620b8f7c9eef105c7bb48278bba209a87ec04721f943e601c90f89be300ec6f8508d893e4232867c6ed219d0ffe00b83fe8e8700e43a14c178462305a7eec3071fb93f461358fd09fc70e5c7f147c7879a1f1a288c3cd0a2139ee0238e7a9e3b12bc78e5123883e05dc1cc80a8a19b0da48665121809e0f7a88fc6370cc9447620485a2a2370a8c15291198ace081a887c567221d445e2568e74a22b086c1158a4ca22702246b2cd65040d44462b38719221d4426021822b22120222887c2a3054a086c103510d8d6a43c2885c5dd0b654426399876721fd441e24d84e6a20b1f2c2754ff7878e01e402d8fbc822b04547fb50f3844a43ca75ec0591f7937667f98dd9054e0a8c75e4fbd854e0a940218fbd1fe5371e6e385caa2070f440419101818e20640194d4f8a26353a845c051211520ee021883b1b5143fe15282a1008206c287ec2a7054210dc07050fb809e024a87cc2a7054243de08680da9c1b04f47064df1854a0a846f850f385460a8487950f589563daa879c3a706993d7e2538f5ea1e312b40a184daa1df126c8034de99bd2108a876c41708293e9e3e787370fa21dcc1298fa71ac143ae3b187749f87131c20a4e2d9d12) (ReplayFast.packedGroup 6 0x34ac1248c4b009207a429282231f623212124c3f9083601a41f68c85195215140e287bf102e15841248d2d0bba192a124c41b00d20fb42a483f907ae2934642856103420a9c69281c50f7a35f43db8d5d0f7e203410988930bce34bc12785890d02148c12486fd0122330c6c890730dfe142c68e4523809a0a9c69283d70a46330c8578d1d1226407451c814505822ffc1bd815d063a3a1a127c3f9149a106c03483ed190a15241f58469009a0a9c692851f0dfa148c1278cc291270fe41eb8a4d083601a41f68c85038a1efc40682130a9e158402682a71a4a1edc6ae878b14aa161c28f83d90d02224c5ff867b203a1bf46e98523113600bc0d98cc31b1e051480a46fd949a106c03483ed03420fe41f580810df9226e026852303960b046614893883601a41f68c850426153c2b081a1054e34941f5897b11260a0c143824d073e0e9c41f8cc31e7a092444d497b88fa12048308d1d12ba296c4bd489380e6106c03483ed0a920684449824d1fd60a1444e83a714b70924661489380e6079c20d806907da01340d083eb010220fc44986fd8122092437e4a55842635a213dc7190ece3ec413d8e9e949b0fe45954a4b87e62c8a0e2c1c5158629261eb90308fcf06343f384c48f571eac4074a418e9e1d847a38f42835b1c940d6436f9c9204e42568fc906de3c4a51fc2c106ed28e609c909c946f1f943f485d30e8e004406e4a31804e050404f86be91ef23dc28586990d4a37348304893911e224c0e681cb04f2066444b83071e7928be13681770381284e87387e520e5282e0a1850b205d282624d84371d29281e28284a70296135a4eec4231c061f3a4e5c0cb026d26060a0897f895a136a3a6c10d0cf602f43a6497d841e0c847ef8db104c125be0ae84a509cd257e03d84a51d8a19ea4aed0730d1a37da076c0c7027203b24a0c0c702764052489c4371d75241e0a08903895a04ca47bc1411187142c4d4489b8572119244cc07b05a1222e29282230b0920b63eb84228d4f050c099464b84aa16ca0e2c1c5083615f20e2c1c50afb0fe4180c3f51a0907160e283f9165606840fa83d7078a32146958ca9043214940f489410122230a0e2c1c500d20fb41f580b707f20a9c6928545078e312c6428d2b1952013403e85610a46330c8578d1d09360c047278d2c860311a42a483008a471584654821307ae0e9c2918d1d0d1a41cc3f687ef101a1ea43af834f1c5e063418e832102ae043480e857d2026161a2bec13921ad148e1e3809302822ffc252879a860332a46958213007a0f5c8578d1d049e0f6c73d8435203a0b040a280ef04a31204467424f995234ac1098ac1158a0f64291824f1116179c2be8d2f0d4e262423c8980849f17f42df86df060225ec4af847d08f6093c128889b130e0444085902c86031b7c23f848108f21c0c4bf889912ba25bc180864b0216093c128882c9117261423c897c8d670eb414341c5807a082c03483ed0a8a071412483f9198632146958ca91a5a159c1d385dd04aa0a142d987f10f05071612481c48a7326a426b86b31cc109261fc80b7047e312a0e2c06907da15241f583d701020924123809107f232a46618d2b074e1bf428f85391b2207141ed863d0dfe1204077901d086e222c68e850b07811bfe26e8d1d0d1a243237ec469198632a41d38d2b0a920f4437f85fd0b7239d437e84790e06412237ec8f31a3a1a3447a86fd121923ce4d486a51cc11bfe6618ca9074e34ac47983d9120e240c2858d1d0d1a23dc37f89129207330c65483a7078234bc2f389dc91e7330c65483a71a56281c23c89cb0a16347434688f30dfe240a4e5ccc319520e9c1e08d2f0bce272a503cd2b1986281c68e868d120224347f28542940f330c65483a713523f94314863f0d4a0f044e449a989b213742288e60934b12b47a84999875606220e3c1c71e8920ae0f782bd03951fee07d8135019e3c0a3d3c21b045630723c0c1550f02054a3becd7f01111db60b881c10e23009c09b468f881e168a303c6570cb201a41f846058b4e41bc2d246018c0230c410d8c228c0308ac10b8c6a8b1b08ec35a85a68aaf13cc27d8490888708ec85b43518b3e103c26a434d8bea107c13585691c490b4e625821719090b462528712854f0fd48338d04854b126c2b38712854707bc41542a1893e126c5fe4261894a0574091412585520aac1bd40fb855e0aac09a40ad81f603e480a4071942602b409280710416010c4cc8088824b01c4105804301120a9439987a90e3202b422184bb1fee0b4c16882a30aea0494100911b04c21df43fd83f90c0a180415182a119860d441a683ab0d1d04961fc8a6c815b269422186b500e208ec10582a70546010c044872b1aba02b42ab84010ab6049452080710416010c044872d0fa21cbc3dd86b521e210d41ed851f0b3e175c2118ac0815b082c02180890e563574153808514da16345178f4314ea0fcc0568a688b1b010c1e38077054a0a9c044872b0e220164256814321e213641f98a6908f2412a221c58d13521e9c02183c700ee0a94153807104160224395871100b21cb43e887310eba1ccc3d487190eda43cc15182a50402181c211815708851db63b68a629353163403882410416010c04487330ece37c452d458d80e2082c7fb804301121ccc503858d047626a46ec83f91471281e04280b7134a)) (q (ReplayFast.packedGroup 6 0x2caa8a0c0cf228126ae0b880a881170fdc1f3830107ee022c4d58e6519c126ae1fb8bbb006e017403b83f701160f248a2855d021a36a46708ac715863474399872b0e5e203480885d30e4a1d1c24c849f1a4a01d45ff81e702e226ac20f851f22b634bc28484ff0a02119c3648e7c9357015436c843501c60ac44d5514587ee022c67080f51a5544b68a2872e9357072c0e7802913553eb625981711f59282e2fa8a0a9e3b033c78e50f58a161aa41a88fc70b3d022e04583f71895022e1fb808aa0bb113c28585f50d521dbc1a88f6d895243d2505c6a90b4d022e0458b2a8f570a2c05442d382ba19ec252914683470acc11686870f55022e5dd9163011601dc01d805d0792043468e8ddb0e661cac39787190e4a1d1c03a81a3017202f45ff8c8505a6159c15291190e264174692408b9eda330c5dd844f14161ad48788f5f17fe34940ae82d30115282e896810d089e01dc01d805d07920224399872b0e5e2034392874700ea068c1ee80bd0a3e34ac5ff8a0b0aba162440e86810bb243c46024f6d889e2eec1158e090e5e1d1c399876700760434159914d00263db41ee48df8566237a8b2cf5f1e3a1a82388c19111363fd4126831d0e2202a28b1c3f7200545861fb8ce0a2bb08548ae505d863a126482e515f818e29828aec3212231400e1fa8ce08a23127c8014193832614421a7c687069d456e3429048a2b3004c10447aba1ce1eac2c54305860a07aa8abc68d0989455615287e51fad0b5e1d282d6a2a7085c64442d1894a057403b8eeb010e0054395872d0f960b443e884eb0b56108a81fc041207d454628a85730c1a14ea8a7cb1d045e30ea462c911118a069c470514d808a0acc06d511983224462614c231045e30a28a5c2b303613f463b0875a9aa70acc6a9480990123f427d8c2191f61452610e910e945b36c408f4a2b945a28ac17a51478e9e1fcc27551458f760f6a525ca4b16553bfe07c8efea27744ec60f821b1859372e3088dcaa287196424844cb89961692854c7cb220d311635a8f948d431a848544c1b988a08bc10f8c1aa25b432c8964da58c2a36924b2cc1712c9048e08f812300261004103434f87560d3a617cfa5026925964b28c2ea2831114219513f894e373a804c1ef03da0bd2414c159105240227a8c4531ea144f61ac8136a277085c1158c66999b33342ef8cce8f4f330c10d8c8483bf1e9c66141db83b6077c17a513985ba44e27efc1591fbd44e616d8272a26f08ec2d386b11e0144d63448fd6a26705745a3513182da0bd2831c23b20c544be20784da98d308ac10d8c1e985f30bc10b8c688f273f343c94c7f82b24022079c35f01e5311663f8217188944b66268217190d44ae35a85a4a25309340f3829ca24f12940b48ffaa24b25444ab86eb129144561c785d084cb099488a4ddf8276377a88ac26905e93c4670689a51e2225fa762c2a91d89365e03481ed0a9e365a889c085015d40562848eaa9b2301441609015211600bc0cd8d9101e544460638e1ca21f0c847fa8013023d442628f8e46a1ff3d2c3e850f3820e2502873c68707560d4a86bc4b30a12373a867c0f9022d0fce1f98ab0a14b12e420a50a38d0e2a0a151c233054541e61fa8d18a0df149462e41e59c120794398506984660a72827c5d91a5d412e2ec8d2c88eb3c9423a83f0a09315742ec8582a05f19542e6502d880212f280ec5d90aba1a1c6ab4a838bb22a0a80ac23322491c3632986550e19404e10f822f183d3fde20c870f0e16198c3668f2507d642941f64fdf86423a1a7e8c55d0bb61612412c825011106be08081ae9c7b0f4473a85d11faa12ac71e4dcd88a237327dec06907d5193e0ae8e168c9b193432785b09f2b12b40a184d892830b044a04f77827a12b478a497f827a25fa3b6c4b30ed93d460a4902e9e9f22645ff4f4788a6142c24b4d65818a35927a2c38906b61ed270ec0511c393c4e79e883e9dd741a47a14edf875a06320c5c3ad03153b662928c4a8947159425187129d9b0ae418d4049859e0122762c30705e93af60218eb28b6715742d94e9588c2055c8834e8d886e12fa740c2bd01dd398e113868d0b15393e3e288128ac701f47ca45278ac6149a725c38b04e138ae08682b31c5538e66b48e379c6e25ea716c3a7209d380e0ae8e390cf537de2ae87c49be30e3c36d4d5188923542291c0510a4530c60a084ad012630c426d43d58d321a941ea4def8cfa0cca6ecc15d094a13aa6e9c4d508f61c126cfc54f07e135a619082609acb031c0be4d5181923c72618c20b1bdd2b8633d8bd295bb17a4113907495ab066c28e4ac98ac2084c2c342a580fa0a9253cc3a714f12af62338eaa956f0c844734a7587a229d2549c14521392a3e18e834e951701a423583f0950715742c34a81844e1a347404a7984aa083c1424a759eee3f52539c1391e9d29b62ee8d2c8bab1b042ea4a6985520ab40e747998d961e62531c31d0411298609d813494b71b043834a39844e392a4bdc15d1c5d226e2b082191d3d224e2ed8cb48f37127c3cd47bd8bc6351a325c5670c951ede0ab8e8c8dff00bc0e446fd82ee181e136883e8a47020409e8e0d018e03cc0b5816f1c590126024903904f7106c303404987f22b0c1fc80490601093e111880d0ac209ec52a4249807a043405e8ede838b089c728404987f207143df87671952) (ReplayFast.packedGroup 6 0x1e415582af012e3c7c0ab8137093212cc53b8a8d15b2289c2b0868d021a212c38948af82fe290a336c9a70cda0fe451a466d947a291c310861305560aa487d823905261af4519868d11de239419c88fc87f715fc508817f0eb21f3c3f283fb134e290a1fdcad11486108c17182e705560abc09c813f0cda448421a84bf098a126409b81570302061c0c486f1115e1a341fd850915c522be0868a1a8cdb19b41fc8a1c8cdb0fe43368d66915b0644312c045229515fe508817f146e290a0bfc17f15b62b442a0c1591ae21cdc3e787391c26016c03c849f1e66108c26080150aee1f120bfc2e305ce04640bc82e505b228442a0817f14561d0c1fc843522422a9a2a0c54114f505fe025817e8a830564312861305560aa4457814b215e08e487d83750a820a6c45688b30afe22d2457c8af06420fe48708a86915f0564155891d1ae21ce43a788af028e047c05e8a1a923b08744578091123928a63e7907c824b052409249a785c60b9c15582af025e3e9407d484181862104057496f855a0aa429a81d090832a14061884089473c7c0ab84a29083292411e8841142a25bc532866d1ae21ce439e874f0eba359c50e804b012604e40a28a351fbe2a1a4b7c05b00fe0b9417383cf009e44846f9843500de3d9c56b8f371d3228a430d87430ad235cc5214841a062013c7b18ad08cdb0aac157815702b2059451a89a71539128e15582af147a269c567417f828e05fa061c0c315ae419c1fb8ab087e70fcc1fb8a94824b1ad409240c3950a128c0558a4314220306252815d006e0b447758015018603046ed872b0e621cb46ae87cb11321d743e8826112de13ac336818908460dfc37586c507ee21043f1846289472a142518ac115a12b1613584210ad217c42e74ac181020ab41578ac107ee0fe45628f3715292b161e880690066014c8184ac18156284425182ab055e2b140aa812f02ae376c39587310f961d741fb8ac095db3acc3f94ac59bb60fdc39587310f961d746be8fd70d022b040ab8ab105560aa441f8289051a0dda560d1071ace11848268a1e89470aac15789a5095a128c09b814102ae28445148a61807e021c3988a3f8eba359a51bc1410945269e259813692bf23f41a088e69223050c251481d848a024a2d9c0bd1e65128e25680fa8943052c35a824502490fee15582a9067a0d1c4d3405780ae128c04584a080af419c25180570b520fec2d987c787f22c72251c08b094634122d9c05300d2106c1e880810b651f0e3958ff28e3f01a420d827b03da07bc38f47b79aba226400a8f428f3b031c1958a608947128c595471f9eaa1eaa349c289107d18261908c6e894701a43ff806908360f4402b85a90102128c02985b388ae0f8c1f688190f92361401982e91aca20fa273c41b00d2014c1e880812201128e02b84a3006e021c273872a8a7b08cc51f44e780ee157468e8d2519c20f1c2e944a3894600dc2ae80870e56357429e845304f615742ba85a9027a269427382ab0ffa142c2918d250bee0f1448b89110d863b6467344a3806e021c251850b209d14f66928f4f078e00547a18bea89cf09ec09e89a509ba0aac34085232196355a251c72b0aba128c5ff8d2519c20f1c44c44a388a6064e09e8fca80af015c045819309430fec591443b9ff2376a02bc0690ffe015a1d2c28f107d015e1d2819300ae01a420d85db0aea02047de83ed08c215141fd8aef084616dc36187d70f9e2bd440b87cb0b66093441f815709ce441c24c8aed1de2113c732850b0a2e0f7481a84d487f743fc83e43a583260434034841b07da15142ed907d0fae1f643af8817030e1edc2d9419383262eea153cda90e621d747b941938116341459582a700d2015c3ff83d701162b1469281931a390a9e595810d00ae16a46d487310eba0a9a180c5170aa50a9e034841b089e0f741f68d851ee620fa0eac187220e1f2c3ac41939b521cbc3a390f90e6235f439580770aba174c75d8fd7079a0f2c21c86830e3e1f0c1fd40bb873620fa02bc0bb175202ec02b85db210a2c7205dc3f900af022c18080bb00ae3384595803d1db20f1c034841b07a215742d4808100ee075415384bb10320fb45dd8ac1158a312c69280330a8a04346d4822f01721ccc395872f0e6a20743e6880d09461d1c0c985d9094216248a080dd08761a4a180c30119a102ee05d8b2a84a30ac484d40bb817633840eac0370aba0a9c5dd8d1d1a4a043451b40bb99c2106c2ae83c7054e3ef45dd8d2508de04346d4873112be1d745ff80bb198608cc0a18c85043e222418a825081770a9c692810d1b521cac03b855d078e1c4c398875d031a0e7c250895f17fe1cbc3a384a30e662034034841b07da15147de846f15862b14560803704624074697850b074a0e848b68013017607541ec80e306723cbc64241d58f7601a420d827b103a0f6c2c487c70bae10ec34086090e1e1e7433181d50a7945b606e80db07b20d1c2c4516b94b613928a0c037021a08c4292914d0026354a51bc437078e28dc489425191720944039818684a3106c7de806902ae02a414488b900e60944444455188d2450229ecf3d05ea099c0544021822600820fdc1fb0aa214f40e65169818e054a801c2151d3d022e1fb808b1e6e400a8b3c5351d953dde2298f76a2b715b419a514787721c3a8a2c4352241022e05583f70116)))) (q (q (ReplayFast.packedGroup 6 0x41cc6164a11a1f628448708c52942331644b48c5720e630b411c8c1f1422309a540c51f20ad297662c83c71f19289e1dd87d10e5a289c52e8a4294bf0eac0c64a5d87761f643af87cf0e6e25a462b8a5f14ba013c5408c27150a314c2278a4720ae30b4298852b1cc22a1c0a0897b17a52a1e82b90fb0b3a136a542c3bb0fa2384c4b48c57093638a48904a8192d2315c055883316a129460868f2a8777297c52e83f907ee30ec6218f3717260eec62e84230bae17ac2f285df184e316462d8a8115fe2944629844f1ec60f7400e85310a5639847844a818ad201fc890823d1e12111c2d1867314fb3dac40a4a5192d2315c24d8da90e6235f489a84c1185a1a0411d8fd887770fe461d83f718863cdc5c9896918ae0eec57f8a5118b241f462d84191502314c6d4849b084643bc39587310bae17a421a87cb1afa309c1ee83df098229f400d86810d1a197c1f58c2d08c20edc8b54a8187f230ec1fb8c4312d2315c285844f1ec60f7400d83ed0a2614ec35284d5095a03045e94a5187762bfc1fb8c4307f230ec52f8a5d14a2316c5408c530a16113c35484d51eda0f72540c3f918760fdc6218f37172625a462b8a5f14ba36a424d842321de1cac39885d70bc610d439b8d7d184e0f741ef84c10a62006c00e868115022a142048f0308d20faa542cef10836307c7678b509503297c52e84070d1e0fac11d8469183e30b47b58e41096e2f4a528ca5f14ba17bc5288a8118a529462278a5121e92a0620c8f37172625a462b8a5f14ba36a4877872b086a35741ee83df003600741f58f0908d23dac25b8ae087770fe461d83f718863cdc5c9896918ae297c52e807f21c2448440a8c53086a1154223849b0846175c53e8c591d823dac34b85a3048a08f460f8c2d184e178c25f8c5b0fca3c246ae84b707762f4a53ec3f7188625a462b857520fa14ec62d85130a2a41fc20c85cf0b960fa45a8824d0d82118402d809921661392532c0371fdd2946298852b1cc21dba513cddb15fd25a65288c3b189625a453287ff1d32006c74e8a2694f702540574a778a263afa535c275059d29966258a4314ca15a45138c4a94cb312c5288c3b07ee310c20b8a5f14ba1ffc529c3cf003600947704a5187f2312a3c0c7811fcd2926259808307a243b2519ca331725291e12288ca94870fe461d4a3d874e309a51ac737205528ce62583f9123920a63a78737105128ae7dd8ef0944f0fdc62187ff1d32006c03687c907c1141e2ae85dd03890f5628384a71d561b2c23383d51ba5287e3ff801b1ec528760b885009437006c1ef4a19895e12c4207841d0d9617bc81485a10b961a8c7ce4a158bd2108c3e88e131bce2a02508cc4b04ea31642f490710846147c7d3881516a2012461d49a7848a2696355902892df02ac024496987ee310a48ecf371875239e09f909c919305647c948b59c121ccc398880d1afa39fc2c440f38292031c07989a48e031c046dd48b3919222cc46d833b11b922ce1a2833f11cd228645089d70dd627ea450c6f30dce276a42cc56b0a39212e2f28cce8ee30f3c7ea466d8d5240a2217c41d1c2103f621780fd01a118860268fb685cb142c86342d980d2106c1f642ad85ca0b640fc82ac8c27114c077458b883a3892156c2ad0552013412181c8855f020415682af07a2429a1f9c5691fa90eee05e908c85c70b9416c896f05c608dc0fc42e3855a0aa429a81ce848f0b9416c82ad0c4107c63b882828187030c0f88e0a81f70c8445e409f85560abc09780fb013e10346f941f1818609d405a81f1048e01fc15682af05c600cc03483f285c7091c1e883f283e3012c04680c3048e0b8c1fc82e705b2045c172827503e2294450e81e921c50b8e123807f018609d417282d9055a0aa4026858b0cda37cc05a809f0c2609d417182d907760aac157824301220124532812f150e28d41d38ab68cdb030c2c582470cda090c13a82e305b20eec04880b500922a1c1d388588cdb013415680c304ea0b9416c86218552184a2c5c04d018609d417282d9055a0aa43104247818609d417282d9055a0aa402782470b16188611f861383f207222c5c4a3018609d42c5884b05b20b940f880c305ce0b641238613022e09d4251866d03d218840868091110d212e06186bd00d20fdc52946bd84ea02d2336c0690169184e0a2866c8b17162c0618275048e128c87d8a5d028a02d403482e705b2045c0618613021a18861fb8a1e8c270b64172827503e23e6a2c5c0c314ba08342518275016a01a41fb8a6a848f2a4406183a7109609d417182d90776013c25180b5013e22cc1138613048e024433680c3044e17a41d382d9055a0b9c15582a9022e108c3e887d71bce1e2c83a81e7039e147c2c590711142043450c46138c42184c15582a921f6258435e84d112e122ce1d386210c260aac1548a7d041e22cc048896112d21af41908a37148d22ce15582af025e2adc52348af9f5228e2425ca7b018609d417182d907762a4406183a71096210452e484b8186083c420827505ca0b640f881e9127a024445f4841809e090c4b7466d88ae3ab22bfc3411fe905fe7868ff481872a14061884102fe2852251c07f079e013c6f943fb88ae44820bfd11307f61cdc2bf817f0cda016c2518d708cdb05fc508857f0cda0fec310861305b20b9c4578139027e045c35e805b0e6e) (q (ReplayFast.packedGroup 6 0x2eec41d8ce0930f008c0268035003614d44c383f90ffe40761fb8cd6930f1a044c3901187f233aa4c3c7c707f21dd467846738036007c2348433080e0faa2c9c4af210d11764c2898b0dce261a011c673004600742c99011082a3f0c7b984c90a5a18f422e8e610ca61232808c41b0a6a36e2339c04d015d117632c867308b9401e3f083e094bb29746d44ff9847e43ea50ec4b3083e28721b3c3671b6d1be637c8ef89feb0eec11b8d2a9de73bcc275411d8ac204721c0c381075d3fbe88f85a68e0318dc3804fe3894e13627e5cf2507e118e631c8ef89e7f3cfc05441e18cae078417a4fbd8b9607842e84ec38a6a16826f1d0b309d520a64148422935303e47a649758a7e10124a1c9751d850f4e2b4842120320f4c7308d7a8e13086c5ec444d8d6a42dc2268de28ddf27cc4fa86ef13a916f62de87088a7310d44a14445935214e422286a09f77196432b83e89f6f27ec4fe86ef13b53ec62f88fd89f5339842258e311de13e6616f82db030125d67cc89770dc225d27ccc6e90dca264a761c99712f21bbc4ca483d8d6a378a079c05308b603ca3f0cf991be5160e2008582823b047414146c58c820b22301c04b02723e9c05a4279827e08e487d41eb83ae09e40f54463907a1f84362860308c51f1621b83c7097e1f943f487130f76156c7618e7a8b83384c3e285c109813e9e11e80929f4b1dec6334825896604c2000c55d043e09644128007000235d47c44f79844607a47bc4f9b9002410222ec42d210d1136207845d08992a7640a8a9d22413e36036854f07d93e066bd84ab09523dac75041f183e2309a7bcc5dd213d39462b0821d1ca11c1e1db87069eeb1a348354ef9862636ea6fec3bf21860e240994a4f86e236ba267c4cf0a1918ee1b38a4e861b18ec1864103820640926acce7f1b8a168a540cf0b0a6a3b547dd84d321d1251e21a8a809287147c3e048038aba1f323bac49b20d51c6e2848dfc823745143a1401980f208640c8871b00321c5439c8775012e046c7fa47f793ca2a344f445299df23564767450f8a1e200c3fb852885530aac15489430682251a7b9c0c3158504763c287731d3d00663b981910ef6006408e8ff49bff14c46ff490d921624344844f6d8966457a6f1d12f216d364e1ef853e99db0e3c1964c37989e454c597491999da364c61b44118e0617f2206c411081a00ca215c0fd01a210ac246481b9bc614322f6c81b0bd923b60fe8c6691a723b448c834311a53d6e04a80b49eb3012405a4f4f895a13527a6c38d02f9367e03684191b3d2436376890c9e8734440458d409097332c4258cc29d8b194c32a8704860b075c1824db98afa458466b4c2f8caa0e3c762462b8c5605e232dc6e112ad18ae617812e860b0c143158db90cb53ce628487049e6b0e24197490591622414271890e9e5f071c0fb4efb8ae21052775c9130fde1d7c0c34ee18d0a3f5a76cc3e907d6144c0f186290f9212dc2b88e749da3016c8494eb38e8220ca756ced11e3d3aae7d3900e9d3b15a40a084ad047a17c46f68f870b4539fe33b86d494a7105c3ff8a5300da0c0474c4e4d878e0a926c3c437200d09766c3825c9af702042108d7a9c831aa426e4e35807601d2714c3bb03d232ba6c9c52519d5210e1908d69032236c47fa46238c1a364a28dc6230c3a12e2018c031033e188c30e851b21491f760b2815918191e3e3c890d085f30be43ee83390f1e434240dc81b108538966678e2198260c8464a4e11834e0eea3cfc1450f3d1da67d8876914a937fe1e78f991e71163e34e858f0d5e38826f9c569083a3bc26e9d0111451373e41787c29b6736d47f94d659df6356c8204cd18966373a404c80920f9317610c8e9098b709b40e0479f848a4372348c66b0d221e7c1934c599a9241bc67d430985520c2417a49af8dd627f21a5c9af067e0d2c47749af91b60d0c4724927936e26bc271892693470d2c1a189a2950b043406e49ad86760d241a289ac93bf27944ef8a8513c5315e1e7852b1de9314e51a8f1e989707a41dd4c438a4a0eea56cc15d15b1279636089e494cb1ba4532409f8106027a171c05505c530ee2f2904a94db17a453647bd8bd21ef2449c5e9112530b604191168e9b00e43a64c27841a42aa42cc52d10b11c061898700983f031c7ba4551896a15425e9c5f520c52e4e07c8fe296a3020c7a64a69882e3e0238dc07d0e350b0e53482c295ff103c7bc4af58cee1052577cdb31fe52b8e39b88c895c312cc0b8842e95b701e439b8713001e3c7a56cc67b021a3cd256bc55d22152b4620e8dfe90531f4441487ce90b3066c2a48858959f371c1374ac18b96371c7294aa788f2413254ec52f1d7d2a56726873c95230e6436b4a8d950a277c502ca85140927964f289df150a2a324f2c6e70dd61b8c4f24a058de22812542c6f30dd22a12546c6e70dc22782542c6ef1405299637089d88f83010c896808887b7010c3e083da94bb1cac39b8f1e948705946b88f5b0e710eee1dd8c4a8b8f171c0f083008f3b12dc3ce4a279b6a36a2079c0f321e128460a0823d21f525a63548e3484fb059424d84bf0fca1fbc6be87370ebe1f5404d818904fa108a48ec0bd1eb10eee4b48c5707761f443a78a2714222f4c252867b1726297448e4a11944e31641dd87d11c261cb45328aff150a28445214a8592d2315c0a0813f18a6) (ReplayFast.packedGroup 6 0x152c184c30903a1371e17487af1b8d2d765ae8b59041e330a8a9cd470bbe3522217c157049a10ba788c56d1b9936460ed8f3e930f116c7884941895a3bc22acc2331b2107760ee8558836f111c1ef40ff81fe129c20e8899130d03fe2b48d7301f315a404184ad027a383406384151af6307c0c080ff01f202b44a081b7038e3e1c202514f8ad217bc2e5514ba20218a276ec5ef1db9112e2258ed4a21f15b48874ad58ad62b528a1c5f505c517563e585d4a2833dac1ee4e418a16390280dc4210be215a480c901aa27f362c5e54b839706177c5c0513d8566037a897c0bd100144b63608fa2853f3ff414f44bd8d02384c25e51179a6e19ec60351158de20632847c5eb084530c62ad8c309f731b4c2e8415f8936057c211417f80fa06440bf47518ade3732265c569099635ea38bc0630ea21c5c200908e9bd701147dc4751817a01ec0c883210e2a1d446f54be398962f8a400c063100140b604a86bc9f3f08e40a290fa9d033a047cf41c58d1a40b40e25101883a4402887c4b1082926ae20f89aaa2170e6c7d1501589664052880c4b10ae2105287fc0f516fd43de2c1894722ad43d63bd8c768b071a342c18820a1db3efc5c4489985e60bb40bc8e068bab0574252889909d6156c2ea457f843215fa871cda307e5437656c8af082471d3c3b981229dbb15a476e50d19736046c5ed50cb8d523b1487a50c7993e33c46398cbb1c722fba85ec91d196e0eac64d50bb80fe129c20f8414a1573f1c26a50a78bca1a1485d8422a14b158410e8df4868f1f443ec8e130e8a1d7c26280df068e06326fac68d009e44841f084350a3e37d48ab479784f202d217fc2ff0f2e07aa32bc26b0cad427e09c909d818e307c5a8509b886a3efa418c83104ae22ba101c2550405395e0838e56a1272f0c08d8c069caf10d4076491d874e395a050cb3f123a2d22033c0670f5e02842e750279e4e26626bcc41d203235e420a4fab80f63eaa7f2c5f11fc910be2178ad09fcb08ec34f8fd89fab179414c43cf9f9e12e20dbc3cf036d070e1e781c29ddb0f3c7764fc3879e3f0a754c3cf1d51076e1e781da82070f3c0814f2f879e3cba6bdc3cf1af53c5e1e78f1687e70f3c1f941c7879e071a77ac3cf1de93f3e1e78fe49e630f3c7ea45bb879e16ea5a8c3cf16a129a61e78a689e0f0f3c7984d73879e35ca0dac3cf036910561e7841480670f3c019411d84460472771c4b3227a2092479cfcd1f0d230e10a8e9090032004771412784a6049a100c141019e3f3a0b4c8c311e61a646e684d6824f0c8425281691e0e1ce43a787730402049a752c49f00f63b8c2e087388403004c1004e879d4a3a1a3f6d0270fd93e061e78f808f3719fc19943ff87fe1e6a817c7e90e8e037a32bc657205d423611c88caa0eb0854782506f842a22b282fc6f50cdd41167aa8f3e885f103c2174385832208642b083851135406e1e78ec91f6202041358421158a35ec3f08fe50f5e3dac17782dd05d212d43874ff78bca108a2bfc5610322379c3b087730b1215fc0d84f0584b235d47484df38c2212e224ac497058e12524d1c3cf1e16090c76a8535134601fc02a85691be6070c8748a191d7e293c0cd81d083e309540f4820d03e1393e1e780c700a600ca2e4c56704aa393c7354399873217246cc4eff91ea060c4464427810612dc71942c78c86109a071c1471f9201fc25683cf018e012c5398131183e06047cc80f901fe3c1416380ea81bf038c00280de89e30f3c09e84ad018e3e1c60f8e0d00962d4426c8fa109e23e6477f818092ff3c4435a897e9f5f3ebc47141e3879e0e541f9835c83bb0f3c0ee81e300652bd61e78e5315ea0cb2387c17d1e7d16f62de870e9f67312c6584dd59896327a172c14b05c908a61148b1c9b5705440a7809106ed1bde1c783130dee0efa6a6c4d106e635321b5c36b2089295e0618a56961304fc40e488b85c20bb41e1480b9f2e202c4454b018ca6450a536cbe106423182449c6011602085458447bd8f7a32a45368d2a8f7b1ef4348c89319650dfe1bf86909aa70b7c82f43af9b560eba546c37f067a0eba542c039150911d60228d5285f7103c17d42e785ce11d2171c2e31f6507ae17f81ea950308ec85e42fd85fa37524d1c84115010d261a489a2940b0e7c54646eb8dd628127c6c505227d03b602580ec8df318d437c4e3d88323e323bbd01b0eed1d8e20c8e3c8e1b1c347fb40d58ec60352388c2190e211dfe254877e94d329d45345063812a444a6a9c22b1aa511d616f8474a09f087c8874fb380aa3eca546c9e5151928162eb8a04a09700e487b4e2b807638aa47bca3711ed37de1e48df68ff7103c3fd4d8186d2360281ac38b222940c68a78cf684e30e2c13882dd07851826661860917d532661d583ad19310ef616e83bca05733e4639825916d10f460d283ba879f0f3c1e88db88efb1df4260502982ca357a77dc74f0ee6452259dc32102450c3e8898b3a83e70c3c0f94dfb8c8e0b326eec65705da0bc432a8dfa8387107c04084b11df506de0db81c30065257e16f8ddc91df257c19c834711dd08b61dd822f045a2c4a812c44f07b938be7a08b3a812f018c0b280971e4e38ba526c535149a2c727f6d11f1fd937962e087d0930f114c6a88de51ebd1b463688fa290773ef43d785ca8047008c028804d0a6a147c4c38b2b1a3a))) (q (q (ReplayFast.packedGroup 6 0x9ac2e8883f166613ee27d904c9497118427247c781621f1c38785f1149610642b49019018600945994a4b95d2016c79b8a5115e100963ff801b004a401a50cc68902bd24a620c85690be2406411d8fe51d923dac2958531088e19cc6c9470f8e1e0114686470f866224a405b804107f21c3a506c23b20c91c3e061804519ae17c421080810ad23bc438784990b3e1a048354929808a444c591492780b640a248fc0451a0923263ad87590e9e1cdc80548538bae108a41dc6110b4a3f3c265482f9aaa38f4237916e90033e64861471785662372269c5ef0ad239d420c86110b3e1a5c265ca0d097210b46cf44c99cf6395474644c38936361a1e9c49b1c86108a198c04516450b3e21a913c81ff15a420e8a19082903e67e78dae812f169c7e68fb480cf10b425c4045808a019c1f390e11b7101161fb8097008a3c3c07c8b1907ce292a07cc0970be215a416780f907ee025c0228f730be2019c7638c210a5a14cc34e83d316ed03e604b85f10ad203e420e9019012a01147b980670a0a3b1c78b80ff029a3b9a07cc06307ee330c04b80451e1e019c19880f90986337c6378ba50436326a261c06307ee010c535433187ee354c39c872d0e9e3fcc5f58ead19bd011604b85f10ad20114167c44300cd0116022806683bf17c41358171083a12cc7d1883521bd01161fb8b2b008a020c2b484ad1af63cc41fb81df16ee0b3c3958e08859f018c1fb87371e3e3492164c4ad07c20f7400f84d31f0d01161fb804517fd03ee03184c2808b019c07d8045203615a47988081012e17c41fb8f7307ce077c41d83f705921cac5718b76859340cc0448041186901162b480fb1e620204253841d07ee330c04b85f1008a077c0a68721109e214c14482931f46215c3ca833910a9011603d83c915fa2bac5838ae7008a02f41908191042a1c5a07dd01b07ce025c7b983f71986077c07d82cf059236e2167cb4f16ea2d6402090231ad103ee1fb80fb1aa23122164c5f104d610847d18d7b010215a43878edd0b3e2bd4264839b07c6006c0e040fb900220bc0028ed6812f0fdc2b480fb059e01fc7858243009a019c85688cb1e62330c15682c914762f845fe84cb012e2d1a164c0fb059e0ab4033804d0486232c33683c107ee42f47e4856900fe3cc485688c91986196417982e105da182c30a8655157e05f4164833102ba249c48f833f1251232607d82cf1e16019c0268243119619b41e083f7217a330c7e4856900fe3cc485688c916ba132e6bd907b09952d765ba817b16ba057448f48c987ee2324653912f1739232604a817b07ee23240ac873d123e1d741078eca859f0b3c80d40fb80ce03ec2568d7b01691c8616686470d5e136a07dc3f719520eec167901b07ce03ec199ca47009e36e207dc3f7059e406c05a8d7b0956330c19981e90e42051c0fa8bff01f6321276dc20d024d3b2e70b8c8a9d5b35a46374e81848a42da29cc59f0a7213526f9c6b5221a14e42cf4d618436318206ac1e91ac2436406a873a9af344046bc40d581aa01d26e3c42102ae028c89684ea80cf0fdc0338d1c9aa3010478d4c9b807e3ab2033d1631e6e019a535d0291a4920ee7658569083a406441d86cf1aa23daa033d16300ce018c53583f70792371c64d8f0f1be62eec1dd8bff017a3b6c6424df3a2c629ac0338dc719363c3c78b806307ee37cc52e8d249be72e445dc80412051371e53591631ee6019c03183f719522b1c5dd8b2b00fe08f4764810d0fc23cac6924d5380c60fdc78f88c917f9326e1fb8ca889870564743406794d615a42ba83f707ce019c8b18f7319522ddc2f88f0f1af61c3c1dd84990b3e010434080870e6235f4261843507b91c3e2f8842104d615a480c8ac501021f841548dc70f5e0bbc16e870e94d740b4535478f8f1e06aa567c3ad050a3d240c44a6b8aea29ac03343099aa636fc184461183b21842506c4b9006210c401946118a3612e4308853e9347032406384b8929b020c06380328eef2b3c2e746278b3e152e7e78df30d71019e0338a0c8553020c7b8841480cf019c1fb8d2a80cf152c4d1916d00cd027e6258c9a80cf406c3cf8d7b00963a042b4842107ee0f9c0fa916122c63b2c15485ef203220ec36580670272027a033c3e7084215a441d8d7b0cf214ac02584b90c4e03243bb806708190aa6661856908420f0485e893d0b3216746e3894d055235ec2b48421010240648b9883b0fc2394a740c3e722ce36e26b6c05101e245a474049a3a2da152c80d916322e2268c1fb8cc3077632a46428bbb03d200ec02e8191056604346b6409f813e3dc28b9d0570b3e18fc7e786b89347090c4d15171a2c6013c1228b0913461c861fb83c9077632a46428bbb17fe07a4022805d00fa064408680bd0e4238d28b7c031006610c4068516d87ee02ac595516b841e088460e5161989632a28afcc6f041e327280dc3f716553ad66bd81c30b25293e6a890868a97082c1fb83e70a96458c5068f730156406c596454b8a960fdc65483f7077608346424a0d87ee2dda2a5d163016a082c1fb854b1a56268e87d84210102015442085351daa15a475a8ec31de243a421485ef1f9e1ae452788e70396074425c819913460b840fc454b841610840408055161a283c5968a0d160e14d476a85691d6a3bc410785a50852330c7e782c30c52354c6df819b0a3a) (ReplayFast.packedGroup 6 0x29f465d8c9f1c7231ca3b2c07f1e1210641f985690be208f47d890190cda396c2a48ac08b331ac42d244f78cfe0cba018c031077506a603482cf00fe3c2420c85690096147441d403180620b3c0d4807f008a13dc02780c30b3113de1fc8cd689eb0b3c12284f520ce02d227ac56900fe107420a84af0be23b2480c8dfe80630b3c0d4803109ea02d41678031035215a403f841d082a12bc8808245018601a413d8a8b0a9218a435885a30b7e20fc27b8d5489eb15a403f841d082a12bc8808245018617c47d890190d6218a41f4c5490b9613d41f44641821a189e02d8f2a835306a416780310f3e0114313804f161218de6888bf515b22eca313cdb903530b3c01880c30a9606a40ce80b4841b04345e1419d80d2013c584807f1e121e7c0ce41a9859e00c44d3850d134e030c2a5807f1e1215a40fa83f91baa327c0d48611027e23020d4c245127e08342d2894f035225148668949075a31e22a5c07f1e1210644d382450ad217c47f28ec91f62406456086b10a9214fc3148429224100c616780c30a9601fc01880450c4e36e22cccab5200d03fe2b4807f083a105488085f1047a406407f454b8a9602d402280311a1a0114018854b197e1664167823d008a05ec31b821518f918de2f88b711a2240dc5fa805b10b63a922ccc2cf047a3b247d88045006232fc2de86810a3e166463e8215115a2eca2ccc7651afa3f5c688454b8a96166401882cf018601fc0228627956a1f8440a4599859e00c40228599197e02ac6518bf518fa38e468845998a96011401882cf0842030c2b48815156a0aa22a5c0311b71132e2f7863681ff03fc32041bd9e12067620c882e806306f4833803082071bf413d84190a9e16fc8224031859e152c0ce8627006220542cc815121f500c6167807f1e120674034804f0996106433c85691f7a00c48b781032099189e79b854a89971064265454b859e01fc78484190c4e152c54585bf107e13dc826409f878207d4048863f18962f8c04f8cb718c60eac55b463f878242f445f454b8c4e17bc56282cf0bae01fc784819d03ea10642b486110a1a152c2d280911182312c7148fb3013e286465b4627958a0b3c03f8f09033a030c2b4863f00fe3c243088627011e3f3231fc6fd0386280431b863f0c8316846de868e8c7f0f040fa863f18962f8c04f8cb718c60eac0488ab68c7f0fe404883c1117a22fc64c8e248c6f0b3c03f84190ad21b2c8a785491af21a8c2cf86371e71189e034807f1e1210642b4861109a6189a0cecac5016a0b3c0ce8419018615a413d82a9102916f6025813901250676562819d03ea17bc167807f1e1212cc1fc85bc8a3b01a420c851c8b7b14341e08dd5217a252228ec4b70966268c025840d0a320fb20decac501690676061863f083215a480c82cf00fe3c2425980c3033a1684347863d0d0221b483f83f90b79067620c856920320b3c03f8f09158a030c3da819d037a14742a4886d0c8a190c72483f901223754426803b16d231cc64f8ba900b6035228ec4191c7a1dda0cec7b5059e10642b4901900fe3c2456280c30b3e067443686a30c8207d404888c507f233ec2f58c9e833b10642a4851d033a1dda3dac2cf00fe3c242598ac5018615a40488aed0b3a1ed4351850d03ea0fe457147b58832406425b86b910da20442a4851d0f6a173c01780a3025d2bb6167807f1e12024420c856920322b14061859f037a0fe483f886d0c8a190c65d8c9f1c9207a45d482b311752b8e6ea88c0958b0b3c03f8f09018610642b485f1203208f43478fcf0b4218f435c80ff01561a041fc85bd14d712e421491210c2116f62b4901901860aa443685130b9e09345b4805b01321ce47098cf11fae33aa167c2cf008a16f46824a4390da3c2231fc4190ad2406404182a91de2167c1f083dd003618fc1f6854910d91c3e5718ef08c9333743878cde8b7b0b3c5958649016e3dcc2de4649859e2cac52180b6857f0afc330864894870b3c05785f1083209ac7d186c100d207040ab8d1d1bb61cac3e5904d0ffe1184692870f893613a2198c16513310b3e167870f06610b3e20c870f059e030c1fc8fbb163a40947b1844f0a6214ac00e86731de91c3e38782cf018601146dc8d8b156a2ecc22790e307ba3444298852b1cc235ec5218b708ec712a4255876317dd24a625484ab0ec62da23e3c4190ad210541f984ab09521f1a387c2cf0e1e02da3e3ccf10ec73dac812470f818616f688984190ad217c480c8081158a09ac6bd8549107e12a477a8e5b1dd21d8c31b85a30526142c2de42cf859e0eea27dc5f1083229aa167caed0f8e13ec38780c3169e02541fc80b108323eec020856919d63cdc4948bc3198a44ec6b2903f0566323460387330e5e064415487670e8e0b3c0d54b4f95da1f1c27d870f0832030c2b483f916f6020413d907f19d63bc45718b478182301a576c7c720c61c3c27d80b70be210645bd8d3714d709ac6bd883f09f23e8a167c073059e0f7227dc0af0f8e1c3c27d8041016e126c5768a6a95eb126c5358ae79e961fca27dc70f0f8e02dc20c826b0be23e8c41f815709f6010404387310eba359c5e28f3714a30fe467847c78e1e106406185690f8e020413d8a5107f241fc58e8ef11e6e2bc45718ad915f12b8e15484b71da529ae2f8826b1b8e20fa528c70f0f8e02dc20c85690be2)) (q (ReplayFast.packedGroup 6 0x4021cbc04320d501160228cc2869b007401681cc85ab10d424842c5885a10a4248426981fa00ca0efc8ff11fa1b8447d40978832025c30341bf8dde06fc4fc86f313b106fe37886ed13ad06ee37189da833f0fe467d415391de236c472833d11b904164aa865b12a503fe6b08b0c81d305bc62d40e79f6e29944fc86e513ad02b620c827b1bb9025e1cd83970ba1019e05b84190ad217c480c8f73006208dc42c80eb00ce054c0aa8083018e014474480ad01d2039c16282bd10da3c9479785a7012e06ec16a8e590c521a5c40f850d0921035670a8730815b019c0aa8153015a0354057808300623dcc20c85690be240640288237018e03ac0d481c900523a24787826b03be20fc7d1829d02ae3cf436083111ada10d407f41039bb635fc75d40ff8062355423080ff16322b9c32440ff8a3e0f6c52640ad8062019c0a9808302aa01440638e8901d610642b485f120323dcc11b882b012e3cf4057406781d602b403340eb8be2106413480af221620fa056c0ad006208dc2f880ff0b4e14cc0df8db701d503fe3628dc103de03ae14e80c584d602ba033c0ad01aa330c7b98031046e17c420c81a1015e09ac033883f1f4620d445980c502060efa062c2df077205f4729819f026902b620c85690be240647b980c505d20b6c13480af107e3cf405640c58062035466184190ad217c480c8f73046e2164062834d01d603fc15e8a011e4a071c2098855109e0cec42b8d810dea102c7de810481d700c402882371ee610642b485f12032031407583899c7a044a1a6c031046e3dcc20c85690be24064062819d015a02ba1a5c449210d0d2645089ff13e61ba44ea43338be209a47d186cd1b590c1648586e7121d099647488cf067623d2062c051004e00bc062900903920af417a82651ced041617a8f2508de044c08242cf88d6140a0dec12d12c20d244da833f138106ee0638237105644c404b41b393ca1fdc4ef86eb0dda279a0d4c1ef1e4a06d20cfc5690be2406411b801f005e032c06781c903a2421c0f7900904ca1b420cec8f30b4d049e2f88269024d04b61cf89ad12c1035606a80ae824f3e8c1c7829c82030b547928d5481ff031c04182c5057a21b460f8f871e4a071c2d340d581aa054c05680ff00cf00c42f8841904d63e8c41a883f0736365c11b82751ee6068438f86cf069a05d4279829d208e1bdc61785571d5e019c0808cce81ff035407f41038dbe09d445982970dea1bdc080c34b11a6235445c8305118d03fe135883f0be210647d1839b02fa040482640ad84d620fc2f884191f460e6c0188d97046e02042b490191ee602b43679045149e20aa056c051073608dc0be8ea9015a06ec0d985a720be0a7206ac0311b2e10642b485f120323dcc135883f1e7a08dc0f7829d1f4605ac617817103963c3c528901115ea2932033c155121901161fc8cba80630114018891e808b0b3c022807f1e1212ac2b48c2d00ce1e7c122814b0d6a44ac068c08d066a027e04682db071236841be408d86f60de41838da080cf0b3c0228067016a00c466182cf008a019c8b081f50ad230b403f8f090f3602346128c1d17a245ac19080ff1275023616780450062330c033916103ea0234336809f22d6035204fd0bd078224f2046c2cf00fe15a40228c2d00d2023471e907f209a067c07e808f0065023602282cf028e00c4033916103ea114c720863e80cf3dcc3b24045808a02d4167809f00d2019c25184f50339019e16780311586027c093824500fe3c2420c808d0c220c5c7e780672099023613d8069059e09143cf807f1e1210642b491010dfa12bc54583350a92146431486b10b4a1a3c322810306f60b7c04680d10065049e02280b5013e0b3c09f8031158601fc78482450ad209ec83f82d910da1ac42d2868f0c8a16fc1bd812d107d03fe04888bc813f027c1dd40d5842a318204fc09f008a02d204fc0ff008a027c79b8069059e128c018916103ea035426581510c7d035603482cf009e01fc0de409f80d203543ff809e81ab00c40228ac301fe330c8b081f502a20354265863e813f03fc167804b008a01fc784879b00d206a4269809e81ff011405a82cf00fe3c2425a84b70062330c022806904f603fc2518a7c81ff12cc8b0851d01ab00ec69280d5193a31bc8af8ba5074e0644159810d031a3f440d540d5807634746428bbb1226064410a82b30fd901161678f73047a3b247d8863d0be201fc78484190ad201142a583e91af101161678f7300fe106411e8fb11f9e3b2478480ff14d60b3c7b980ff006202ac11e8ec91f6218f420c85690be2406403f8f09093212d443685490b9e172c360804500b609347b9807f1a4a026439e87f51db211840b284ee808b2ddc018c3bb0ec60b3c0188333008a0b3c01887630f6a01fc1f987c701aa32fc6888bf516e2328c110812718f903560228763059e00c43e387b5028212b401d81f5197e2dc4651805b03d213c463e8bb30e420acc42f80d48f8f0b3c01880450ec6030c55a8f811b711ed603f83f31d3a08f47e486368ec70eec16780310ec615a412288cb009e1e7c616807f07e60fe43bbcba919e22b645f747638ad2106416780c300621d943bb807f1e1230b46ee84a909560fe43e389290ec629f465d8c9f1db631ca3bbc2cf00fe3c242b48031185a09ec0618765095212ac1fc87c70ec6) (ReplayFast.packedGroup 6 0x132e0c1843b0042177c1fc8483963e328411e8fc9175a0434055862716d9060e21d86df00421434269818307f20c9a1d1c3c1217a2752193c6df064e2c2c65086c313ee11346ac824521790c9e36f83270d8603de4fb844d0db61ff46f886d51b8a0eac1d1839b1386199c0df80f712610c9e0558b1e83070fe426540f782ba060c19383f7114e1e8424184890fc627bc07b89ea89971b7c26586c30951134e21d802107f2134a276c0ab1671134e26985df163e02ac65044d38bbe0fe4265cb6d163e05946b8873d0eba26646b38cbd0f3e2eb225ac4230803106c03486c3080110ee25a843a88031f3c20085b70f9609342a2883f09da0fc225ac3f9096912e65778330896b177c23944a993ee37c46e28493869606fa238cdc505b603247c7859e885b09d412a84710d8e278c1de84a8842301dc2f086c30dbe008412a8211092610b424684a504822f42255c255085912a613a82551c962682249c5e10b91100620d80690bbe1b0c3eb87cf0b6e205c3e585451cd60fc42008a4a891f151416c448d9ab22642239c02119f111c64d08df1133510b62b3842d184d11364fb8df113a9112624d87c488630084696442d8ef216d2214c68920d50ea682090b3224d0dfe1bf83a91951104e4c68991081b1b844c7440b9daa3b0c3388eae87d32344475833f11c10efe4c686e912e509de4ce827712a10ea62f08d2c86bf04c4099835f07e50dfe2f585df19690d3627b8a01010610521a5c6db0daa0b6c3068dba8667142455e426d884209b47dc42fd84f63c4a173c07d1bd50b1e28590ca840312a410042b58c620ad2162c33d06fd066619b8892824b04940cc41bb8de206ea15ec4170e350ab632c82c684df105c17341e38f2a078a123c0831c9d07e631982fc819b12bc06641c98a5a2b520d4c0831db100960128a52833f3dcc2c7419982921132095c27b0a45049e03c880281f3086442140cd819a11ca018c60f0c3a1ae2010c021005600c2075c4d10a19039e19a83790a7a053a072c81f01cd03261d483b88167195433c8629085a10a4249402b81ea36e2010cf73005600840188859083215a406480b31b3a396a059c031004200ac2b480b321d202da059c031019221642998e61016500ae0108031083215a42f88ec7203200aa064c2ed083215a4178827b203240842f8826e805700c42998859083215a46108f730d3a396c73090871b9a00ac77740b182ca44ca056c0ad16ce05645f640ad82ca05745a2406782e23b8a011c9f307d227d2010c0310042090442c85690046019c05885a51ee61ac434f80c9015a11c42578d9f1cea07e41a640c98ad200c412085a50d3e1ac47b9885905c218a425780b28163019c011803101ca3dcc05840ad815a18a2058c0c90161039601882ad016a032613d8eb480cf008c0188f7300ce10642b485f1203201fc78491010b263b1a033c02309f602ba011c031004209044d2850d004500b620c8e3d1f7601aa011c067005a008c0188021048215a4064807f1e161e7c05a8f0906da43a47ec85350a661c0416c904d0b7e10b441f845f1352125a064c0b700cf008c01880210482269420c85690be23f94676828d0ba1008e0188021048226942868067005a00c40108241134a15a401185a50d621a7c06480e50165008e0338031004209044d2802d004614d406240b38ad239d46bd80b2805b00c4010824110b215a40418f09015a12d425b8f7310da421c2cc402380ce00c40108241134a15a401185a50d621a7c064802d1e12039625c842d1b3e0b146c781cb06e23c2c05b402d803a00b444181cd1b7e19ba011c03100ce008412089a508323eec075869f0046091c8438da31e1210b421480e5091903ae033802101d61e7c05b40eb8062008412089a501d63c2403380b500d2413421680fd0972071c33f837681d700740168fed10f1019e0188021048226942868031004209044d28f0f018a00c47b984190ad217c480c8ec700423f94843806700fe3c24214842d18421e7c12089a501ca10642f883490cde0bac0938315058903966d38319091d019e01880210482269478780c501ca00c47b984190ad217c480c8ec700423f9484388751e1210c420c85690be240647b9803101d606a403340e5806217c476380210482269488f80668193207c33281ca818b067c69740bb8726181a04bc9f713ea1b944ea406b9e4a3e4417a4067818a41a2010c03101f214cc033807f1e12090c7858859083201ac15680b500d209ec75a83bf02a21e6c01085ef0b2e370c05d80e50a1a06f404b80e7199d02ee2e180bb1ca5025e3b5911f1b760fcc70e4021806209ec75a806900fe3c240268243083215a42d180971f9e268c1a58e89081a071c010406b806203e429980671e1601fc42c84190ad217c46108f7320323f3c1df86291b7a0544064806b057a071c1998f2480d700c403f804d0a6610646108fcf1ee621642b485f1203218a40648e891e1210a412180f100d606d4093811280d710642b485f120320134121802900d60724804828b0d9a3e8a07cc06700fe3c24018804d04863c2c20c856921d23b1c2d08fcf0bde03e47578daf03a206646c787eb0ad216840188ec7016a0544095883f0b7e0b62072c0e5038d0fce00f86fe87d31b844fb43bf8106290a07cc59b01f2072a1dcc9bf13660d044f041019c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x846ac86c304ee330c1d583c700e2010c0b0818304ba05bc3d3812992f2235c7ee84d10252259c4cb834112d904ae229812a84bb1e9c49241839ab2060c4ed890f126604a431d89c5067e26ea0b0ccc30dbe00846ac808b0d860eac0ab816702c2383412e8261122e12344f184d10b46280c2b683431e6a271a130c0770d861e9c46b808909a21cac2d189970ab61bb4389899509c211fc4c1425d82ae00846ac8095198609d40c189db043637444548297051a255c4cf883f03ae0c0c555825c81ab008413b8cc3055a022c1d58261041608dc25c80d515ee2bf45838d691b62457206ac04301aa022225cc15702ba1a4c5f9426184ee008466182ad0d860eac36f8d590972130c57b84a502ba13ac22487f320a21d3c47f897904c213441a189e889871b7c361827719860eac1e3802100ee2ffc6ac815d07b611242ad90510b46134447f44b980423564661818313b64144499815d0e122bda201c0f7025e07cc13b8b2b0806330a224cd59124a22dc26885a3126e37bc1a1892a887702c40bd83311be224b2201c4b916ed0cc6058817b12650ab61d58b2f1fe61cc43ae8189031a055c0ae810d180638345df42779ee61ad411d84430b1a15b413b879f09a642bc846814b05e60bb404680ab003e060435f833484ef09dc36182ad066104965078af7024a0b4c57542ad9ee61634221856d0ad609dc04582ad0ab60f1c5958bff00ee0f6a156d10d055a37348268aac87b712940ae8ef2866309dc2c6851f16562ddc0b280431b9e021c1ed872b086a1cdc886809b04b22f6213bc4430ad615b411d8f7300422b345978125177e37348868823180507ce07b8ce0825f03dc36f80210a1a04bc66183ab03e609dc1d183c110de100c344913513b21fbc6e2875f13b6228436186350d723f3c1988b7908360fd468444039a421784652427783e603dc0978cc307561b7c286802104ee08f46ac84031a421b0c4ed80ab16e605944008932880708f436f80211ab20f1c66183ab093644d43f284030d86113444089db0e2616b4146899e880700841cbc20f01562de213bc1f301ee04bc6618d1d04ee0f1c3448357a2aa321213bc0211a422cbc24d8689072d07ce07b812f19860eac36f850d0042339413b86c3089a07cc10780ab16c9083e0b29027106504be36f850d01ee00841078277025e1b0c1ab879f048a35644fb88810bc232942248b9c86af03dc36f850d041e008413b812f0d860d5c22683ad194a2c341dc8c6086af1b7c286812f0d8617846528b0d00860d5c105808918c239343954357961a126c01084c3173a3af43f984e509d611840ab815d17c204ec8698904825f00846908cad09360eb42018b2f072e361c7f98681177e1cc43ae864f1c2e3b7c6018157020e04ec0638ddf1dfe04bc1ab868e8807126c0108acd0f3e09145df891309921f9428f8d5d0b4e168433d86b1180604fc3fd8f4511e909de36f8c9d19ca17841d686c30899083e36f850d01ee008411d820f037e1b0c6908ce504ee2cbc3cf843a84ef126c36180431212376c6c3906b0e622efc372875d027606240ae8c02837f1b7c22689f7073e371436381bf1fde0a72107c23b0dbe03dc010820f04ee1e7c6ac843b01561b0c20184ef09963202277c16516b1132e24d84eb0fe6384c4898b9888071b7c28686c31102100c5b98bb702ca09640868933133e2e4c45444038ace0f1c24d8e4d08061f943fa891309d6059459e443b9ee600846908acd177e126c48984c90fca0fd428f87371a1244dc4198469209a2de213bc20f01ee09dc5958c851a3a0ee672687c284ef008411d8d21165e126c0218ddb1b0e41ac3988bbf0d021bc43ae868f0312055c0ae8ddf1805083e11d86df0a1a03dc0108ce50d8607cc3cf8d59174a0b4c487813f17d507ce0108cdd0dbe14346378b1900ee126c67286c30dbe159c01b8ddb20d61cac3788713110a37c443841839ab2262a07bc6df0042030c0c182750bd610ec1d683f703e61b0c07b850d0d7a083c1e0842d13c61ff4363903d107e24bc483815d17ad083e74084d31cfe0b8417683c313c507ce0c183f7075a10ec2f5827501861b7c01084cb03e609c426983c108461f5c3ec878b0ebe083c660897b096a2fe2107c3f704e201fc20d820f095a05042a884151eba3c0a107c3ad0bd6083c7e4820b0486312c143420f883601a42f5827712f62f741078ace84ef0ee45d0427184f62ae20f9c183075a10ec2f582750dbe0084286887310ee0e8c4ea879f048a257c4c284ef08461f4470984f511ce07cc138827689eb3d34498815d1816244c5c644ef99de126c6f2908e89971af40c144b5828223e2241ce7f0daa19e420a443b9c16060a1dccad917cd060e1fc8182864f0eac1dc40f78dbe03da0c1c4cb030610ec06186df0042120c36184b5161629fc05a832709a60f0485e89e30ffa40f4497890702ba2f7a269ce81029609147e3883c896b008421d81830906132c269808b015612d458b44d3804210ec0c184830d86132c06186df09a608f47e48d5909ea13dc1d584ef02ae436c05644f796be2e7c0b2810d126a22ac7cc90ce89eb08f4740908d0b1a052c41e84090ada15ac00d82ad07ee37341f58a9689a71b0c36f8ae502ca134c58783ab089a13bc6f884f3a07a24ba277c9351002278a269c4431606156c12c90951e31) (q (ReplayFast.packedGroup 6 0x28447e480d4834b1b7c07a881f1b921be41dd91251362069c0d289d30b3a25c2138c6810bbe1b7c66683ab1a7a3f5c3f7873504e20ab4205845d0776085464942ad86921b7c1b542718dbe03d440f8dc90df20eec89289b1207e069459c823d12e100762ef802115be030c36f850d089e0fdc68b90251ec619cc2958531003a3bd420d820f1705098636f82611be2124a130c5df0dbe06bc1308d3d04e209dc4fe86ed13f509de37186e713f109c631c8ef90a620d42130c1af0dbe126c34484c110f627f443f87e50dce1c4c4fc855b1df214c42cf425d8dbe12a2124c34b09160894455911f00e6256a112c48507b906ee36f81ba83fb2634206848c83f3108c3e8872d01123a140208f37172906fe36f82930377124c04b41998332180458a41af837626bc4ec40f78436324a058c575018601c41eb86df00420cdc11d8d59016203dc36181bf0a1a12ec35a84430b1a113c3478a030a6220f411289ed0c5e05240d9836706b226f44e3866b0d2a20e43c887ad03f210f44558425090227c207bc0b100e21b7c010823b1ab2030c1fb81fd0d6a110c2c680f70d1e4474298844f107a44340a5822503660ec41da828d015e09c47818f3f035e3d32112c65308fe3c0c2198211803e0f7a0fec0b100e21b7c010823b1ab2143411d89850dbe060c1da828d052e26744a881f300460da41ad89b91e76270c0d281fd184507ce77c8da70a62169a0c1c9f70dbe275404b83490dca03d46e4881f12a205864dc81a502be3152092c6df077e1232058c0c300e200842ef80b115be0494269913f1822208c59c40b18bbe01c401080b11f3e09e406acc1115b22f2a058c6df0a1a01c4010823b1ab2177c11d8b390dbe2b7c17180b10d021b8c37681bb0b4e27ec064c5311df102c669e83bb0936010483540718dbe008403880d50162058466f8d29194e17841d681f301920f0425a80211a522ff46648c8304aa0c840c141f38a1a346c1d189d50f3e09145dc8909027e0db415085a70a3e13220c1c9bf2172266a06ac0710dbe3dcc06a80b1047a3f240b08abf1772134c66483ab030612b40a086211bda1afc3908c4901563e641598dfd11b9060e0868bfd03e606140ac818283e71d6439b8f65030702ac5ba416187f2058204fc23d1f921ad4221858d215e052c046809f22b505860388cf0825f086c59d41259ee608ec0b040f78d6a008c32986b50476110c34790aa81ab01c436f80210a1a02c411e8d5901aa337c68d80f70b7a2ee421b810d024a04fc66483ab0d121f9a092c909060a2404244888c81ef0a845fe80f717721e7c6648689015613045ba8ff10fc903de746874b0491035611e80d50b7a0fe467a8ba70bbe043421189090fb204fc3af8a5f1991035611e83f919ea33a45f685df00f6127c43b85c10fa2238a058c02100e234946a083f9163600dc7d740718dbe008407b812f00e202c40648cc3078242f406a84ad02823c2c07f84f10e4204943618211184a1c5c5ce4125989e1c5c5df40ff828212b46f680b50d7e05bc0528b5081ab1b7c85e8cc30042035410580ff0d8608445f08a6d18c205746ec81230fe503fe6568c031c72322206ac6df004235647e480d50d86278c2f08be105a62e7206accad18062efc71b867a81931ad425084d30ca6060a058c1f300e204bc07b86df0042032436180b101aa330c1e090bd01fe08440928b0c84231b7c2f089e30db61ff473f8470824b330c10586df217a0f042568021024a084436d87fd1cfe371416d859f1f1e0dfc19342118dbe0f0447f813d09a2133c5ce81b3139a122c186827711490496010826081ff1b7c0108d5912f2278c2f080fe81ab1ad48868c45090a0494105824103060354488825c83071b7c17082ed0caa0f0c0d94125988a443436f848512221ad40108d5902c2222c0d940b181ee04bc03881f301921b0c36f8021024a02c41e090bd03062c3457b85e102ba113427989e2830703dc097807103e6032409280b10dbe42f410586c30042010c044872b0f9637645f085e1085a2f62058c6c3048202c406acb0d160e2bf42f084aa81631b0c06a856718c202c45ec412581921b0c36f80211ab204941e090bd06fe278a092c6c3216e156c09280d58d860f1c03b83db17c208445ec40c98dbe00846568acb159a2cbc1d680d5180612b40c18225041640cc12e873119860f043ae8189031a055c7068bbf04c20ab436d87fd1cfe371416d859f1f1e0dfc06442ad8dbe23fc6a684cf03662734186827781b226da130c9db1cfe371429c4225804235640b08cc3078208944bc4183804232b406a8c03075a2b3456586df0d82060c10590330e661cc43d4875d04ba330c1e08189031a055c2718e0d177e09841bf88f913a2353423f89e484c31b7c1e083a3037622844e7835308f603644e4425da21a3f1c6f94183875a1b7c0b08cc3078208944b888cd12e61344371897682c31ad48868143216e169c3bf86431e050356577864e8163193c252815d220a1d62038c12f01ee1b7c01081f304ee330c1d58071072e1b0c0558021047a356405881411bda1afc7cc90c311fd02c66618021016205ec224843a80e303dc09781f304ee330c1d58021055a100c04580d500e22cac105804301121cc43ae8189031a055c70686931c3501c609780f703e6100c06a802104ee330c1568b2b0dbe) (ReplayFast.packedGroup 6 0x53e25d83f70466053c5d48da90e561cbc3988d5d0e8e35f41288021084209ac5308157107e31b401f8077107e02a466c8be900b2087c05e8e0110a2231c0ff871484a300fc5f8810d017a3ffc82a80db0d020942181cecf16d10b8e8158d4a85af1694355827685a717742838257101e1e3451c42b78bba20c2157c4b30f010ab62b1872b21690a5e1fb8cd284fb0fdc68642778bfa00842fd426987ee3362130cb5f20022d12129c3f71a2d08a61f5881904d1060e20783331c6105862f18cf8816302d405b8161001232dc05883f71946060c06441618012327c00483f91951057e24d907302be1f942ae8ada82bf059424d90730fca1fbc39b87cb15b61d7c78f805f013613ac2af818900c23f841c382d6800737a414c815f0af6000a092c3f7194502c60048ca88063126c0b0400980123d6467b8f59024a0024058822904a609dc857803118f2316483840318bd2098421187d10d5a052c172850b0062126443b84dd0ef610d45ea874d172d09de0048f5904ee431a0b4c50b02d109de12985e904523d640928009028209dc1e0891d11f109de05a83f704e217a421187d90ebe3ddc13b8cb91c5a2e8a13bc4ad00fe106c20a88f70a2e0b62138c27b152d08a61298f59001217a421187d10e5a08a2130c4ad05c9094e0048f5919c109261fb8b0483fb15744054125801204947ac8cf681db3d4c076412580123d646758f59024a002405b80b103fa17a421187d1142a126c65d823f18e6084c435877a83fb02c409280090bd2108c3e881f5078a312c431886512b23ff42bc815e824b00246708d1d009202c45bb849b02ca321474b82530e72026a004c1fd00120494112c3f71a2907f605b804f1ec602dc027807f001202c409288152242190c21a8d3b1a9200d413e8b7e83f300dc49341bb87ee31f2004c125016e06ec0fc40038006002414f41f987ee205428f81f7a0e231f20e2cb711d5631f20ddc0b5016e03240dd80b4837f398c4a381c48377049405b85e903063cdc890904d014e04345e641a587ee2c8a0ccd04d1d2a20fa0c1c08100aa0f841ef8537006904960928d2a806b09ec157803482c342244104125816e01fc05881251e6e205489084551a5e2b0c5638bbb006a04343138b76806b106c034904d05b21dac23c847d0a2600d424a4125816e02c468290e100ba0f2468e849b024a321403e85610f9a284c3ab8cc31ff2239c0a28bff177605747514125a2c20eec890843508ae2eec0868e350e4e12fa07bc5c707e103ae24d900481b300dc83540b1996234fc69280b114a1032640a912105b2144c74d40b1816e34942f483f71a223cdc8908bc5021a029c82680b4814f11e423e88a6808340946c282d8806b3f3c23c87050cee02cc20a40318a163d4200ec021003a0dfc01a86c304b9007636f80210062371402080ab003a01c405386c306621e5c661820f16ed029e0108b79041e016c6618f2b0f3e04345df40418062007402084310d861ad466186af00421b7c6e280711ee62cac56383ab034a276c14980a718d21172053c53508963c02020c0350d86008436f80311b8a1a0400e8d1d110a0d5a01ac01d086100c60388021006208f42d385310dbe356401a81bb1df2008a01ac5a70a621b7c6ac80a7035e3be413b4031806201c47b9801d158e0102018c0310d86008412e80310d86007403880210aea3474595849b014e08ec7fa80351985029e36f8d590b4e06bc4fe85310dda3be44fd4031803a00c40388021037e169c4c28535186d00c6010801d159a01c47b980310083113c8368350806300740108b2f1a42126c018823b046e330c6278035808210a2018c0710dbe00846ac85a7035e14d42988ef9186e117200ec0a700e21b7c00e8035102a167407590fa803b008436f80a71b8a00c400e807104ba1b0c01a83a3009e1ad4122881d130a0db40c140a78062007403886df0042029c058850d21c202da058c6df078206ea053c03100e21b7c0108035009e09145238d590b4e143404b80c9004500d600e80b680630074010837e803b02c436f8021003a00c4361825d0a1a00d46e284d1122d00d603886df01ea008401a86db0ffa39fc6f88d5905d20b6c2cf823d0f9207dc05782d901160c9c5888c2b00823eba01ac0710dbe008412481b314060a3414989a10b4607f42b68f35138e0d0c4764031803a02c403886df004200d46e280310a1a131c26884cd01ea368c54380a701ee03648668f4503320fa40fc8b1481b3008406c40f78b3a409206cc1990249029e6e486f9044a02bc2ce8eed014e0a72018c03101b20d241498297130a25442278ed5219a0f444dc40d989760f5c36f881f1b4e1be44dc82f70632275422788a713d618cc06c843f0fbe1c741d582b680631a0406186df00620d241498297130a102c4a890cd02c100c60188dcb0d02194c40f86350df218a44dc89d50cea270c19c815f198d00d6010807107ee007405886df01ee143407a80350db639fc6ac82e90b3e082c11e87c903f202bc16c8b24806b1b7c07b8035036603d414981fd05a606620fec6df03f907ce4c786e1131900d6227822508fe14c489083df1b76006c01a82dd07ee1f2414c83ef164903de36f825d03761b040118313037e07ca00ec0b100e21b7c01085df199a0eac00e82611b8a09c40d282ad08ba0b4c07b8b3885a7))) (q (q (ReplayFast.packedGroup 6 0x8479b8bc884bf008479b8b40835706ac1fb8d1703af008468a41ab8356016c0868f2b03ae07ae6a38adf004a35020ebc8152242190c01084191f7634fc2238f0683572e040108b7e80bf06ac5ed81ab00be3cdc5cd405f835600e413c8f7307ee043402f8c650d1a2d5c02d9121086a455c3f383050fca1fa41d082b30e6e1c9404c807503ae097c0f5405f821a00e413082ff0d1a0c3402d8f2b224210d48ab87e7060a1f943f487ef07420d1415987370e4a1d1c3af8df500be026403a855b03ae292452c82f8861b2d2c1599145060b40bc8ab42ff821a09e440a91210c86111c5a9805b1e56332420b8a491f7638c46354261821a00e413c823504b61a345ad805b224210d48ab83470fce1f943f48423073e1cdc39285d7013244a403a425b83523324890849b086a12fc3f2873710662d820d5cf730356429412d82611e6e2e22130c3f717ea04345a4805b1e56205489085751822303474d85491d31096e12d8be51f3e2e2212dc10d00fe30445a48a4500b63cac40a9121181a14dc2978447229507e6259909e835742942b081ab04f2096c13c81f884b70fdc65f857514923a6440a91210a2e3a6a0d5c27907ee15840d581f99992451424d84bf0fca039c5b041ab80fe3dcc0d48cc1151244848808f6f1ae506a620b846b102a44847dd8537088e06a20bbcc3d00b641d463a405196ce30e4638805b04a100fe01f80ab00a104462ae849f20fa374c3e887cf079a0f2c7098e2309820c94345825a80a300fc028817703562da402d8bef1eca127c0ac88291e661ce446481891d0e061c2ef80151c2604447d58fbf09822a342b2862f067a1eca0d5d07d0fa2384c0d582610a82379c3e7873717aa176c7288ecf16bd06ae0d581f916aa15045ea425b8d061e8a0fcd07d0fa21dcc2d4902b113506ae11c907d0f9e1cdc3e88e130aba06ac0a281f90a823b3c5ea41f9968a2d3424f8e23058241dc26041ab8bb6157483e87d7102e19343ec875f0fa61c943e787370fa21d145b481ab0a82420402f825b05f22e120bbc0ab03f22da40bb82ff18e50c0e66b87ff19e10bfe02d907519750b8e11e8ded104a31c20fcc1f905c6177c17f813918e60fdc5b4805b1d9e1cf43ae8cd7175233ec0868d671e56055c86b8cf085ff18841dd42e388461f3c39b82e302720c0c5aa805b2102026412d82fe85c7108c3e78737060a3b3c18641778b5207e40bb81a105c6175c2ef830f18e60fdc2b381911d9e096439c877304120c7466b81a1027e08e467b8b091bda006c09a84071f9a1a3c1f685130d6214fa187c13f04722dac5b786030d562f4c1db837d1b42431489c8a0c85c716a421187cf0e6e0c0c1718b548607108c3e7873706050c3663a8f0b18310c165b58f0b169907e605581f885ff299c5cb84230fa21f3c3e987d90e8a1cdc392875f00be0be602d8039021a43e403a82ff031906ae02d81aa84a3086478241f983f22da20d5c5db035507e62ed85a92056016c0d5ca350131039e24d8ada80a3014467c803f01562da42a080e717de016c1fb8cd719e22a7c5518ed118a611842f28d5502be006c65d8239027e024a073c54117de0fdc01f8cd708d6405467d8ff70f9e1ffc39b80271ae2055c6398825027e158465d821d214e039c67d405180a233e20bbc8e70775034e10e83fe80a3008467b403f963a00fc069817701a6014401f83bb07ee011481f872d0fa2238c66b814f18e5034e028803f01a611cc1dd8cf919ee00dc6148fd30e561cb439b87d11fee0c3c65d8b690062016c6a58cf1085e357a069c05108e633e46ed872d0fa21cc46be8cbb19ee3fdc1894051807e01440698177877631cc2948b6881a701440bb8cf880a300fc02880571b7200dc0288ddb0e561f2c7d785a901a633da0a7cddb0e621d7439987190ece00dc2b3821703223a7c88c824d107e055c0c48d67030e01cc43e82f90355034e16c80690ffe09446788263033101462398cf919ee40741358ddb0e621d7404a8305107e034c0ab8189030e04440858ddb0e5a1f4439987190ece00dc19b83bb153e2a8c7fb8c73045e064444d83850702075c3d8878f10f900fe01f81f9163a01446ed872b0e6e05dc1868cf880a30fdc66b805100d20c9c010814e864f376c3988d7d0eba01440a7826b0382055c65d899919ee0c4e839900119e22fbc5708cfa83f32c740fc80ae861b0c0c63941f9807e07e41fb8cd71bb61cac25d815500ae01a465d8cf70ffe08dc6788c73054a086c42841f9897605541fb8ddb0e621d740fc826b19ae0c1641f81571ace2ea20fccddb0e621d741fb8cbd175a336c0868d6702ae20fc63b82890436233c4448481209900fe01f80ae82ef008401b83f716d233dc66b81f90a823f546788bef061e039e2359014807f2c747b9803f01ce16a4028814f9b7201a420d910303fd039e6ed87310eba0fdc1388cf919ae09ac6cb883f02ae061c87984bb1bb61cc46be808104662fbc0608fff19e21a040bb8f5522020ed4073403f963a3dcc0a78ba90b5200fc8428faf0bb602bc6d487310eba0fdc6b3815719ee335c06282d9107e36145e94251818a1f245e941ff97de1ffc0608cf0829f02bc1fb8271029e07fc5d18bad00d2365c1358ddb038203a479e872d02d640241da87d110a641a20ffccf904d636a4398875d07ee359c0ab883f19ad) (ReplayFast.packedGroup 6 0x106c04080571b16350481280d522a225020d4c057167106767b981db20ce09ec5988d3b08360204826846903c23bc424c819d00060f7423c847d1a7a3cdc03b8c8d041a159c6ed88491ded0676040841b04f6413423481e11de211bc16c8f37033a146c0d4822a83b7015c69e41938d921c2a0add06f0775049657c90dd1665041622d897e814f116c0c94001800204940538001193d029e00084bb1ee6076c040827b00d2106c053802120ce0b64826907f08de11a412480b7009e205489080c91cfa14dc3b5847908fa3f3c2138e33085602cc33f8033036a071c0dc90fb1b563d3441f85bf0162056c039810484930fec05b42259cfa0b0a0adc8a702b632ca053c0a7083601a404080b7009e0fec11440a7a0ce12ec05b82250d2217e405886df0a1a0b6482688152242353c053807312a1089605b804f083609ec7b981b703ae20520f0c56d1d8245020edc0010169056e2eb85e50161053e73e8537084d028e89c81da80bf2a045e985311e0500fe00b820880073eec0eb4001807e000c02f80ab007e000c02f80011ee6056c79b805720ce16a425d80a3033a0bdc6ed872b0f9600dc25d85a9033a413423090670532177c0a78157220e29845e3414fa09a11bc16c8f73107e099c0a781e0833b413423782d920ce106c040823b04920b641d2883f04c60892051cf7304b641342349067083609ec040819d05f2055c0518ddb0e62097c3ae8d67178d0be67b9808104f6106c8268469033a00dc23782d9107e099c0f08faf029f16a46c28c910546053c1dd425ba09a11a420d827b01022cdc0cec23b03ae06741ee85d7086a3b042118ef10b4a1f4424c84bc833b075c89b415b80ae16a425d815b02aa08ac0ab819d04b50bde57d8af315b22cd212dcb3714c22f220ced04d08de0b64833841b010212ec0ce824982fa0ba42a983010a363bc20cec0f50836413423482d900d209ec04084bb02de02840eb83e107ba007c22a876b08fa3b0409a82cd0e1e12dc2a68f3d033a0a44149831a833b3ac40ce41d78a62075a115d04d08de0b641d2883f04c6099c146828903c2089466581550aa618747138b3717920cbc0de896b021a0c2c44442258f920c042d0415ba09a11bc16c90670b52014c22b83e30a26056c27381a982fa0ba42a9415b85b216a4029845707c6144c7f4883e81430cbc33e834c80bf0004057805f02b61e5c7cf8815224210d42d481bb01422df20adc05f015e00040d48225009e12ec79b881502a2147c049820b101104460ad8110844b3dcc00080af00be06a42ed88150a3e108c40487d11c26379c2c18b5304b608641dd41a9a1fe448421a88151e6e16a40dd8b7d1d761fa41dd8b61167e1d1c159810d01bd017e7b98001015e017c2ed85a903521e5c40a9121086a0f4c0dd8541181906ee17f87fe83533dcc00080af00be176c40a851f08461f443e78e131bce1cdc2c18ecf18cd017e02f8f9f0f2e016c89084350352303c2d98bc88353016c0128f67181a16cc5e2405f80b612ec1fd9121086a017c66581bb1ece18840a881a91a7d017e890843500b6009407a8f671992017c64741bb9922017e02d9075077500067b980010116017a085d0030775017e0558b23010a015c1fb80371bb60a64399872f0e623ebc2eb87670e321d1c3ae8d151a3203d479b83bb176604346b3815700be32fc115914d227a004c21a90e50c49017e07a83bb156a08ec54086ab223a156c7608c7d07be085c74f801b1d15000602f800107ee2dc42ed84230f9e1cdc3e88de71c260fdc2a08ecf021643dc63283f70f2e2fd2085c5db08461f3c39b8ecf0491000602f83f716e200040dd405f82160fdc1128b7100560fdc5918f370776017c5d9879703d7046c5fa405f80b60fdc02f8cbe8217042c6ed41d79e060aa2085c3f70e561cdc5b88ecf18f9017e83a8c7c800700fc02f810b03ae000c27641678902211a001c1eb1bb600dc8338d41209a11843988d7d0e561f2c7ea8077083609ec7b9849b0006097c3ba910720e613942c0826304ce0a34144857702ce3f6c0358713108a0bdc1d7886683d713b47b9904d08c207ac6ed872d0fa21cac3e5803709361dd4883842309ca059c37185ed1fb5075e129810b807e017c08581d705f202ac8338b3285f309ac41f8157015606643fc875f1ace3cdc57841d784d620fc0ab90671bb61cc412f875d1ace3cdc5e2410b80be042c1fb80ab1645075608681d4821700fc02f81d704d6042c01b8fd507ee0be46ed87311afa09ac7b98d19156a2fd468885f315a21b2c8008fff030632fc340865f0e0d0be668c8ae11a21042e6ed80370e621d746be872b0f963f5403b842109363aec0018775086a1a2c2bb87130796042c0ab8a1b0151042e24d83f71ace061c0c4910709d61104085838308c61f6a0ebc1d70042414a0ebc26b03ae376c12f9067004234fa12fc72b0f9606620ebc3f703ad06ae6ca905680bf017c01f4025882e3eec012405f815e017c0d582f904be3d9439c91211c26426a12fc25f1e6e2d0a0d5c05f0a8206aa17fce9900da1f220d5c1ab17010be601c810d224210d47df874b1e4106ae0d58f37167d06ae0d583f716e10986890881500fe3a648808a7683573dcc56c807f142e2df474c9101102a29dc890405f9ee6017c0d58c110042303a0d5c1ab04c2351c3018bca84c3)) (q (ReplayFast.packedGroup 6 0x1f5c40b848f0c9505860108160840f0fe463941ff986230b20f9c2750bae17ac00441eb82823c2c27841cb8f1620b20ddc6430a7d02be35e80ae80db382c057406b8ffe01b400d8027082e3eec7b6813b0652045403541a582821884256823d1bda04c47c38fc107260cbc050860d0c3a25d2091c32102b2048c39c8f23001a002c5168206833b12cc20e909e830f3934504411fa2b2047a0bbc5f9016103de12181ca81e305c4524841f00d211ac07b883e81ab17d43548a0b0a16168c3478ec509aa145478840af87f2000200cc41b00d201fc85d846b033a29a41f886770a9a15ca000c0010032327a000c001015d03060018228817715d406440af803202da000d0e100020064657405381e20352028c2151e5900660008f7300a601440108019017609a4057829707ee03040558b6281832e8c02d8a97021a03045f480cd1e563352066c07f1e624404282856f1b9a4182060cad901823352057c04b052e42340a380ab0c420fdc5b18c6d09e232e402d814d17d1011631e86230d6d0066028802100a600040668cf70002014c02880cd01563dcc6758b69015605dc02d8019009a08d485790ad0089006602d80af17522a941dd8019185a03c42b78cf111ee314c2f28cfa803331cc10c8bef008a02f400c8239029621420bbc04b028e42343108b6909e2016c022c04518e605345f740cd9ee6013c0558f630199053e0278419036e20547dd814e82b7016c0a6c1591e46049677d8738819b2dec5698f3704c203345e1405180a602ac029800100a202ec6dc40c19bae2e8c08681591eca1d0c05e87390e7a10d43a2874f0eba281c825811f030a0ce465c40bba1c209f2056c1eb1765014602980011ee6030402880ad19f202ec0928b69028203c4256814d021a056c39e875d19e205940c3415b9ae220cc767815705c633ca0a6c05b17562e9c4b48baf0bbe314a092c0bb01aa1dda056c0c119d501460608ceb16d2014455482491ae21ce439b87cf1fee33fc28580ad095a050407888f705ca1884071860f197a30fc5d682cd11bd02b65f880d502f633d4252885d21e9014602d85db015a0504310805101e305042568551082e11ac2828a4906c638147bf8afe815b03540568d710e6e28a2028cc5300a1035603f841708d6129c44c8f8d033a10546f0839b1f9605e417783008183013c7b18b7b009e3d8c0608815037603363208d368183013c7b18f37178502ee0258147211a3e9c3108ccb19fa05dc5b540af807600e45c7405381aa04941fb80531ee600040578cd7004233dc135883f02ae01a41fb827119d607fc05d8a61175102ee135883f02de00b471e8021025604f408983bb2062184c7e982b1057643043998cbb1e8e1ea487380c480a70354057826b024a0fdc01080011ee6014c0668d0f089e02ec68980c117ee03cc5da810d144e055c50d81c0819b3dcc00080d5024a02bc0298421004209f405d8d8b019a12b473283f7183638243998bb318fa0eec38c810d054e1c42066c3f70c6d02ee13584210102141425387711c3238142b780bb019a05340b8876d0ca20282066c0812202129c21085051c0a1dc42b78e19089e3d7c13586a10d5a45941b6837308ce033400f802709fa0f8c51785bb1eae402414e40bb889e3d7c6c683e51ead014e135842101020084034827b107e419c1f6907f1c7a02ec07482fd00a603c469d844f204a3994256851f1eae39e477888a31e82136c87885b90b8a08ac665896504962814094c12903e61b8c373899281e3008413d907f1c7a01a4074826b05fa014c210808101e2113c8128e65095a147c7ab8ef11e8243c42ad8c171bb61ccc40687670b0a17944258c9502b62f32078c02104f641fc71e806901d209ac17e805304d620fc0ab8bc3041a289a029c05308ae044c063829907c603c4322853a817709ac41f815720ce008405d81a51ce2376c398875d030e04345e380c11715069660480c11a7102ee135883f209a11bc833817d01760b6c7a6907f084201a41f68021034a113c8128e711cca045c6d08f571cf2125c285822d1c121cb43e88ff7179a304c56c8d42845b082c1bb8c16834b419c5a38d36824b000406a8b1d04b62cc40d28021143e39c47b1902500aa41fc8268b37004214ec3228f57089e00840928af107763d3c878810d090208b4589824b05662252079c45b095a04f40798f148533115c888425b84b6069212fcd5d1b06452212dcb310042106450f8e711ec64094227801b00aa0fb42a48f57166e2ba402d8b33024a314c25685e51c5d03560008f7301aa096c58e83f719d6335c67c83f704e20a6412f841b07ee09c401b8081058612b420a856b0ada37343b78faf19f50b0e01b8cf105a22fba12fc41b04bd0a6602b8cf684bf0204253910f082a15ac282846b1b9a17fc17d425b81aa000458e8b6907ee33ac66b8ea702ae05947c68cf08493055c0b28f8d19e90676282909681ab000405780d504fa06941fb819d1a2e0fdc01b8f731f5e2ad482e8d18833b0fdc68b83f700ae345206ac0af010200047b9841b04f6067406a825b049200dc7388f63204a113c020805505b239e441f87c905ba433c24b850b22a60a6212dcf7304f6106c0408b3704933d8c812844f0ce614c462b422b9bb61ccc3b38d4518be2f3c64b80c120de30540a18cca81ab067473290670aea) (ReplayFast.packedGroup 6 0x3ca46b8440d827e0f2a205cd5b0135100e7d587391e450fb61f683ba8803081c06982fa834b28440d240cd946e03321ffc4a109a50fe630f83f8803b137c00e41eb8f3e07aa137c2eb04dd0fee22c8fa887f3185421343f7883e4112019d03f0e9200ca1f8c23101110fbe1d3822105010fb6613820682b70a9c1c3815b01810fae1bb811b05850bbe1778553202d048e10a812283fb17740fe43e99aea230a000c00122c10a8600082a087cb000430443db800230da1ecc0011a610f4e0008d2c87a3000451d43cd80022aea1e5c00119850efe0008b2e877b000459643af80022bda1d1c001160d0e860008bba873700045664397800234aa1c3c00118990e160008d068707000464343818002349a1bfc0011a650dde0008bbc86d700046554369800232921b3c001164d0d8e0008d1e86b7000468e43598002348a1abc00116510d4e0008a9886a30004671434d8002337a1a3c00119cd0d160008ce0868700045d2434180022a6a199c00114450cc60008b98864f00045dc432580022efa18dc001176d0c4e0008aea861f00045e0430d80022892185c00114410c160008b9c8607000469443018002348217fc0011a690bee0008bfe85f3000453842f780022faa171c001170d0b460008bd88587000460042c18002300a153c00117a10a7e0008bfc853300045fd42978002301213ec00117e509c60008ca884d30004692425b800234ba129c001158d09260008c60845b0004640422b800231ea114c00118dd08360008c82840f000464241ff8002322a0fbc001191107ce0008a6e8397000468441c78002340a0e2c001176106fe0008c408373000468241b580022c820b4c0011a01059e0008aac82c30004685414f800230d208ec001189104460008c248187000462840c18002307205dc001188d02ce0008b90815f000457e407d8002313a03dc001165501b60008b76808704ec2ac40338566010c06f80db07b2004c23a4019895a0062011c4a70a0a3814222401982821362004c8c321d641ba000c06d07f20fdc0118cd700460fe400083f700323a8428f81f70011006600c809500460fe400083f7038a002200cc02307ee2dc4686802307ee00640df8cbe803300cc1fb802300322ac455a8a9311ce18dc0e18a9c806b12bc199403380460fe400083f7001217a462583bb0076205428f876918f9008e05783f9004600cc6758aa104f601a400c807f000200242f48035197601ec625804d18e629d467884231c721f445f78de7185a15440ff84511c6101ee1fc8001001217a40e58adc806b0fe4011803319d62a8413d80690032106403f8001001217a413a90af029607d462583bb044629d467884230fae1f3c3c58283050e09341d68cfb0a1605a43568f9510c215242ea8bee8067008c00483f9000200cc50a8cba80670fe4011806900020fdc00485e904ea15d4019823f18e601f41098561006a2ea40868303209a0a7c0b38868806b08fc0a282c111a2233c13b84110df60df2019c3bb07f200046258023001217a4639811d049a20fc0ab80331752359c3ae87d5084500ce00483f900020eec62585e9004631cc08e824d107e055c2b08069009600cc5f7894d0a320b62019c3f9000200242f489dc8047013c7b1803500d2128c027801900fe008c79b814f102a41340a880fd21f606e40194023806a01a400c807f1526239c0118815209a03f40da402391ce2a4c11f80690946013c13d841900fe00241fc80010bd209d42ba9067036e2054890907f209a0b6411285370ed611bc23c847d01fa3f3c71980b3038e19fc1bb8f4d107e3fac01180b0806b02ec004401980320fe41fb8cd721c2006401a80c107f200041fb81a1001217a45598aaf1a1a28542118cbf0fa21f5c3ec8a9311ce379c3b988170ebe2ecc5fa81611ace01ec08840c1806a0fe40008019018500d6129801987f2000413a80b503e600242ba83f9000209d42fc8035003202c410380c119e100d61fc8001001209d42ba803483e702bc004857507f2000413a803503e6081c1fc8009000217a40d084230fa21f5c6f38773102e00241fc80010bd20fdc0b08c72840f0fe467c41f3801215d41fc800104ea00d403485f90bd207d462583c510ca218c4ac891919f2157414f87ff03e500d620d80690bf201fc027906707be0f8479b80b10192413416c876b08aa11e401a8d850f9208a4241883f05ba239c861834883e70fe400080090bd233d461c81f118e1058652a8ac90c5a080c325819502c106fe00483f9000217a480787d11c26379c0df41618a1e420a060c5e90802403a004c3f70012345406080f500420fdc0048d1707f2000400480c38776178c1fb81f118f9030600483f900020fdc060802b1865030601083f719b6178c0f88c6c801302bc0b0806d009e3d8c0b0806d009e0304034841b04f6020406183f9000209d483381f3040e08340a783fb036e205416c904d224241fc29b8e7d08de03f43b5847d08f238cc7e78033038e02cc33f81b921f636ac7a681c10b7e008c004420d809e01a420d827b0102030c13a85f900121b7c24183fb036e205416c9121045239f43e4876b11ce3f3c1de81b2840f03040b080c900d903060b080c3004201b4027904d08d23cdc034841b010203041f04161815e05841fc8cf682c30fe40108cf9040e0fe400081610846)))) (q (q (ReplayFast.packedGroup 6 0x1ae83980e70fc900be2b38382802f00547994007840e001c39c8ece800f0964012855d14f6379c3b9889b015a001c44d84b3012a012c7e28a7302da0aac18e8209040a063c105821d129a0f2c0358017211601bc05a4017829e0fd40df4007874229ec0128de704b21dcc44d80ad0e8a157401783cb0d1a0b4c10e85891f12081488d851f000e004c00b818f032a065c191831f0ef612741dd809d0562026a04ec0e101b610dc21c8109021e0d4c0e9409b809a074411a8270805f29ec0128de704b21dcc44d80ad0e8a1574259809d041600bc0a78437005500be09f804d01f6082418e8135026600bc05c815701361cec392805b0072037207dc04d000e0034009818f01321cec39280dd821a3d84825409d94f604fc01282590ee615742598f89040a003418e813302ae027451f873c815b157440a851f015a35ac2c4868d079609e44738110815b082c10e840d21f500ae01c810d01b900961cb82071eb60a4c12c8a7b047a009402d80990e721d3c01585bd0f3e02b417b83e5212102b62b3805b14f608f42de83c708060bea015c0250742096402d80990e761c9439c8773006a29ec2b380ad047a01fc086803900ea079c07d84b301ba10d421b8f1d00562c24473813f003e053c09a819114c503763b9874501be037409280b90026082418e833f081a04d207dc05b07d500ae7b983cb1186053c01584170ffe443c1e640ad847a12ec04a82f305c20bb4178860b0c320d0413983c700b6100c1e885bd061a045c22f810d086e227a012cf5b01ea29ec7b98025009e3e9c11e8035015a16f40a283cb01f6159c085827d024606fa07dc1cb01f60b02056c035015a0f2c1e981b90217159c12c8d630e721dcc08540ad812a1e5c056806307420fae2d982fa859f105c16743679ef60d9a1e6d0871c8d0d9e24d8ffa86af176473543339d9e0e0a185c0351d260f62173c4471e390a4e01a83d284c300d46a04239842e081a10ac3cb070608c41d141ab87b2022c1c241a983520ef20cec3bf011606d20adc21b042a02ba0a9c5dd03e1054634b8276829b017471a412f81023642092c7450ee63e1406e411b82ca378c4194035812a00d405a40c5825e0e0a01ad063018a056c20e8021006a12ec092807b00fe440408d83cb1e6e01fc0a890fb0c420a4c0f6843f0356054a08dc0c500423dcc0ad809505ce0fac08d830d05c609840a6411b818a046c17d414d80b607141e484030ac24342092c0c502b6025403d8797033a12cc20e8125061a381c0ab830a824b03146b9856f010644047b98ebf224100d601080c51ee6056c04a8239006a05341b38363079a0a64173826102b20f2c0b48f93024a08b20a6c02102b603146eb8505094e0ef41d7805b074638640a4814c806b031401a909306cd00d6010815b083a031428284a7089e3d7c702807b00fe10f45039057220215bc733863d006a18a211cc35b0042031404a823900f50c2e086841082b7418c0628f3702b50b9e7cf80b482b70b9c0ad80c5224210d4185842710661ce4709874f066619048764333a22e0c6a185c021018a02543cb83cb06b609a40afc641041e0ddc199830b02bd056e189864106ad03e60ad839705f609a407c820685cf0314870807a8473113c0278ea1215a1e5c83089810c7a142c05a86b7046a188a08ac0791d660332062d0630189038e0108396818b0d140108f5901c601ec1cb80c51bae04541ad823908020f2a11cc239018904560628fc502da05cc09c804b1ee60fd40dc846b1b3e0674063811504a60bd20bcc2a701a60302071c02100f63d6c06282390796038c13488330e721d3c20c88330e72384c173907306b5038e04a80e304d220cc39c839702f20d6a11cc04b0127051411c809288330b0c6b4838285cf20cc39c804b007a114c0a38fc9041608d40ad85250afe290416841798936384c1e390731f4903361e38e8e818b00841a283970742418c06280cd1b7211ac21b803d00b61ffc03d810d0e860bec80a825b0d0a10ac7c187e704e21fa41d587250e8e1eec1e5807501be39ec11c81e722123842066cdb906b6025403d841d0a0a129c702846b087a03340bc418b8a3e035e2b0821f1cda44542c440c5874209a4062857d06b6106422040c58742031402d82e6818b035c1d083f500f609a41298f73037220cc0c584190e7203143a7850b0cf6111417d418b821a05944198f270315035e1d0827104d201ec02d88330e721d3c33d82fb0282188410380d70775111621790610ae21d42173ca5d04d1086605e904281af064410c8525008e0f1c3b087b905ce06c406b8f96888738f42f9850b0766426438644419f1628220c9c69b032510fe6f7879b082906ae2a181aa887b01fc79840b18bae179c058443b8d0e1a341ac443398860d12218c561043e355a137d03f1afe20820bcc4a7083a381482c84ff0da617141378178885f020c2568414885b3bfc45843cf879e1052215c3ad0d0a1f9a100c4ad082a15bc1fd82011c6105360a683ca884f0c9c08d829e884b35f428840fb864203ea211c21904510ade4c4829313b1089e6da8e0882c7404c70440618bba157412b83a7044e0adc51c90b10f0a1e0c0b281631bce1cdc3f88587214635ac6bb8ad7104e14840308669100a151a0fcc79f03f10b362d487bc83db3bf4166864720ad01be0f6806e8823) (q (ReplayFast.packedGroup 6 0xe141c1818720ce0e02002c3a1068a15f41a2806300b6001421b8047021a018424d8ebb09921fa43f7851f0e4a1d1c39a8a8501be376c00582b1077e01d40f381a700fa03dc4b7405b82320d140108053009209ac086883f02ae3bac02d406385f60d1403183a10e9a02062be807980a6419c134406380c60d12009cc2704aa360c3c1801280df15d40584015802a0ff4090406d80ba0f2401b80870e621d7439787470e4a1ccc4068077021a02f406b80750e2a412c0ca82b4800b00145c0406b862604f41d74063886e0e82030d0670605016e134817105f5014e002806c80a30c941938e4d063501361bb81c50042022c192404b80ae0c0a01acb09014100ae2598171083e00840408fad0a0614241ca8137004e448c88786d680130edc2f98ad10f32197c0c1400580a229ec0258035052600ac2538505001200141e5814b215e38647bc814e809700241498257009a0012022c213040d00d6149802b0012001401a809507ea01141e590af140e10d40fe81bf14ae014a022c00900c20012015c0090096095c002802b008a3324026c5dd115e3a4a025c02b04c101160158035060642bc004802b000a3de408e4009801200ac134400984e229ec0288dd70012013411a90ad215e01bc1e54009800a0024022804b00b629ec028852500c61414253834700d60a4c03c8807150501e614980051b0631741144063800a1494211405b80120114031805a80970024022805b0096018e1fa814e80970024022805b00c601442828a7b0526001402583cb0296281c7f184350d02094411483e7000a3e5c3df880d209241e2025c00914f601446eb8293000a0e84025825a808b014453d80050aea013c22783e3211a01147af400980a2129c53d8dd705ca0f2c004804d046a42b4037c3a100de0bea004c3bb00f201442538a7b05ca375c00483a080f329ec02880050a3e3a84219400987960a4c004820680df02f40868f6500de1ce43a2874f20960ce410c406f82b22a547b2406b8d021a1c26c814b0795016e0dc805114f600d404a8f7300a5012e2ec81a2805740b4831807b00a209c4015845306de012c84683cb028e188426f80050aea03e2015c6410741008e15988dd0122258a002ca7b0056001402d835b1eb600d41e9823d1f920e840358023028201e2011c023034a01e2011c23d1bda02540d08fc91ee61ad4011829b06fa01bc03ccecf1eca0b42035c7390ee61d3c3a281a100d60f2c4618078811b0bcc1708117160101e60d283cb1c560b42035c095047a3f247b9908d0d6a052c00f806b063a0864011829b06fa0bec037c6b5221a3e5435f84510a0a3e641654023a11a007c0a586b5047a0ffc04f911d05e60bb430b86bf00460602035c6b506f2023414d858c80b700d4015800506c60f641c1819104b2159c03587390ee6309c74888c304120dac10583cb063a3f24846814b06ee007c00d804f1f820d4402d82c280d700d419983d880b702f47cd905b0ffe0e02015c3bb0056418c1de800506c642bc1e5803507b201341c1825900b63f24856837705860c840ac840b0431016e01a83bb00560f641c19063077a00141b190af079608d41b5830b0e7e1e2c1668a78805729ec0158051800a0d6a015c243009a42bc85683cb05f600d41e981591eca1ce43a78773040e0c8412c8567023d00960e4819b0a5a07ec2a683090399005e1ca8fe6802707a41f7400f896219dc20a40078aba0d5a002ca7b000a0a4c003800f0049001e00382fa800b001c0028f5b052601e41508013064e0b8c7b28f9b001e0ea439c801501260c3c11e809a8027001c3ee8641053e3a8c3a9873d1ec9001e00280170796001c028806f0526096401580130c82016c04c87391bce1dcc461811d01ea02b40494051800a005c1e580071eb60a4c1868331064e01ac0b2815f041e01441a1830f228602ca049c3770c820e0200bc005000e005c035833100df1904106406b8526159c0158115064d00ae149856704b20f1c21b807900b6026439c88370055005e7ad827900270d0c320834c800f001c14940059eb6012c002809307950016009804b1eb60a4c002855d0d1a003c02d801705a2096410e8251013205e439c82351bce1dcc46385891f120a2c73940178026001402580c700b60a4c2ae806b0d1a3d6c00b820d04a2188408e4017866e3dcc03f8293006a025441284b302ae05cc0b6862b1f0e35c419788350e7a185430e891b0eba028c4cc88d904b216bc0ff8915057a0772002c005004a0e040b2883308221ce40838e1301da00941c088330e721d3c02d82c31fbe005a009c0050272004c03782c302b20c8402d8e8680df034c09c82fa802704e4168800505260e0c007c06f001e004a00bc29307060b44009c01700dd00167ad8f73012a15d43cf823d079616f402d80b505f20b44012849f02b23d94799817b041a232474389990e7202e400980051da238847098761031211842fa833b067a0ce404e8923098a06c435184350a3e1e4a05ac05b052609641f4805b0aea0a4c12c856701321ce43a78fdf054e009405a409d8aea0a4c04e82d1054e00942b380b5a2ce0a7c08a82f6813b127c02d8575052601e404a81591eca2324743874113320c8471080c10bea00948b3817b041a08a4490811b0b56033204dc5f50b8101be24f855d0806049c005875718fd) (ReplayFast.packedGroup 6 0x442a890251f3a0b62008c053002203b40298da3006e0064256806b068a004c356801108423bc405a855b01121ccc4068681072e162428f82c880d701ac019805307ae004400c8f73006a10841358db9008641fc2a8844280d7004403540138022004c035c5f3006b00d40294013802200642858013012a0e5c02980691ee6015c1e980e90059004e00c84ad1b72113c7a0401180a6006428584ad04ea3dcc08c8c45002617d406a876f058e25a41e5820b046e10d4227851f0b2a0d143e0842f00d602bc20d80108087014c16f82eb02d63cfa00cc053003217d42f98023006b03841cb401980a6006401a802300f600641a28043072e02661e3802106b6376c395826907a60a94103405f80a605ac4e540438032008c02f809900a63dcc01980d102d605bc804807b007b014c1a2803d0aea0d6c13480470936010c7ba83ca81a3014c02b8db907a609ac41f4099806a014a02fc0530032008c018803582e214246688db88063014c7b980d706b601ec1dd8269045e126c023805701d609bc6dc83d3086a0f2c0348e3d04d603a417e811301310066029802300322b8402f803500a600c4011805f01ba0064570826b00663dcc8268e3d107e118423782fd0766055c331807b06b6404c01b80890e561f2c134849b03ca13a43408a5a8063014c02f80dd00322b84135803300463dcc0688069209a38f4074846f07664024834829d0796082c1ad807b006209a2068c0530032017c5708023006b0d6c03d8269037200d4103405f81c6006201fcd6706ed0066029805f00460064077841b00d220641238053004602ec0d480370dbe04646d487330e561cc438c87cb1afa039c1b183d9070201e47eb8383005610e40cc8567054a0b14126803e8033014c06e803300be008c7b980d101f2026c03d8ddb0e5600640fb808b045503e6029841b209a11a423c81d707b903466d1805301ba00cc02f8f7301ee106c82682d908de11a40f081d70b423bc41ee8693096e3afc0b7854d01a103de1e980f180a6022c0dc409b80a60c04045816880bf014c0118f73083e12cc17385091c0a419c077805f013503be076805281bb014c01185f30bea037483380ed81c2036a06ec5f50be6008c06e80e780a6038602b83d281bb0ef406e836281bf076c02940dd80a60e0406d8ddb209a0e94395846102ae42a2019c0530066022c32b839a81b706ac02940998576026206bc05304f640e455240d185ea0ecc33186dc819b1a241b38fd6817f00dc3be40bd86ca3b9205ac0b5079502ee029837700ae0c9205ac21b042902ce3db8eb68163090429a8ed51d821692056c49b0851028e2f386b2813f05d486a409d826e009c891409b82e2287441a82ae811f15542e6408384f614ac6c282ef0aa6186c41f82e9055205f201ac49b079200dc156402b821a415200fc03301160e6a00cc3d3037209a41e482a4800b004c00282068027014c0558270800b001417d801f004a0d1401083d312fa0202002c013003200940298345083e00ac0fc846b000a0fd40b4401380460064010801f006a04e47858083060202ec1b480130459020e011827100420f4c0298025068a00d409c8f0b003e0cdc7d0909d09320e9c2de820b011e030408e82551c9a020c3ac828100e60632047c01f0026081a041c7850f12384c3ae84bf1cae063201ac0250032020a011c0ab00a5006600f8337034a07ac00f833702823c2c2568721004a03fc10580350032166c3548071217a0f04187802301850066029801f066e03fc01a8141004a0d144c0809b003100d60298a31095a050420f81711356023c09983910069026e2568021066e25a42428479217a0f04826809b03c640ec481409b83be41e2048c09f060901fe20d827b1455009679b807f01220e840108053009e02ac129809b108214d476a8025088e11547608ebf1e0205442d2409b80a602ac00f833703da07d400083bb056624e4110827080ff014c055801f066e3c2c0f681f500020e840868887117638fc1598a3d117d007e029807f003e02ac02783cb048a1e7c584809b20ae02742b6856b04a63dcc75f409b85f63dcc0db809b014610d41ef40a381460e843a682688137094c7b5401f803e026a051c41f221d007e00f856d0796091485781d92255027e059833103e20c9200fc05300fe026c1e582450f3e232c857814b0d6a007c05184070812101404f80d08147026c1e582451196006c00f805301561ad40a590af09421e7c051842f130231147e0856b065206ec2b583cb0d6a169c058837d0c8e02b416540b18e060f0c056c2e11b99028e1e586b501461814056837b06f2191c18382ca815b432419a83930151028e1e586b501a1026e04d83ca813f10540528130813b0b5c2d0409b8f3e020e002835a80c3020c0304099827603ba04ac663228d024e19b815b042901e675c8eba80c70eb412d406187f615bc217403384f6059a008c10d07ea00cc0da400580a600141a283c7008e00f41d08437021a016c24d8187122613243f287e90e4a1d1c87e8a8501be002c00880bf0c62174c0558061034207cc2934061821a092485080c080b702041a24047808e02da028c4bb00a20cc2023c345000a011c2ba84bb0b52018c02d8313009a376c198872b01e2014202dc00501160d140dc843700f2061c87783a2808f0124045805706ee))) (q (q (ReplayFast.packedGroup 6 0x4400380230056008400f803d0796026c12d801d1e861a2424d80d8807b368c029841f09660b9c0f084148057004412d8011000e008c01586bb00f6001c1e5801100460eac21d803704620fc439987310f521d741a78189063a055c157850d056d00ae00383cb004600441de837f06c600dc04b80870706126c39983810f52029a003c0530156001c03d402780a61a4c1d2883f083600442598a8b005636142d3401d833a014a003c053003a009c00380f31b71001e013801d000e0084018c0370022096c0dc8397040e0e841fa90b5021a0d143998731089e20343ae818b07b9009e029801d000e09ac01080370022021c3988d7d04b606e401389ab06b60e5c103801b0d0a3e0c1fa821f116a10d48068344804f00dc04387311afa0d6c1348ee1072d0076029800704d600840088069107e26ac0ab801d004e00dc09d80870e621d746be803f1ace0c3c1938ee10635009e029801d000e3dcc135842104f6010c03489ab01d2008401b8085006210d4025804708ae009c804803c808f014c003801d006209ec7b98047088e115483f83f90c51012e1b180790701011e0298085008d00c6029801d010a00c40258047808e0d6a025c053000e09ac03489ab00220074286883f02ae3dcc210827b008603a4826810108d20ed402582332012015415c837506560892025c021072e404c11388cf00e60a44460403180a60074003826b00d226ac074827b00423dcc06388f1004e0e246fc4027810a00c41cb401d80a6001c135883f00423dcc00e812b1ce20f1416c80530f3a114c2a8827b0a92153c3508629057e3cf200ec053000e050c2a884ad04f63dcc00e82d90a921a8426d8aa700a500760298007028612b4135883f02ae38641a283a1021a36ca003c007002d003e0298da308363d8c8128ef100aa4542003c053000e007c00781431ee61ad4886877f08a23c0c052842e800f014c00780070836005c886844f1b71005e0428034800f014c00781430d7e009c054828d051e004400b84ad0d4e0d740428007003a06cc12d401d9b46014c00e81430d7e007c0678f731f861ad4350851705b203b2003c053010a003c00e81430d7e009c0548289051e09343d580b90022005c25686a706ba0c7440f847f090a0fcc886904d000e404c06d401d80a612b4353832902861afc013801f1ee6032c054826305ea0a341478011002e0d74622804b06920c64216401780a6004420f81710a0a005c707400f80a63dcc007801d083e05c4259801f00a207bc3d580270036019409b8329025d014602984b302e208cc0088051072a017c09b802707e626ac89182b904c63694548405180a6014400f84b302e2107c0088f73143a0b3c281806b1036025423f808b00ce3b340d9828f1e7d022e029823302e201ac046802707e626ac1aa808a811b014c259817100223f9c09b802707e626ac7ee808b851e06ca028c053003e12cc0b8841f046600447b980510a0611b4035900906be0d941b883f3026d01ae029826707620ca41ce405180a612cc0b88395013a3662015c053083e2a2c1678399107d0076007801d0d020d6c04280d91bb6126c39880131afa131421a88f11daa0c9c21b8344803b09a402980bd01160044042850d001e08cc0158359011a00741d2829b01ca1192015c0bd01160044042850d001e376c081872b086a23c4028843700560d1476a804a80a3007c7b980bb00a202c2015c0531bb61cc43ae802b1ace0e7c0ab83a500d502f6029801f001e3dcc7a180950136126c0818ddb01b210d439886810d0a23c46be80db009a3a34058c0b10689022e02980110a1a003c6f8834b06ba1b1c81d86db1b8a1b5441f82eb05b614f430f8f430136045c23b82d50205003e1ad80530022022c0b884b3017e030c1338263001e01a416787551ef9003e029808b017e030c00780bd1439003e0298da304ce107c008800f0dad02f602980950186098c1338171003e12cc20f8f730a0611b423c847f05ea0ed414489431b72084409b80bd0261030e02984b302e2107c008883f1356025401381370262019c1ca836506c2250c50e847f0a0502fe11c83ba81170214008850d011617dc025801301a2097424d86c307b21a1406c408b80a6368c008850d017e021403b809907b60d1404580d501ae159c10b80c3037e376c361841b0e56120c44285d281af014c00881ff045600748268f37074a1184198815703a9035608e8217041902fe13480850022126c07b850d01aa014c13d841b1ee608ec04c8345209a11a400181e11b1202fa06ac0110bee012c068825d0d860f4a068cc3b072d02be1e586bb006e02d404487330e6220346be80d1087602bc4cb81f703fe1b0c10640d186fe0d8c89a8380815f10ec6cd4007806e01dc06883c900ba02bc06a80d7000e08340bf811c81af07fc0bf80c281ab0e0c1c3856703223c3410240078d8601dc2ec8007126a27c440984e11bed03460e58161038e08ac1c281bf000e1de444d40af87b207dc03e83db02fd02560298011012a0bfa025c0530022012c17f40a780a605c41e582af0756086c3448a8e803f007c0294097806e3dd4214837e812b022c0b0408d81be0d8a035c1af012d012e02b837e8033099c050401380a6012c1c0401180460064285806b068a113c053808d00f6014c03583450032004c35286991ee6) (ReplayFast.packedGroup 6 0x14bc018801504a63dcc0068785007e29e41cf83cb047e010424381931d7d00367b48010801309542ee82830f0a1e1c3b987251cbe080a000c043003e0d14000800900760034009807500ba00941154013801a07dc3918773005900360218001001200440a983d280130044060807d1466177412a803905061e143c387730e4a39741014007803e0d1402780110086011412d8013004e001c62580110bce00cc01c80a30f0a1e1c3b9872500ea00341f0851f0012030432e807c800f0064009801104b6179c02280171896003c448894b0046001c1c6802a8027096c0218045004e005c0094027821a00da009c0110bce00d4009823f12e622740138311022d004e00885e700263912022c0630021010e1cb80450021010644e889704fe223a01fc5dd04aa084c142400983d20022017c019005d00ce01a8032800f0ba4003403d80320182016c3ed00210096012802c8007000c0084037874200d679b8345003e0016002801c8013088c00482868007000c037403380060242018c00302ed00be6d18200805b0324029402b8c0e014a000c003000100a60e18052804f000c4af4023800635ba010d06700a5007e02980030091007600180b6803702a402940198842014a00bc00304ed005600185f88027000c1e04011800609c2007c00303e9002601d87850f0e1d840d6400787160e3c00c90348007000c17d80070042003c1e94007872e00240098037010e1cac6ae800702ba00542528013006e0ab41034007800e09a2007c0530026021400185a900ae03c4007801700220b0a00bc0531b460b64001904d08d2419c20d801f1ee607847788083204a0f3c2cf8295062d0046029801301e2419c0428057006e005c1c0400f80a6004c0428057006e000c007801107020b0c00bc02f016500460078017002209a200bcddb002500461a285a9003e003c07880030e661cac40b801105a2368c0298013078e106c7b980770006159c1dc87130532126420a856b0ada37343b7829700e21b0c2eb848f0b61004600980370166159c103400f868a137c0404009802e004a003c0531b460024282841f094e381400385d71ee6137c00786811146016a007c01300420e5c01b8431040d002600385f30042009a003c053003600742b78571081e00cc7b9826b0042107c009803700060e5c10382fb216a1cc46be800906b614140038dcd0a02096c007815700210026029800305f600841cb8f7304d6034c28883cb0012096a00dc021072e00742b880331ee615bc0148ebf003601541ef401b803600742b880331ee615bc0148ebf0d96008400980031eae058c7af80230e61006e029801d0ae200cc13a8f730ade00a475f90670d9609ac0098e8307c61b6400d81c102ae038c8098e0904b61ccc39587191aba00ac10383a10372413c036402980a600742e2841f151636e200ec0531cd200b400e803120ce1eba00ec05304d600a400e81c08063014c13580331ee609b401683f70b1600840098037010a000c01881ef054600d41e580b5003602240e087330e56055c38c8d5d007a0314161403d8026000c17d904f040d00d60098037000607340e7823305620f2c1cb820704b60bec34390be8063000c17d805304d6162c8338021072e368c0098db9202638243b887311afa096c288835a805b014c20f826b04da00cc7b982dd003a3cfa015c00305f5009e00980370006021c39883970047096c17d842506b500760298da3083e105427c805304d6174200cc56f011d004e02980ab00f500461e583ab0d0e087470f825f0f49003e0298505094e135c7af841f013e000c8b2836d06e6052407e829d1b920c5424840079b460f52001c02300f6001c1e58011006e021c398875d0006055c4cc825a8007014c007800304d620fc6dc400f800636e401180350022096c009800f0026009c00e401380a6000c0098019074a009c038401980a6368c00984ad0836105400f800700060f2c008817102de40ec03880a10536067c2c881bd103e00644a140138022096a007c053000e0f2c0b88157001e004c066835a8027014c0b88003068a008c04c8012803b014c00380230006004400e883f074a1a4c363807101a202ba00ec053000e00dc1e5809b015a3d0a00cc21b040d003e18081f706061a2410d81e48007001c00c8003130e003c011803100f50066029800f0006008c00383cb0aea00847378105012a007402683ab2276043471d8e08801f368c0298003095a008c00380111ee639c4007807f04b63b541d0807b00a60f2c08683ab004244ec70487310eba06140ab8041107d003e008825b00a6368c20d8007000601a400780e90142004413589ab085e15c41968f7304f6070473884ad00460f2c00c85d70b9a3d8c81280551cce3bf473c824b0126228c09681288033014c0088069001e09ac4d58003083610bc2b880e9065a3dcc01180071b46014c20d842f0ae201a4074827b095a0f2c7b190250aa201547338e3305b200b412580930cc216e4209400f800612b4007400380a6368c00c816f00223dcc00380230056008400f803d0a1a0f2c01f841b1e6e4134050815501ea11a400181e107ba10546fd8455096e1ae480f401980a600447b98007004600ac010801f007a14341e5803f003220fc3498f37051a0554132401980a6001c01f841b003220fa01fc0531ee6)) (q (ReplayFast.packedGroup 3 0x7c1a280110006312c00780090796002c09f800d003e0d144438487224100360088c4b001e2302005c0111896002a003c043003e0d1400080370ac2009c027800700063dcc1298269001a0f8c29b801311ce2b6417d401380220f2c1d3895d1c060d6c01782fa801b10d43a682fb11ce00f41e5895d06b5002e00180390022448421a800b0e461d6c3c2807505060164126801b02ae359a005c0390e8a3c8417d400980720e9c14387850f0e1d1439280750016448421a8a84800f007c1a280291ee6094c54e4001804e081c00080070022010c006800907a500361e980110bba079c00f83450dbe013c1f091210a3e) (ReplayFast.packedGroup 1 0xa00741cb82070002010c0138037000e000c01c801f068a2054010851f0022312c1dd824f03721ca40a640038032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26626 : (runProg 6 (evenMask 217) (s26626,get4 s26626 0) p26626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h16 h36 h38 h39 h48 h52 h68 h72 h80 h85 h102 h104 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1063,Z5870,Z1063,Z1063⟩,⟨(R u37 Z1885 37),(R Z7374 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4669 u48 48),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1222 u8 8),Z6469,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2256 108),(R (R Z7606 u85 85) u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3158⟩,⟨⟨(R u91 Z557 91),(R (R Z5158 u14 14) u48 48),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),Z6957,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,(R Z7770 u104 104),Z2432,Z2432⟩,Z3308⟩,⟨⟨(R Z775 u80 80),Z5479,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1558 27),(R (R Z7168 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2768,Z3540⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,(R Z6201 u104 104),Z1106,Z1106⟩,⟨(R u101 Z2000 101),(R Z7498 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u72 Z332 72),Z4980,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6554 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),Z7650,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3194⟩,⟨⟨(R Z640 u14 14),Z5218,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1455,(R Z7001 u104 104),Z1455,Z1455⟩,⟨Z2547,(R Z7806 u104 104),Z2547,Z2547⟩,Z3351⟩,⟨⟨Z883,Z5583,Z883,Z883⟩,⟨(R u16 Z1609 16),Z7246,(R u16 Z1609 16),(R u16 Z1609 16)⟩,(R Z2802 u102 102),Z3593⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1139,(R (R Z6277 u52 52) u116 116),Z1139,Z1139⟩,⟨(R Z2141 u44 44),(R Z7531 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z5081 u14 14) u48 48),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1350,(R (R (R Z6613 u52 52) u104 104) u116 116),Z1350,Z1350⟩,⟨(R (R (R Z2353 u14 14) u38 38) u48 48),Z7703,(R (R (R Z2353 u14 14) u38 38) u48 48),(R (R (R Z2353 u14 14) u38 38) u48 48)⟩,Z3211⟩,⟨⟨Z706,Z5321,Z706,Z706⟩,⟨Z1507,Z7050,Z1507,Z1507⟩,⟨Z2592,(R (R Z7844 u52 52) u116 116),Z2592,Z2592⟩,Z3390⟩,⟨⟨Z925,Z5661,Z925,Z925⟩,⟨(R Z1656 u80 80),(R Z7271 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2840,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4287 u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1173,Z6393,Z1173,Z1173⟩,⟨Z2170,(R (R Z7570 u85 85) u104 104),Z2170,Z2170⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z484 u14 14),(R Z5123 u14 14),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1382 91),(R (R Z6697 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2395,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2395,Z2395⟩,Z3265⟩,⟨⟨(R u16 Z731 16),Z5431,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1534,(R (R Z7124 u52 52) u116 116),Z1534,Z1534⟩,(R u37 Z2710 37),Z3489⟩,⟨⟨(R u91 Z980 91),Z5748,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7335 u104 104),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2868,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3811,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1068,(R Z5922 u104 104),Z1068,Z1068⟩,⟨(R u101 Z1896 101),Z7385,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4906 u14 14),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1230 72),Z6500,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2265 108),(R (R Z7610 u85 85) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3174⟩,⟨⟨(R u16 Z566 16),(R (R Z5174 u14 14) u48 48),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1422 91),(R Z6969 u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2467 108),(R Z7774 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3313⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R Z5492 u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨(R u91 Z1580 91),(R (R Z7184 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2778 u38 38),Z3548⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R (R Z6218 u52 52) u116 116),Z1111,Z1111⟩,⟨(R u121 Z2096 121),Z7512,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2945 121)⟩,⟨⟨Z352,(R Z5041 u48 48),Z352,Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6564,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3198⟩,⟨⟨Z647,Z5247,Z647,Z647⟩,⟨Z1476,(R Z7011 u104 104),Z1476,Z1476⟩,⟨(R Z2565 u52 52),(R Z7810 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3357⟩,⟨⟨Z901,Z5594,Z901,Z901⟩,⟨Z1621,(R (R Z7253 u52 52) u116 116),Z1621,Z1621⟩,Z2806,Z3603⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4095 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u85 85),Z6285,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z2147 108),(R Z7541 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z2998⟩,⟨⟨(R u65 Z441 65),(R Z5089 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z6621 u104 104),Z1356,Z1356⟩,⟨Z2361,(R (R Z7723 u52 52) u116 116),Z2361,Z2361⟩,Z3240⟩,⟨⟨Z716,(R Z5366 u48 48),Z716,Z716⟩,⟨Z1515,(R (R Z7064 u52 52) u116 116),Z1515,Z1515⟩,⟨Z2632,(R (R Z7850 u52 52) u116 116),Z2632,Z2632⟩,Z3417⟩,⟨⟨Z930,(R Z5718 u48 48),Z930,Z930⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7287 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2850,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4343 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1183,(R Z6413 u85 85),Z1183,Z1183⟩,⟨(R u108 Z2198 108),(R Z7585 u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z504,(R (R Z5131 u14 14) u48 48),Z504,Z504⟩,⟨(R u91 Z1387 91),(R (R Z6897 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2405 u48 48),Z7754,(R Z2405 u48 48),(R Z2405 u48 48)⟩,Z3271⟩,⟨⟨Z739,Z5443,Z739,Z739⟩,⟨Z1539,(R (R Z7133 u52 52) u116 116),Z1539,Z1539⟩,(R u101 Z2729 101),Z3496⟩,⟨⟨(R u4 Z1001 4),Z5752,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R Z1812 u100 100),Z7353,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2875,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,(R (R Z6086 u52 52) u116 116),Z1098,Z1098⟩,⟨(R u101 Z1902 101),(R (R Z7393 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u72 Z287 72),Z4948,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u72 Z1239 72),(R (R Z6518 u52 52) u116 116),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2272 108),(R (R (R Z7627 u52 52) u85 85) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3180⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R Z5179 u14 14),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u91 Z1426 91),Z6983,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2511,(R (R Z7787 u52 52) u116 116),Z2511,Z2511⟩,Z3317⟩,⟨⟨(R u1 Z836 1),Z5505,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1590 91),(R Z7207 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2783,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,Z6245,Z1115,Z1115⟩,⟨(R u121 Z2109 121),Z7520,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R Z5066 u14 14) u48 48),(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨Z1307,(R (R Z6586 u52 52) u116 116),Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R (R Z7678 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3202⟩,⟨⟨Z666,(R Z5294 u48 48),Z666,Z666⟩,⟨Z1496,(R (R Z7023 u52 52) u116 116),Z1496,Z1496⟩,⟨Z2584,(R Z7815 u104 104),Z2584,Z2584⟩,Z3376⟩,⟨⟨Z908,(R Z5601 u48 48),Z908,Z908⟩,⟨Z1634,(R Z7257 u104 104),Z1634,Z1634⟩,(R Z2827 u39 39),Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4131 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1150,Z6362,Z1150,Z1150⟩,⟨(R u108 Z2155 108),(R Z7545 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z455,(R Z5098 u14 14),Z455,Z455⟩,⟨(R u27 Z1367 27),(R (R Z6658 u52 52) u116 116),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2371,(R Z7733 u104 104),Z2371,Z2371⟩,Z3252⟩,⟨⟨(R Z720 u80 80),(R Z5399 u48 48),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1525 u14 14),(R (R Z7091 u52 52) u116 116),(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R Z2641 u116 116),Z3445⟩,⟨⟨Z934,Z5728,Z934,Z934⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7312 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2856,Z3690⟩⟩,⟨⟨⟨(R u36 (R u4 Z150 4) 36),(R Z4527 u48 48),(R u36 (R u4 Z150 4) 36),(R u36 (R u4 Z150 4) 36)⟩,⟨(R Z1196 u85 85),(R (R Z6420 u85 85) u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2207,(R Z7592 u85 85),Z2207,Z2207⟩,(R u121 Z3136 121)⟩,⟨⟨Z509,(R Z5137 u14 14),Z509,Z509⟩,⟨(R u91 Z1391 91),(R (R Z6913 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2417,(R (R Z7759 u52 52) u116 116),Z2417,Z2417⟩,Z3279⟩,⟨⟨Z765,(R Z5457 u48 48),Z765,Z765⟩,⟨Z1545,(R (R Z7141 u52 52) u116 116),Z1545,Z1545⟩,(R u101 Z2740 101),Z3517⟩,⟨⟨(R Z1036 u68 68),Z5834,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1817,Z7360,Z1817,Z1817⟩,Z2889,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,(R Z6182 u85 85),Z1102,Z1102⟩,⟨(R u101 Z1996 101),(R Z7491 u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4957,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u72 Z1246 72),(R Z6539 u104 104),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2276,Z7633,Z2276,Z2276⟩,Z3187⟩,⟨⟨Z618,(R Z5190 u14 14),Z618,Z618⟩,⟨(R u91 Z1430 91),(R Z6993 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2529 121),(R (R Z7793 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3326⟩,⟨⟨(R u65 Z859 65),Z5509,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),(R (R Z7219 u85 85) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2792,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R Z6261 u104 104),Z1135,Z1135⟩,⟨Z2136,Z7526,Z2136,Z2136⟩,(R u121 Z2975 121)⟩,⟨⟨Z406,(R Z5073 u14 14),Z406,Z406⟩,⟨Z1344,Z6596,Z1344,Z1344⟩,⟨Z2325,Z7688,Z2325,Z2325⟩,Z3207⟩,⟨⟨Z702,Z5314,Z702,Z702⟩,⟨Z1501,(R (R Z7032 u52 52) u116 116),Z1501,Z1501⟩,⟨(R Z2588 u116 116),Z7834,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3384⟩,⟨⟨Z916,(R Z5634 u48 48),Z916,Z916⟩,⟨Z1650,(R Z7267 u104 104),Z1650,Z1650⟩,Z2833,Z3633⟩⟩,⟨⟨⟨Z88,(R Z4148 u14 14),Z88,Z88⟩,⟨Z1164,Z6383,Z1164,Z1164⟩,⟨Z2160,(R (R Z7561 u52 52) u116 116),Z2160,Z2160⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z475,(R Z5113 u14 14),Z475,Z475⟩,⟨(R u91 Z1378 91),Z6678,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2379 u102 102),Z7738,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3260⟩,⟨⟨(R u16 Z726 16),Z5404,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1529,(R (R Z7099 u85 85) u104 104),Z1529,Z1529⟩,Z2646,Z3469⟩,⟨⟨(R u91 Z971 91),(R Z5736 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 Z1726 36),(R (R Z7324 u85 85) u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2861,Z3696⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4662 u48 48),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1206,(R (R (R Z6433 u52 52) u85 85) u116 116),Z1206,Z1206⟩,⟨(R u108 Z2250 108),(R Z7596 u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z544 91),(R Z5144 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),(R (R Z6928 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2424,(R (R Z7764 u52 52) u116 116),Z2424,Z2424⟩,Z3303⟩,⟨⟨(R Z771 u80 80),Z5463,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1550,(R Z7150 u104 104),Z1550,Z1550⟩,Z2758,Z3525⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z5850 u48 48),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u36 (R u4 Z1831 4) 36),Z7368,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,(R (R Z2908 u104 104) u116 116),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1065,Z5871,Z1065,Z1065⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z7375 u104 104),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4670 u48 48),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1224 u8 8),(R (R Z6477 u52 52) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2259 108),(R (R Z7607 u85 85) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3166⟩,⟨⟨(R u91 Z558 91),(R Z5163 u14 14),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),(R Z6961 u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2434,(R Z7771 u104 104),Z2434,Z2434⟩,Z3310⟩,⟨⟨(R u16 Z783 16),Z5487,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1560 27),(R (R Z7169 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2774 u38 38),Z3545⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R Z6203 u104 104),Z1108,Z1108⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48),(R Z7499 u85 85),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u72 Z334 72),Z4991,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6555 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z7656 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3195⟩,⟨⟨(R Z642 u14 14),Z5220,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1456,(R (R Z7005 u52 52) u116 116),Z1456,Z1456⟩,⟨Z2558,(R Z7807 u104 104),Z2558,Z2558⟩,Z3352⟩,⟨⟨Z885,Z5587,Z885,Z885⟩,⟨(R u16 Z1616 16),Z7248,(R u16 Z1616 16),(R u16 Z1616 16)⟩,(R Z2803 u102 102),Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,(R (R Z6278 u52 52) u116 116),Z1140,Z1140⟩,⟨(R Z2143 u44 44),(R (R Z7535 u52 52) u116 116),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u1 Z424 1),(R Z5082 u14 14),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1351,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1351,Z1351⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R (R Z7708 u52 52) u104 104) u116 116),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3219⟩,⟨⟨Z707,Z5341,Z707,Z707⟩,⟨Z1509,Z7051,Z1509,Z1509⟩,⟨(R Z2593 u116 116),(R (R Z7845 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3412⟩,⟨⟨Z926,(R Z5689 u48 48),Z926,Z926⟩,⟨(R Z1657 u80 80),(R (R Z7279 u52 52) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2841,Z3652⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4297,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1180,(R Z6405 u85 85),Z1180,Z1180⟩,⟨(R Z2194 u44 44),(R (R (R Z7574 u52 52) u85 85) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z485 u14 14),(R Z5124 u14 14),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1383 91),Z6706,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,(R Z7745 u104 104),Z2401,Z2401⟩,Z3266⟩,⟨⟨(R u16 Z732 16),Z5432,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1535,Z7128,Z1535,Z1535⟩,(R u37 Z2712 37),Z3491⟩,⟨⟨(R u91 Z982 91),Z5749,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1762 u100 100),(R (R Z7339 u52 52) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2869,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R (R Z5938 u52 52) u116 116),Z1095,Z1095⟩,⟨(R u101 Z1897 101),Z7386,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4910 u14 14),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u72 Z1233 72),Z6509,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2268 108),(R (R Z7611 u85 85) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3175⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R (R Z5175 u14 14) u48 48),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u91 Z1423 91),Z6972,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2473 108),(R Z7775 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3314⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R Z5493 u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R u91 Z1584 91),Z7185,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2779 u38 38),Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,Z6222,Z1112,Z1112⟩,⟨(R u121 Z2100 121),Z7513,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u72 Z382 72),Z5053,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6571 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R Z7664 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3199⟩,⟨⟨Z648,Z5257,Z648,Z648⟩,⟨Z1483,(R (R (R Z7012 u52 52) u104 104) u116 116),Z1483,Z1483⟩,⟨Z2573,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2573,Z2573⟩,Z3372⟩,⟨⟨Z904,Z5595,Z904,Z904⟩,⟨(R u16 Z1622 16),Z7254,(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2808,Z3604⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1146 u85 85),Z6289,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2148,(R (R (R Z7542 u52 52) u104 104) u116 116),Z2148,Z2148⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z443 65),(R Z5090 u14 14),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1357,(R Z6622 u104 104),Z1357,Z1357⟩,⟨Z2365,(R (R Z7727 u52 52) u116 116),Z2365,Z2365⟩,Z3245⟩,⟨⟨Z717,Z5369,Z717,Z717⟩,⟨Z1518,(R Z7082 u85 85),Z1518,Z1518⟩,Z2633,Z3420⟩,⟨⟨Z931,Z5721,Z931,Z931⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7288 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2853,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4355,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1184,(R Z6414 u85 85),Z1184,Z1184⟩,⟨(R u108 Z2201 108),(R Z7586 u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z506,(R Z5134 u14 14),Z506,Z506⟩,⟨(R u91 Z1388 91),(R Z6909 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2406 u39 39) u48 48),(R (R Z7755 u52 52) u116 116),(R (R Z2406 u39 39) u48 48),(R (R Z2406 u39 39) u48 48)⟩,Z3273⟩,⟨⟨Z761,Z5452,Z761,Z761⟩,⟨Z1541,Z7134,Z1541,Z1541⟩,(R u101 Z2732 101),Z3508⟩,⟨⟨(R Z1011 u52 52),(R Z5798 u48 48),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1813 u100 100),(R Z7354 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2879,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1099,(R (R Z6153 u52 52) u116 116),Z1099,Z1099⟩,⟨(R u101 Z1903 101),(R (R Z7394 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z298 u102 102),Z4952,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u72 Z1241 72),Z6525,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R (R Z7628 u52 52) u85 85) u116 116),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3181⟩,⟨⟨(R u108 Z595 108),(R Z5181 u14 14),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1427 91),(R (R Z6988 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),Z7788,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3319⟩,⟨⟨(R u1 Z840 1),Z5506,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1591 91),(R (R Z7211 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2784,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1132,Z6250,Z1132,Z1132⟩,⟨Z2112,Z7522,Z2112,Z2112⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R Z5067 u14 14),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1324,(R (R Z6587 u52 52) u116 116),Z1324,Z1324⟩,⟨(R u101 Z2317 101),(R (R Z7682 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3203⟩,⟨⟨Z668,(R Z5297 u48 48),Z668,Z668⟩,⟨(R Z1498 u85 85),(R (R Z7027 u52 52) u116 116),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2585,(R Z7816 u104 104),Z2585,Z2585⟩,Z3378⟩,⟨⟨Z911,Z5604,Z911,Z911⟩,⟨Z1641,(R (R Z7261 u52 52) u116 116),Z1641,Z1641⟩,(R Z2829 u39 39),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4138 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,Z6366,Z1151,Z1151⟩,⟨(R u108 Z2156 108),(R (R Z7553 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z459,(R Z5099 u14 14),Z459,Z459⟩,⟨(R u27 Z1368 27),(R (R Z6660 u52 52) u116 116),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2374,Z7735,Z2374,Z2374⟩,Z3257⟩,⟨⟨(R Z721 u80 80),(R Z5400 u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1526 u14 14),(R Z7096 u85 85),(R Z1526 u14 14),(R Z1526 u14 14)⟩,(R Z2642 u116 116),Z3446⟩,⟨⟨Z935,(R Z5732 u48 48),Z935,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7316 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2857,Z3691⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),(R Z4657 u48 48),(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨(R Z1200 u85 85),(R Z6425 u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2209,(R (R (R Z7593 u52 52) u85 85) u116 116),Z2209,Z2209⟩,(R u121 Z3137 121)⟩,⟨⟨Z510,(R Z5139 u14 14),Z510,Z510⟩,⟨(R u91 Z1392 91),Z6914,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,Z7760,Z2418,Z2418⟩,Z3282⟩,⟨⟨Z766,Z5460,Z766,Z766⟩,⟨Z1546,(R Z7146 u104 104),Z1546,Z1546⟩,(R Z2748 u85 85),Z3519⟩,⟨⟨(R Z1037 u116 116),(R Z5847 u48 48),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u36 Z1819 36),(R Z7362 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2894,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,Z6190,Z1103,Z1103⟩,⟨(R u101 Z1997 101),(R Z7492 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4959 u48 48),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u72 Z1247 72),(R Z6540 u104 104),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u37 Z2278 37),(R (R Z7639 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3188⟩,⟨⟨Z634,(R Z5192 u14 14),Z634,Z634⟩,⟨Z1446,Z6996,Z1446,Z1446⟩,⟨(R u121 Z2532 121),(R Z7803 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3327⟩,⟨⟨(R u65 Z866 65),Z5538,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),(R (R (R Z7223 u52 52) u85 85) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2794,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3879,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1136,(R Z6264 u104 104),Z1136,Z1136⟩,⟨Z2137,(R (R Z7527 u52 52) u116 116),Z2137,Z2137⟩,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z408 1),(R Z5075 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R Z6608 u104 104),Z1345,Z1345⟩,⟨Z2329,(R (R Z7693 u52 52) u116 116),Z2329,Z2329⟩,Z3208⟩,⟨⟨Z703,Z5315,Z703,Z703⟩,⟨Z1502,(R (R Z7033 u52 52) u116 116),Z1502,Z1502⟩,⟨(R Z2589 u116 116),(R (R Z7837 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3385⟩,⟨⟨Z918,(R Z5637 u48 48),Z918,Z918⟩,⟨(R Z1653 u80 80),(R (R (R Z7268 u52 52) u104 104) u116 116),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2834,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4195,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1167,(R (R Z6385 u52 52) u116 116),Z1167,Z1167⟩,⟨Z2161,(R (R Z7562 u52 52) u116 116),Z2161,Z2161⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R Z480 u14 14),(R Z5115 u14 14),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1379 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),Z7739,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3262⟩,⟨⟨(R u16 Z727 16),Z5414,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1530,(R (R (R Z7103 u52 52) u85 85) u116 116),Z1530,Z1530⟩,Z2700,Z3470⟩,⟨⟨(R u91 Z973 91),(R Z5737 u48 48),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),(R (R (R Z7328 u52 52) u85 85) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2862,Z3707⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4665 u48 48),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1208,(R (R (R Z6434 u52 52) u85 85) u116 116),Z1208,Z1208⟩,⟨(R u108 Z2252 108),(R (R Z7597 u85 85) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z550 91),(R Z5145 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z6929,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,(R (R Z7765 u52 52) u116 116),Z2427,Z2427⟩,Z3304⟩,⟨⟨(R Z772 u80 80),(R Z5474 u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1551,(R (R Z7159 u52 52) u116 116),Z1551,Z1551⟩,Z2762,Z3536⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R Z5851 u48 48),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z7371 u104 104),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R (R Z2910 u104 104) u116 116),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1066,Z5872,Z1066,Z1066⟩,⟨(R u101 Z1894 101),(R Z7376 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2925 57)⟩,⟨⟨Z247,(R Z4671 u48 48),Z247,Z247⟩,⟨(R Z1225 u8 8),(R (R Z6478 u52 52) u116 116),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2261 108),(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3172⟩,⟨⟨Z560,(R (R Z5165 u14 14) u48 48),Z560,Z560⟩,⟨(R u27 Z1403 27),(R Z6962 u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2462 108),(R (R (R Z7772 u52 52) u104 104) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3311⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z5490 u48 48),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u27 Z1564 27),Z7178,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2776 u38 38),Z3546⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1109,(R Z6204 u104 104),Z1109,Z1109⟩,⟨(R u57 Z2067 57),(R Z7504 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u72 Z335 72),Z5011,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6556 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),(R Z7661 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3196⟩,⟨⟨(R Z643 u14 14),Z5221,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1469,Z7007,Z1469,Z1469⟩,⟨Z2560,(R (R (R Z7808 u52 52) u104 104) u116 116),Z2560,Z2560⟩,Z3353⟩,⟨⟨Z894,Z5590,Z894,Z894⟩,⟨(R u16 Z1618 16),(R Z7249 u104 104),(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R Z2804 u102 102),Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1141,(R (R Z6280 u52 52) u116 116),Z1141,Z1141⟩,⟨(R u108 Z2144 108),Z7536,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z434 65),(R Z5084 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R (R (R Z6615 u52 52) u104 104) u116 116),Z1353,Z1353⟩,⟨(R (R (R Z2355 u14 14) u38 38) u48 48),(R (R Z7719 u52 52) u116 116),(R (R (R Z2355 u14 14) u38 38) u48 48),(R (R (R Z2355 u14 14) u38 38) u48 48)⟩,Z3233⟩,⟨⟨Z714,(R Z5345 u48 48),Z714,Z714⟩,⟨Z1511,Z7058,Z1511,Z1511⟩,⟨Z2594,Z7847,Z2594,Z2594⟩,Z3413⟩,⟨⟨Z927,(R Z5692 u48 48),Z927,Z927⟩,⟨(R Z1658 u80 80),(R (R Z7283 u52 52) u116 116),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2843,Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4299,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1181,(R Z6410 u85 85),Z1181,Z1181⟩,⟨Z2196,(R Z7579 u85 85),Z2196,Z2196⟩,(R Z3100 u116 116)⟩,⟨⟨Z491,(R Z5125 u14 14),Z491,Z491⟩,⟨(R u91 Z1384 91),Z6891,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2403 u39 39) u48 48),(R Z7746 u104 104),(R (R Z2403 u39 39) u48 48),(R (R Z2403 u39 39) u48 48)⟩,Z3268⟩,⟨⟨(R u16 Z733 16),Z5441,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1536,(R Z7129 u104 104),Z1536,Z1536⟩,(R u37 Z2714 37),Z3493⟩,⟨⟨Z985,Z5750,Z985,Z985⟩,⟨(R Z1763 u102 102),(R (R Z7349 u52 52) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2873,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3816,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1096,(R Z6070 u104 104),Z1096,Z1096⟩,⟨(R u101 Z1898 101),(R (R Z7388 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u72 Z284 72),(R (R Z4914 u14 14) u48 48),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u72 Z1235 72),Z6514,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R (R Z7619 u52 52) u85 85) u116 116),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3178⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R (R Z5176 u14 14) u48 48),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u91 Z1424 91),(R Z6974 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7783 u52 52) u116 116),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3315⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),Z5503,(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48)⟩,⟨(R u91 Z1585 91),Z7186,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2780,Z3551⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,Z6224,Z1113,Z1113⟩,⟨(R u121 Z2102 121),(R (R Z7518 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),(R Z5058 u14 14),(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6572 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R Z7665 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3200⟩,⟨⟨Z660,(R Z5261 u48 48),Z660,Z660⟩,⟨(R Z1494 u85 85),(R Z7013 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2574,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2574,Z2574⟩,Z3373⟩,⟨⟨Z906,Z5596,Z906,Z906⟩,⟨(R u16 Z1626 16),Z7255,(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2810,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4127 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,(R Z6349 u85 85),Z1148,Z1148⟩,⟨Z2150,(R Z7543 u104 104),Z2150,Z2150⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z447 65),(R Z5091 u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R Z6624 u104 104),Z1358,Z1358⟩,⟨Z2367,(R (R Z7728 u52 52) u116 116),Z2367,Z2367⟩,Z3246⟩,⟨⟨(R Z718 u80 80),Z5371,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1521 u14 14),Z7085,(R Z1521 u14 14),(R Z1521 u14 14)⟩,Z2636,Z3441⟩,⟨⟨Z932,Z5724,Z932,Z932⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7289 u52 52) u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2854,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4424,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R (R Z6417 u85 85) u104 104),Z1194,Z1194⟩,⟨(R u108 Z2203 108),(R Z7588 u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z507,(R Z5135 u14 14),Z507,Z507⟩,⟨(R u91 Z1389 91),Z6911,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2407 u39 39) u48 48),Z7756,(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,Z3275⟩,⟨⟨Z763,Z5453,Z763,Z763⟩,⟨Z1542,Z7135,Z1542,Z1542⟩,(R u101 Z2734 101),Z3510⟩,⟨⟨Z1016,Z5813,Z1016,Z1016⟩,⟨(R Z1814 u100 100),Z7357,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2881 u52 52),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1100,(R (R Z6154 u52 52) u116 116),Z1100,Z1100⟩,⟨(R (R u101 Z1904 101) u102 102),Z7396,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u121 Z2935 121)⟩,⟨⟨Z300,Z4953,Z300,Z300⟩,⟨(R u72 Z1243 72),Z6534,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R (R Z7629 u52 52) u85 85) u116 116),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3183⟩,⟨⟨(R u108 Z607 108),(R Z5185 u14 14),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1428 91),Z6990,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2519 121),(R (R Z7791 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3321⟩,⟨⟨(R u1 Z842 1),Z5507,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1592 91),Z7213,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2786,Z3570⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1133,Z6254,Z1133,Z1133⟩,⟨Z2117,(R Z7523 u104 104),Z2117,Z2117⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R Z5069 u14 14),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨Z1329,(R (R Z6588 u52 52) u116 116),Z1329,Z1329⟩,⟨(R u101 Z2320 101),(R (R Z7683 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3204⟩,⟨⟨Z669,Z5309,Z669,Z669⟩,⟨(R Z1499 u85 85),Z7028,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2586,(R Z7817 u104 104),Z2586,Z2586⟩,Z3380⟩,⟨⟨Z913,Z5606,Z913,Z913⟩,⟨Z1643,Z7262,Z1643,Z1643⟩,(R Z2830 u39 39),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4142 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1152,(R Z6369 u104 104),Z1152,Z1152⟩,⟨(R u108 Z2157 108),Z7555,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z462,(R Z5100 u14 14),Z462,Z462⟩,⟨(R u27 Z1369 27),(R (R Z6673 u52 52) u116 116),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2376 u102 102),Z7736,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3258⟩,⟨⟨(R Z723 u80 80),(R Z5401 u48 48),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1527,(R Z7097 u85 85),Z1527,Z1527⟩,(R Z2644 u116 116),Z3447⟩,⟨⟨Z936,(R Z5734 u48 48),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7322 u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2858,Z3692⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),(R Z4658 u48 48),(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1201,(R Z6429 u85 85),Z1201,Z1201⟩,⟨Z2214,(R Z7594 u85 85),Z2214,Z2214⟩,(R u121 Z3138 121)⟩,⟨⟨Z511,(R (R Z5141 u14 14) u48 48),Z511,Z511⟩,⟨(R u91 Z1393 91),Z6916,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,Z7761,Z2420,Z2420⟩,Z3294⟩,⟨⟨Z768,Z5461,Z768,Z768⟩,⟨Z1547,(R Z7147 u104 104),Z1547,Z1547⟩,Z2753,Z3521⟩,⟨⟨(R (R Z1038 u68 68) u116 116),(R Z5848 u48 48),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u36 (R u4 Z1822 4) 36),(R (R Z7366 u52 52) u116 116),(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,Z2900,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,Z6194,Z1104,Z1104⟩,⟨(R u101 Z1998 101),(R (R Z7493 u85 85) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z326 u39 39),Z4962,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1249,Z6550,Z1249,Z1249⟩,⟨(R u37 Z2281 37),(R Z7644 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3192⟩,⟨⟨Z637,Z5210,Z637,Z637⟩,⟨Z1447,(R (R Z6997 u52 52) u116 116),Z1447,Z1447⟩,⟨Z2537,(R (R (R Z7804 u52 52) u104 104) u116 116),Z2537,Z2537⟩,Z3339⟩,⟨⟨(R u65 Z872 65),(R Z5568 u48 48),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1603,(R Z7230 u104 104),Z1603,Z1603⟩,Z2797,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3880,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1137,Z6270,Z1137,Z1137⟩,⟨(R Z2138 u44 44),Z7528,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z411 1),(R Z5076 u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1347,(R Z6609 u104 104),Z1347,Z1347⟩,⟨(R (R Z2350 u38 38) u48 48),Z7695,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3209⟩,⟨⟨Z704,Z5316,Z704,Z704⟩,⟨Z1504,(R Z7045 u104 104),Z1504,Z1504⟩,⟨(R Z2590 u116 116),(R (R Z7838 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3386⟩,⟨⟨Z922,Z5649,Z922,Z922⟩,⟨Z1654,(R Z7269 u104 104),Z1654,Z1654⟩,Z2837,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4227 u48 48),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1169,(R (R Z6386 u52 52) u116 116),Z1169,Z1169⟩,⟨Z2162,(R (R Z7563 u52 52) u116 116),Z2162,Z2162⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z481 u14 14),(R Z5116 u14 14),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1380 91),(R (R Z6693 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),(R Z7742 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3263⟩,⟨⟨(R u16 Z728 16),Z5422,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1531,(R Z7110 u104 104),Z1531,Z1531⟩,(R u37 Z2703 37),Z3472⟩,⟨⟨(R u91 Z977 91),Z5739,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z7330 u85 85),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2863,Z3710⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z4666 u48 48),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1210,(R Z6438 u85 85),Z1210,Z1210⟩,⟨(R u108 Z2253 108),(R (R (R Z7601 u52 52) u85 85) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z554 91),(R Z5146 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),(R Z6951 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2429,Z7766,Z2429,Z2429⟩,Z3305⟩,⟨⟨(R Z773 u80 80),Z5477,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1552,(R (R Z7163 u52 52) u116 116),Z1552,Z1552⟩,Z2764,Z3538⟩,⟨⟨Z1044,(R Z5852 u48 48),Z1044,Z1044⟩,⟨(R u37 Z1882 37),(R Z7372 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z2911 u104 104) u116 116),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1067,Z5918,Z1067,Z1067⟩,⟨(R u101 Z1895 101),(R (R Z7384 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4905 u14 14),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R Z1227 u8 8),Z6494,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2262 108),(R (R Z7609 u85 85) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3173⟩,⟨⟨Z565,(R (R Z5172 u14 14) u48 48),Z565,Z565⟩,⟨(R u91 Z1421 91),(R (R Z6963 u85 85) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2464,(R Z7773 u104 104),Z2464,Z2464⟩,Z3312⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R Z5491 u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48)⟩,⟨(R u27 Z1571 27),(R Z7180 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2777 u38 38),Z3547⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,Z6214,Z1110,Z1110⟩,⟨(R u121 Z2093 121),(R (R Z7508 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u72 Z336 72),(R Z5038 u48 48),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6558,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),(R Z7662 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3197⟩,⟨⟨Z644,Z5236,Z644,Z644⟩,⟨Z1470,(R Z7010 u104 104),Z1470,Z1470⟩,⟨(R Z2563 u52 52),(R Z7809 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3355⟩,⟨⟨Z898,(R Z5591 u48 48),Z898,Z898⟩,⟨(R u16 Z1620 16),Z7252,(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R Z2805 u102 102),Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4063,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1143 u85 85),Z6282,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z2145 108),(R Z7540 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z437 65),(R Z5088 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R (R (R Z6616 u52 52) u104 104) u116 116),Z1355,Z1355⟩,⟨Z2358,Z7721,Z2358,Z2358⟩,Z3234⟩,⟨⟨Z715,Z5352,Z715,Z715⟩,⟨Z1513,(R Z7060 u104 104),Z1513,Z1513⟩,⟨(R Z2618 u52 52),(R (R Z7849 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3415⟩,⟨⟨Z929,Z5704,Z929,Z929⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7284,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2845,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4327,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1182,(R Z6411 u85 85),Z1182,Z1182⟩,⟨(R u108 Z2197 108),(R (R (R Z7584 u52 52) u85 85) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3105⟩,⟨⟨Z497,(R Z5127 u14 14),Z497,Z497⟩,⟨(R u91 Z1385 91),(R Z6893 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2404 u39 39) u48 48),(R Z7747 u104 104),(R (R Z2404 u39 39) u48 48),(R (R Z2404 u39 39) u48 48)⟩,Z3269⟩,⟨⟨(R u16 Z734 16),Z5442,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1538,Z7132,Z1538,Z1538⟩,(R u37 Z2716 37),Z3495⟩,⟨⟨Z989,Z5751,Z989,Z989⟩,⟨Z1765,Z7351,Z1765,Z1765⟩,Z2874,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3817,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1097,(R Z6072 u104 104),Z1097,Z1097⟩,⟨(R u101 Z1901 101),(R (R Z7392 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u72 Z285 72),Z4937,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1237 72),(R (R Z6517 u52 52) u116 116),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R (R Z7623 u52 52) u85 85) u116 116),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3179⟩,⟨⟨(R u16 Z577 16),(R (R Z5177 u14 14) u48 48),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1425 91),Z6982,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),Z7784,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3316⟩,⟨⟨Z830,Z5504,Z830,Z830⟩,⟨(R u91 Z1586 91),Z7205,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2781,Z3564⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z6241 u85 85),Z1114,Z1114⟩,⟨(R u121 Z2106 121),Z7519,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R Z5061 u14 14),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6585 u52 52) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R (R Z7674 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3201⟩,⟨⟨Z665,Z5264,Z665,Z665⟩,⟨(R Z1495 u85 85),(R Z7014 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2577,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2577,Z2577⟩,Z3375⟩,⟨⟨Z907,Z5600,Z907,Z907⟩,⟨Z1628,Z7256,Z1628,Z1628⟩,Z2824,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4130 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1149,Z6357,Z1149,Z1149⟩,⟨(R u108 Z2154 108),(R Z7544 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z450 65),(R (R Z5095 u14 14) u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1362 27),Z6654,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2368,(R (R Z7729 u52 52) u116 116),Z2368,Z2368⟩,Z3251⟩,⟨⟨(R Z719 u80 80),(R Z5397 u48 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1524 u14 14),(R Z7087 u104 104),(R Z1524 u14 14),(R Z1524 u14 14)⟩,Z2639,Z3443⟩,⟨⟨Z933,(R Z5725 u48 48),Z933,Z933⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7291,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2855,Z3689⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4526 u48 48),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1195 u85 85),(R (R Z6419 u85 85) u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2205 108),(R (R Z7589 u85 85) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z508,(R Z5136 u14 14),Z508,Z508⟩,⟨(R u91 Z1390 91),Z6912,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2408 u39 39),Z7757,(R Z2408 u39 39),(R Z2408 u39 39)⟩,Z3277⟩,⟨⟨Z764,Z5455,Z764,Z764⟩,⟨Z1544,Z7136,Z1544,Z1544⟩,(R u101 Z2738 101),Z3512⟩,⟨⟨Z1026,(R Z5819 u48 48),Z1026,Z1026⟩,⟨(R Z1815 u100 100),(R (R Z7358 u52 52) u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2887,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1101,(R (R Z6156 u52 52) u116 116),Z1101,Z1101⟩,⟨(R u101 Z1995 101),(R Z7490 u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4955,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u72 Z1244 72),Z6536,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z7631 u85 85),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3186⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z5189 u14 14),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1429 91),Z6992,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2525 121),(R (R Z7792 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3325⟩,⟨⟨(R u1 Z849 1),Z5508,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1596 91),(R Z7217 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2790,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,Z6257,Z1134,Z1134⟩,⟨Z2135,Z7525,Z2135,Z2135⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R Z5072 u14 14),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨Z1330,Z6593,Z1330,Z1330⟩,⟨(R u101 Z2322 101),(R (R Z7684 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3206⟩,⟨⟨Z670,Z5312,Z670,Z670⟩,⟨Z1500,(R (R Z7031 u52 52) u116 116),Z1500,Z1500⟩,⟨Z2587,(R (R Z7833 u52 52) u116 116),Z2587,Z2587⟩,Z3382⟩,⟨⟨Z914,Z5607,Z914,Z914⟩,⟨Z1647,(R Z7266 u104 104),Z1647,Z1647⟩,(R Z2831 u39 39),Z3632⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4146 u14 14),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1158,(R Z6370 u104 104),Z1158,Z1158⟩,⟨(R u108 Z2158 108),(R (R Z7557 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z469,(R Z5101 u14 14),Z469,Z469⟩,⟨(R u27 Z1377 27),(R (R Z6674 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u102 102),(R (R Z7737 u52 52) u116 116),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3259⟩,⟨⟨Z724,(R Z5402 u48 48),Z724,Z724⟩,⟨Z1528,(R Z7098 u85 85),Z1528,Z1528⟩,(R Z2645 u116 116),Z3449⟩,⟨⟨(R u27 Z941 27),(R Z5735 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,(R Z7323 u85 85),Z1712,Z1712⟩,Z2859,Z3694⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4659 u48 48),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1202,(R Z6430 u85 85),Z1202,Z1202⟩,⟨Z2222,(R Z7595 u85 85),Z2222,Z2222⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z531 27),(R Z5142 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,(R Z6924 u104 104),Z1394,Z1394⟩,⟨Z2421,(R (R Z7763 u52 52) u116 116),Z2421,Z2421⟩,Z3297⟩,⟨⟨Z770,Z5462,Z770,Z770⟩,⟨Z1548,(R (R (R Z7148 u52 52) u104 104) u116 116),Z1548,Z1548⟩,Z2755,Z3524⟩,⟨⟨(R (R Z1039 u68 68) u116 116),(R Z5849 u48 48),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u36 (R u4 Z1825 4) 36),Z7367,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,(R (R Z2906 u104 104) u116 116),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z6198,Z1105,Z1105⟩,⟨(R u101 Z1999 101),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u72 Z331 72),Z4970,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1254,(R (R Z6553 u52 52) u116 116),Z1254,Z1254⟩,⟨(R u37 Z2285 37),(R (R Z7648 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3193⟩,⟨⟨(R Z639 u14 14),Z5211,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1449,Z6999,Z1449,Z1449⟩,⟨Z2541,(R Z7805 u104 104),Z2541,Z2541⟩,Z3341⟩,⟨⟨(R Z878 u85 85),(R Z5571 u48 48),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,Z7238,Z1606,Z1606⟩,(R Z2800 u102 102),Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1138,Z6273,Z1138,Z1138⟩,⟨(R Z2139 u44 44),Z7529,(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z415 1),(R Z5077 u14 14),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1349,(R Z6612 u104 104),Z1349,Z1349⟩,⟨(R (R (R Z2351 u14 14) u38 38) u48 48),(R (R Z7701 u52 52) u116 116),(R (R (R Z2351 u14 14) u38 38) u48 48),(R (R (R Z2351 u14 14) u38 38) u48 48)⟩,Z3210⟩,⟨⟨Z705,(R Z5320 u48 48),Z705,Z705⟩,⟨Z1505,(R (R Z7049 u52 52) u116 116),Z1505,Z1505⟩,⟨(R Z2591 u116 116),(R (R Z7843 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3388⟩,⟨⟨Z924,Z5659,Z924,Z924⟩,⟨(R Z1655 u80 80),(R Z7270 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2839,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4263,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1170,(R (R Z6388 u52 52) u116 116),Z1170,Z1170⟩,⟨Z2168,Z7565,Z2168,Z2168⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z482 u14 14),(R (R Z5120 u14 14) u48 48),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1381 91),(R (R Z6696 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R Z7743 u104 104),Z2382,Z2382⟩,Z3264⟩,⟨⟨(R u16 Z729 16),(R Z5424 u48 48),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1533,Z7118,Z1533,Z1533⟩,(R u37 Z2708 37),Z3475⟩,⟨⟨(R u91 Z979 91),Z5747,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1760 u100 100) u102 102),Z7333,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2867,Z3715⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4667 u48 48),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1219,Z6456,Z1219,Z1219⟩,⟨(R u108 Z2255 108),(R Z7602 u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z555 91),(R Z5147 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),(R (R Z6955 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2430,Z7768,Z2430,Z2430⟩,Z3306⟩,⟨⟨(R Z774 u80 80),Z5478,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1554 27),(R (R Z7167 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2766,Z3539⟩,⟨⟨Z1053,Z5869,Z1053,Z1053⟩,⟨(R u37 Z1883 37),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2917 57),Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26626 ok26626)
