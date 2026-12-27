import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s42229 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 8117450185926272122912) (lf 57349)) (node (lf 55528894308389) (lf 139649252048936) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 9372026945722454507560) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 990890335318802468) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812293645844612) (lf 3162443) (lf 8781713149551467921500) (lf 900812293645844612)) (node (lf 4094009381) (lf 125359358771296) (lf 4094009381) (lf 4094009381)) (node (lf 1504262754990153742) (lf 9297996781644673400884) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 17248952557) (lf 8781289765007005958152) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429642887) (lf 12483387450) (lf 14429642887) (lf 14429642887)) (node (lf 11363464596172608782372) (lf 8486276978811053899804) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 68725718605853) (lf 9372081019704308629600) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816699) (lf 8781343810401557757964) (lf 17114816699) (lf 17114816699))) (node (node (lf 52229017165839) (lf 1135023663659057236) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026781) (lf 8264925058224903012382) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101321377) (lf 1153019920293822476) (lf 15101321377) (lf 15101321377)) (node (lf 70927023808577) (lf 8707709957593427836942) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1204359) (lf 3293473) (lf 8117414159328276348964) (lf 1204359)) (node (lf 125905424130181) (lf 105564793733166) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557171361) (lf 8264979109117012951084) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104127639781) (lf 1153024870713393212) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171471) (lf 3293533) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 6862891440528599253016) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241820755) (lf 1080973874617516096) (lf 6241820755) (lf 6241820755)) (node (lf 2056403) (lf 8707583853505326350344) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501156891) (lf 864776899690758172) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515687) (lf 7896044218846057807900) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 1112466082901360648) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672121417788) (lf 9445471633052583362572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014032031887) (lf 117657945423896) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 9297933724652820332584) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162520133) (lf 990869991333789710) (lf 59930162520133) (lf 59930162520133)) (node (lf 116061638501487749844697152) (lf 9445795893325266255886) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 13221568645) (lf 3260721) (lf 9445732855025110859812) (lf 13221568645)) (node (lf 15503532199) (lf 131953878499386) (lf 15503532199) (lf 15503532199)) (node (lf 125908377215173) (lf 8265096202707324796972) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438291535) (lf 1071977664975962163) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (node (lf 131403384938639) (lf 9150539907251877609496) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134423) (lf 1080987069293920352) (lf 14430134423) (lf 14430134423)) (node (lf 16980549861) (lf 8117450172732132589576) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237069837) (lf 1008898684836642856) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543145) (lf 9150539909450900865052) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664121374) (lf 1112511162878771208) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664395965) (lf 8707863078881247084556) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 35736342732825) (lf 125354795368476) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138605) (lf 7822284270745919422504) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008066820260004) (lf 1112496870435356698) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141303956119745) (lf 8191201130125690634266) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11208351879) (lf 3178813) (lf 8781713131959281877052) (lf 11208351879)) (node (lf 101166412513444) (lf 15436677222) (lf 101166412513444) (lf 101166412513444)) (node (lf 1646729) (lf 9372062976718496792620) (lf 1646729) (lf 1646729)) (node (lf 1144046262788341934) (lf 6051162634893771505672) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 810733705035399300) (lf 3539325) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1369129474180087848) (lf 7084306414808068325404) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1549304248956256280) (lf 8855464092651374805076) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1056889) (lf 5903597691702104670220) (lf 1056889) (lf 1056889))) (node (node (lf 121506572230797) (lf 837768496066019380) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 1144036915530088606) (lf 1112477078286237708) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358756543) (lf 6936696425724523053070) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123708011454621) (lf 138549069316126) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 9298113868637915480104) (lf 1564735) (lf 1564735)) (node (lf 7584129065) (lf 1112496870838009888) (lf 7584129065) (lf 7584129065)) (node (lf 3211529) (lf 8781713113267584204826) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3277083) (lf 9445615759235775758368) (lf 155655)) (node (lf 88255274414891845003001860) (lf 105564659515436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592317) (lf 7084333445201925619756) (lf 4362592317) (lf 4362592317)) (node (lf 1941613) (lf 1153019921904435236) (lf 1941613) (lf 1941613))) (node (node (lf 1155211) (lf 3293515) (lf 9445795937305731367006) (lf 1155211)) (node (lf 7315365933) (lf 139653010145376) (lf 7315365933) (lf 7315365933)) (node (lf 1966280) (lf 8265006138411358617658) (lf 1966280) (lf 1966280)) (node (lf 1007667) (lf 6936669400828223897608) (lf 1007667) (lf 1007667))) (node (node (lf 3825410057) (lf 15033524320) (lf 3825410057) (lf 3825410057)) (node (lf 12685090997) (lf 9371720694350722990108) (lf 12685090997) (lf 12685090997)) (node (lf 68725718556701) (lf 9150666050922397696102) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 7231844329804901122060) (lf 2072701) (lf 2072701))) (node (node (lf 86440483642843358226989070) (lf 1135043454868357240) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723570860085) (lf 1080973872335814686) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474209) (lf 806232303759261710) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590897) (lf 8191237152325639897102) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1335443) (lf 3227941) (lf 9445579732637779984420) (lf 1335443)) (node (lf 6641602578041397330052) (lf 136351119769646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 9371783753541599313964) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057823917) (lf 1112510067393658948) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1216014783430770703) (lf 3277151) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 129754989961380) (lf 6420241640352802766872) (lf 129754989961380) (lf 129754989961380)) (node (lf 12544308438262509879364) (lf 9298167925027583557696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1728691) (lf 7231862342004387381256) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 1008892087766876188) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 9150422815860589019164) (lf 1466535) (lf 1466535)) (node (lf 1008927827197329564) (lf 1112473779482869768) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224768189) (lf 8707709956493916209164) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122608365592719) (lf 136349643374616) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899919622172) (lf 8264925063722461151272) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7852564549) (lf 1112518859862933518) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002305) (lf 7231844337501482516506) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1351813) (lf 3391797) (lf 8117450201319434911804) (lf 1351813)) (node (lf 15503581351) (lf 116561118134336) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276696404100) (lf 8855401020266358947884) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 110621361574202983892762670) (lf 1153057309057876060) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14295441555) (lf 3342703) (lf 14295441555) (lf 14295441555)) (node (lf 130853629116558) (lf 9150593950447406153752) (lf 130853629116558) (lf 130853629116558)) (node (lf 8120885333) (lf 1080989268317175908) (lf 8120885333) (lf 8120885333)) (node (lf 16443547829) (lf 9445615746041636225032) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384602653) (lf 837764098019508268) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639529) (lf 8855446047466539712540) (lf 8120639529) (lf 8120639529)) (node (lf 123710025195679) (lf 1071931485487259656) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872513900345000124) (lf 9445795892225754628108) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10625756950164884652056) (lf 139648446742556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472877) (lf 9150449844055423057960) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820014244) (lf 999897533902471194) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 9482770506747171569856) (lf 8117450182627737239578) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1122313) (lf 3350935) (lf 8707854102468317904964) (lf 1122313)) (node (lf 3959808045) (lf 17047289982) (lf 3959808045) (lf 3959808045)) (node (lf 876623) (lf 1026930677881012270) (lf 876623) (lf 876623)) (node (lf 70926084202605) (lf 8190984947447971807240) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 954862087519223940) (lf 3441023) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1369155863667130408) (lf 8412471988117571960860) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 6376087579) (lf 9298239993616737894484) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 8117206980551277395980) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832378013) (lf 1080966174479351866) (lf 14832378013) (lf 14832378013)) (node (lf 94905178124558541550665754) (lf 900812295054360606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051105) (lf 1112492471449255948) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881521099734106334) (lf 8707583856803861233678) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8265006124671624773784) (lf 98967321215016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 8412724196293774934056) (lf 8523358271) (lf 8523358271)) (node (lf 1621357445350457384) (lf 999897534305124384) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3326217) (lf 7231862355198526914592) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3490077) (lf 9445723845626832846880) (lf 548883)) (node (lf 125905424130211) (lf 123156845821996) (lf 125905424130211) (lf 125905424130211)) (node (lf 8657575997) (lf 9150368781461153497132) (lf 8657575997) (lf 8657575997)) (node (lf 13429788193594314408036) (lf 1112510066856788028) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 147336437276676) (lf 3178841) (lf 147336437276676) (lf 147336437276676)) (node (lf 7315234853) (lf 138553901154406) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 954873084648259642) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 8707556831907562078216) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 16644137080) (lf 12416458905) (lf 12416458905)) (node (lf 16443220149) (lf 8855220867485170778140) (lf 16443220149) (lf 16443220149)) (node (lf 12839492372788973043740) (lf 9372063014101892137072) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492573) (lf 8781370831999322030092) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 105014166282395) (lf 86871619387416) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977645) (lf 9150666011339979096094) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 846754799298174990) (lf 15504023779) (lf 15504023779)) (node (lf 70926889525313) (lf 8191345238716696985614) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 8781532974780047196196) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 105565196386356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901280) (lf 9150449846254446313516) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1080994218402152620) (lf 1071964470836232243) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95668115988618) (lf 3514795) (lf 95668115988618) (lf 95668115988618)) (node (lf 1433647) (lf 8264916047727113371672) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 9298239982621621616704) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131061) (lf 8781388844198808289288) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618172539944263818) (lf 1134992877333479452) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023615) (lf 9150449837458353291292) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 846775145363636232) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 8191237151226128269324) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627843104910) (lf 92369446043676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187757) (lf 9297942731852075089960) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497681093) (lf 1152999578522771470) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358772929) (lf 8781370839695903424538) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 9445615774628938547260) (lf 1006706695)) (node (lf 2751766537) (lf 131954281152576) (lf 2751766537) (lf 2751766537)) (node (lf 15503794311) (lf 9150593961442522431532) (lf 15503794311) (lf 15503794311)) (node (lf 132507192058031) (lf 1153043562411065438) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147990681) (lf 3252619) (lf 12147990681) (lf 12147990681)) (node (lf 7583686701) (lf 900806797361922076) (lf 7583686701) (lf 7583686701)) (node (lf 8120885273) (lf 1117024662405972080) (lf 8120885273) (lf 8120885273)) (node (lf 974951) (lf 9445723832432693313544) (lf 974951) (lf 974951))) (node (node (lf 10805813403) (lf 1116987274916986924) (lf 10805813403) (lf 10805813403)) (node (lf 16711622837) (lf 8855464061865049227292) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 1153019920025387016) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089087) (lf 6936669404126758780942) (lf 2089087) (lf 2089087))) (node (node (lf 88521357631641) (lf 102265185058846) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971869) (lf 1035937876733116456) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108016365720846502) (lf 1153006175592538138) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162371) (lf 9445615755937240875034) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188972293469052934) (lf 3522881) (lf 8781650085962545086532) (lf 1188972293469052934)) (node (lf 1342130966965370924) (lf 126458065109076) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1486246157188972610) (lf 8855392014166615818286) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8657969263) (lf 5682236760618164142088) (lf 8657969263) (lf 8657969263))) (node (node (lf 10268893331) (lf 3309953) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 9297915703657241051164) (lf 483379) (lf 483379)) (node (lf 14832853147) (lf 9150666042126304673878) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 9445372553860781031436) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684861581) (lf 1116998270033264704) (lf 12684861581) (lf 12684861581)) (node (lf 855787295844221082) (lf 6420241643651337650206) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838173) (lf 1112510063635562508) (lf 8657838173) (lf 8657838173)) (node (lf 9408965512754617893054) (lf 7231862345302922264590) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 116559507521576) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 9371954888128416448552) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 1112518861070893088) (lf 7449976939) (lf 7449976939)) (node (lf 3260685) (lf 8781388857392947822624) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 8781713116566119088160) (lf 1138821)) (node (lf 99517413531813) (lf 138550008840236) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241696) (lf 8855247897879028072492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314358828) (lf 1062952878165819452) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 774704907278172292) (lf 3178845) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538124849165) (lf 138555109113976) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 9150539925943575281722) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 6936696422425988169736) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 774704907143184412) (lf 1269787) (lf 1269787)) (node (lf 417815) (lf 9297969746852769595420) (lf 417815) (lf 417815)) (node (lf 123709890977949) (lf 135800021213210) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 8117306059743079727116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606352326799) (lf 98966247473176) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311917) (lf 8264916056523206393896) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772442787) (lf 882783600276701198) (lf 15772442787) (lf 15772442787)) (node (lf 70926620958785) (lf 8707863079980758712334) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 8781641061171104284708) (lf 4630814725)) (node (lf 6912598055) (lf 138550545711156) (lf 6912598055) (lf 6912598055)) (node (lf 1459221260487139394) (lf 1080973873275338796) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1957999) (lf 999920075568562268) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3244397) (lf 5570256915) (lf 5570256915)) (node (lf 909359) (lf 8264979098121896673304) (lf 909359) (lf 909359)) (node (lf 1098999269653364932) (lf 1080980472224153684) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980582645) (lf 8191201120230085984264) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888236557) (lf 783718703467708456) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 1080973872201596956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 1112496869227397128) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653501) (lf 8191345237617185357836) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 35736342749213) (lf 13423050780) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021045) (lf 8855274917277769089064) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079461) (lf 1112477079225761818) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224686305) (lf 8781388854094412939290) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 9445723861019995635772) (lf 10134560903)) (node (lf 335881) (lf 14228717652) (lf 335881) (lf 335881)) (node (lf 15436677254) (lf 9150666019036560490540) (lf 15436677254) (lf 15436677254)) (node (lf 140203773452463) (lf 1153051258992459884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670937) (lf 3375485) (lf 14295670937) (lf 14295670937)) (node (lf 4362444841) (lf 9371657643955939688476) (lf 4362444841) (lf 4362444841)) (node (lf 8120967193) (lf 8265105231896812109908) (lf 8120967193) (lf 8120967193)) (node (lf 2023655) (lf 8781713103371979554824) (lf 2023655) (lf 2023655))) (node (node (lf 10537361549) (lf 109962840858670) (lf 10537361549) (lf 10537361549)) (node (lf 12416524441) (lf 9150620974244193681436) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621479638) (lf 1112467182681440268) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 115457138711704186634616894) (lf 8707556835206096961550) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123705863954585) (lf 117658348077086) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401697948) (lf 8265096200508301541416) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121098343) (lf 846764694902824992) (lf 8121098343) (lf 8121098343)) (node (lf 3326211) (lf 9445723842328297963546) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92919001325701) (lf 3227973) (lf 9445804930211334963268) (lf 92919001325701)) (node (lf 368677) (lf 139652204838996) (lf 368677) (lf 368677)) (node (lf 15705260170) (lf 9298276001523035996206) (lf 15705260170) (lf 15705260170)) (node (lf 1056881) (lf 7231763262812585050120) (lf 1056881) (lf 1056881))) (node (node (lf 10671546515) (lf 11543863340) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 6862963500321660567580) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 9298240000213807661152) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 7231817308207136849932) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939724) (lf 131954818244720) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1126004372998078618) (lf 8264916051025648255006) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321437) (lf 1112518859728715788) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841377) (lf 9445471634152094990350) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15235080355) (lf 126455112319016) (lf 15235080355) (lf 15235080355)) (node (lf 17114341567) (lf 8855473075661373751336) (lf 17114341567) (lf 17114341567)) (node (lf 876643) (lf 1153057305031344160) (lf 876643) (lf 876643)) (node (lf 3211535) (lf 8191201133424225517600) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 8191237162221244547104) (lf 155653)) (node (lf 55528894341157) (lf 95669054717996) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 9298275998224501112872) (lf 17114325167) (lf 17114325167)) (node (lf 16040943843) (lf 1062947929356861476) (lf 16040943843) (lf 16040943843))) (node (node (lf 7379454317793297612932) (lf 3195211) (lf 9445795936206219739228) (lf 7379454317793297612932)) (node (lf 3020201997) (lf 131956428636256) (lf 3020201997) (lf 3020201997)) (node (lf 16175079625) (lf 8265006135112823734324) (lf 16175079625) (lf 16175079625)) (node (lf 140753663541484) (lf 9445372551661757775880) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1253401) (lf 12886040640) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 8855211860285916020764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057749) (lf 8855473108646722584676) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 9445426597056309575692) (lf 16846250171) (lf 16846250171))) (node (node (lf 52228882915343) (lf 1117015862219309152) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311931) (lf 7084387480700872769566) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490593) (lf 693632411363393550) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023743073) (lf 8781496933888400261134) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1335431) (lf 3326241) (lf 8191201135623248773156) (lf 1335431)) (node (lf 99517413499013) (lf 13423198254) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728417) (lf 8855274919476792344620) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307900350637) (lf 1153024867290767420) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1215997190170861574) (lf 3342685) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130303739076749) (lf 7822176175558769311768) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933445) (lf 1117002671636545600) (lf 5704933445) (lf 5704933445)) (node (lf 2056371) (lf 8781370829800298774536) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426366930962) (lf 109961632899100) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515671) (lf 8264979100320919928860) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 806222407751811080) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852565098911132447113276) (lf 7231970430594467725324) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606218076303) (lf 123155503644696) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570745373) (lf 9371720700947792756776) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 1112510063769780238) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002361) (lf 9445804900524521013262) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1155205) (lf 3309873) (lf 8781713118765142343716) (lf 1155205)) (node (lf 11745419427) (lf 136351925076026) (lf 11745419427) (lf 11745419427)) (node (lf 125358554284229) (lf 9150539918246993887276) (lf 125358554284229) (lf 125358554284229)) (node (lf 110620845065368920025317422) (lf 1071977669606621276) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 3260783) (lf 14161240211) (lf 14161240211)) (node (lf 131404458745999) (lf 8265105198911463276568) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038103) (lf 1117015866312949856) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 8191237149027105013768) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569883) (lf 1080956278874701864) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543129) (lf 8265105201110486532124) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424395685918) (lf 1062947927477813256) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104127525053) (lf 8781650055176219508748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53330676293661) (lf 131951865233436) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138589) (lf 7896071247040891846696) (lf 106115557138589) (lf 106115557138589)) (node (lf 1062975421309026468) (lf 990876586591281178) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141303419248833) (lf 8707709964190497603610) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1171591) (lf 3277117) (lf 9445795918614033694780) (lf 1171591)) (node (lf 92919873962120) (lf 16107765872) (lf 92919873962120) (lf 92919873962120)) (node (lf 13490495625) (lf 9372080991117006307372) (lf 13490495625) (lf 13490495625)) (node (lf 1144045712696983726) (lf 6936606350433440595976) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954848893111255172) (lf 3359103) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11216124835161132335144) (lf 900812294920142876) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1794139) (lf 9298185950421209350228) (lf 1794139) (lf 1794139)) (node (lf 991289) (lf 6051171644292049518604) (lf 991289) (lf 991289))) (node (node (lf 121508719730843) (lf 864793392365174842) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124059) (lf 9372062967922403770396) (lf 4094124059) (lf 4094124059)) (node (lf 1843297) (lf 806234502648332300) (lf 1843297) (lf 1843297)) (node (lf 140204578824415) (lf 7231844330904412749838) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123708011454617) (lf 139648580960286) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 9371900844932887904296) (lf 4362592315) (lf 4362592315)) (node (lf 8120999977) (lf 990879885126164512) (lf 8120999977) (lf 8120999977)) (node (lf 3227913) (lf 9445795899922336022554) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286727) (lf 3293467) (lf 8191345248612301635616) (lf 286727)) (node (lf 88255274414894044026257412) (lf 13423181868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592289) (lf 900815594528817196) (lf 4362592289) (lf 4362592289)) (node (lf 68727060930661) (lf 882808893070671932) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171595) (lf 3342667) (lf 9445804944504986124382) (lf 1171595)) (node (lf 7315234829) (lf 131956697071716) (lf 7315234829) (lf 7315234829)) (node (lf 1966304) (lf 8855301948771138011194) (lf 1966304) (lf 1966304)) (node (lf 111830139851395718072385586) (lf 7231817306008113594376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 15033172035) (lf 10805780631) (lf 10805780631)) (node (lf 12416622757) (lf 6862972507520915324956) (lf 12416622757) (lf 12416622757)) (node (lf 12839492374438441861204) (lf 9298240003512342544486) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889607277) (lf 8117288045344570212364) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 86441664369572614550765582) (lf 1144050654123114616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064438813) (lf 1117002669354844190) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821409) (lf 1112477078420455438) (lf 17248821409) (lf 17248821409)) (node (lf 70926889590881) (lf 8707745986390446866446) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 729663413244969092) (lf 3309861) (lf 8117450188125295378468) (lf 729663413244969092)) (node (lf 8412526040113757855906) (lf 138550143057966) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595545760) (lf 900825490133614636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104396091565) (lf 999906881429028932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911367) (lf 3293535) (lf 96217938911367) (lf 96217938911367)) (node (lf 129753983254668) (lf 6862963498122637312024) (lf 129753983254668) (lf 129753983254668)) (node (lf 121510330785989) (lf 9371954901322555981888) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 8117306057544056471560) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407194837147) (lf 1035913685531148316) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466519) (lf 9297996768450533867548) (lf 1466519) (lf 1466519)) (node (lf 1135030266232520860) (lf 806232303356608520) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 8781496932788888633356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7010483411371519295630) (lf 138548666662936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714816837451367415836) (lf 8412499016312405999656) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6778560549) (lf 1071934784022142990) (lf 6778560549) (lf 6778560549)) (node (lf 141304358969585) (lf 8117288053041151606810) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1613957) (lf 3424565) (lf 8191237177614407335996) (lf 1613957)) (node (lf 15503515783) (lf 117660629778496) (lf 15503515783) (lf 15503515783)) (node (lf 125358554259588) (lf 9150548925446248644652) (lf 125358554259588) (lf 125358554259588)) (node (lf 132507192090855) (lf 1062971569863491678) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12147990675) (lf 3359091) (lf 12147990675) (lf 12147990675)) (node (lf 130854635823246) (lf 9298167903037351002136) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839167513) (lf 1117018065336205412) (lf 5839167513) (lf 5839167513)) (node (lf 16443416757) (lf 8191345235418162102280) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569869) (lf 864785695783780396) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526453) (lf 9150593952646429409308) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 1071955126732570632) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513899808129212) (lf 9445804899425009385484) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10625756967207516225564) (lf 92369580261406) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472861) (lf 9371810772940340330536) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 1112511164086730778) (lf 1892455) (lf 1892455)) (node (lf 9482770506746634698944) (lf 8191237158922709663770) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740061028098481635332) (lf 3375425) (lf 8781641078763290329156) (lf 9740061028098481635332)) (node (lf 7181033517) (lf 117661971955796) (lf 7181033517) (lf 7181033517)) (node (lf 745539) (lf 1035937877135769646) (lf 745539) (lf 745539)) (node (lf 7584211053) (lf 8707493781512778776584) (lf 7584211053) (lf 7584211053))) (node (node (lf 954862087519273092) (lf 3539327) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1369155863667114024) (lf 8486258964412544385052) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14967087323) (lf 9298276022413756923988) (lf 14967087323) (lf 14967087323)) (node (lf 136905708437688) (lf 8190993956846249820172) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103914654638221) (lf 1116994971498381370) (lf 103914654638221) (lf 103914654638221)) (node (lf 105016045559963) (lf 7822176178857304195102) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838175) (lf 882803942651101196) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106302) (lf 8781370833098833657870) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1008911880453079196) (lf 102265856147496) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341807) (lf 8855446054063609479208) (lf 4228341807) (lf 4228341807)) (node (lf 1621361844068073512) (lf 1112511164489383968) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3178765) (lf 8117306070738196004896) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548899) (lf 3522845) (lf 8707863089876363362336) (lf 548899)) (node (lf 99517413499043) (lf 125355869110316) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862567457) (lf 9297942734051098345516) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429734148749317144620) (lf 999902477677985843) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 147337511018500) (lf 3211609) (lf 147337511018500) (lf 147337511018500)) (node (lf 4094009357) (lf 136355548954736) (lf 4094009357) (lf 4094009357)) (node (lf 14698586323) (lf 1135017069743407162) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 8781343808202534502408) (lf 2007251) (lf 2007251))) (node (node (lf 12416393353) (lf 16912572540) (lf 12416393353) (lf 12416393353)) (node (lf 16443154597) (lf 9150368772665060474908) (lf 16443154597) (lf 16443154597)) (node (lf 12839492374438441811996) (lf 9372081028500401651824) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492541) (lf 9445453618654073847820) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606352326811) (lf 92369177608216) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977629) (lf 6862963506918730334248) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 846775145766289422) (lf 15772459235) (lf 15772459235)) (node (lf 70926889394241) (lf 8707854072781503954958) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 9445615761434799013924) (lf 4630585349)) (node (lf 8412526040113757855876) (lf 116560312827956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 565315) (lf 9298023798844391161900) (lf 565315) (lf 565315)) (node (lf 1135039063399415980) (lf 1071964475467087940) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 783713206178758790) (lf 3309929) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 385063) (lf 8412490000317058220056) (lf 385063) (lf 385063)) (node (lf 14832804037) (lf 9372026958916594040896) (lf 14832804037) (lf 14832804037)) (node (lf 8389566549) (lf 9445471630853560107016) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618171440365453450) (lf 774706006654812190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1368215) (lf 9298023790048298139676) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 882780298319126536) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719069) (lf 8707745985290935238668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627843072142) (lf 94568469331996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187741) (lf 9371729708147047514152) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497681061) (lf 1153019920428040206) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751857) (lf 9445453626350655242266) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 8191345264005464424508) (lf 1543577607)) (node (lf 335909) (lf 136352327729216) (lf 335909) (lf 335909)) (node (lf 15503908999) (lf 9371954890327439704108) (lf 15503908999) (lf 15503908999)) (node (lf 140203907735727) (lf 1153057309192093790) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295474329) (lf 3449251) (lf 14295474329) (lf 14295474329)) (node (lf 4362461225) (lf 7895918118056491204636) (lf 4362461225) (lf 4362461225)) (node (lf 8120967253) (lf 1135039060915486832) (lf 8120967253) (lf 8120967253)) (node (lf 974935) (lf 8707863076682223829000) (lf 974935) (lf 974935))) (node (node (lf 88521223397517) (lf 1135001673426501676) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526441) (lf 9150611967044938924060) (lf 12953526441) (lf 12953526441)) (node (lf 122610245099679) (lf 1152996279988445192) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023726687) (lf 7231817309306648477710) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 106113677910173) (lf 105563719991326) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905906333) (lf 1080973873006903336) (lf 139100905906333) (lf 139100905906333)) (node (lf 7584145509) (lf 1153057304628690970) (lf 7584145509) (lf 7584145509)) (node (lf 3227907) (lf 8191345245313766752282) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188972293469052932) (lf 3547567) (lf 9445732872617296904260) (lf 1188972293469052932)) (node (lf 1342130966965354530) (lf 131955623329876) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1925339) (lf 8855446057362144362542) (lf 1925339) (lf 1925339)) (node (lf 8657969261) (lf 5903597689503081414664) (lf 8657969261) (lf 8657969261))) (node (node (lf 10671562903) (lf 10470121500) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 9371702679952213475356) (lf 417827) (lf 417827)) (node (lf 14967070931) (lf 9372081014206750490710) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 5903651734897633214476) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832345229) (lf 1135012668542779456) (lf 14832345229) (lf 14832345229)) (node (lf 1126004373065261234) (lf 900814494077648926) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510321697) (lf 999897532962947084) (lf 6510321697) (lf 6510321697)) (node (lf 2105473) (lf 8117306060842591354894) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 117659019165736) (lf 303139) (lf 303139)) (node (lf 12953575611) (lf 8486529186987256873000) (lf 12953575611) (lf 12953575611)) (node (lf 7315742819) (lf 1071944679626792992) (lf 7315742819) (lf 7315742819)) (node (lf 3293453) (lf 9445471644047699640352) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 9445795903220870905888) (lf 1204357)) (node (lf 95119098552453) (lf 139649520484396) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691421857) (lf 9297969755648862617644) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507057873125) (lf 1112518862949941308) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 85771370446980) (lf 3195229) (lf 85771370446980) (lf 85771370446980)) (node (lf 59926403915789) (lf 139654620758136) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 9298167921729048674362) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7231844327605877866504) (lf 2023635) (lf 2023635))) (node (node (lf 32437673631771) (lf 783712106397941788) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 7084387479601361141788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766869) (lf 135802302988339) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419804) (lf 8191093036038052151308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122608365609119) (lf 105563317338136) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311901) (lf 8412490009113151242280) (lf 68723839311901) (lf 68723839311901)) (node (lf 1053968771944571042) (lf 1112496869630050318) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70926084087873) (lf 8781650056275731136526) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 9445723847825856102436) (lf 9463472261)) (node (lf 11342766243) (lf 105565599039546) (lf 11342766243) (lf 11342766243)) (node (lf 1459212463387459588) (lf 1117002670294368300) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 69826572574823) (lf 1112511168515915868) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237139) (lf 3260781) (lf 1237139) (lf 1237139)) (node (lf 3154436111) (lf 1135017067461705752) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 1117009269243183188) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 8707709954294892953608) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477275) (lf 837761898996252712) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543157) (lf 1117002669220626460) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664186958) (lf 990890333439754248) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224522429) (lf 8707854071681992327180) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 53328528793629) (lf 116558702215196) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399599773) (lf 9297996775047603634216) (lf 103916399599773) (lf 103916399599773)) (node (lf 130307497435301) (lf 738675004706947098) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304224686273) (lf 9445471640749164757018) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 8707863105269526151228) (lf 11208302727)) (node (lf 92919941079177) (lf 14362935382) (lf 92919941079177) (lf 92919941079177)) (node (lf 15436791942) (lf 9298239971626505338924) (lf 15436791942) (lf 15436791942)) (node (lf 1144046262788374758) (lf 5239505895649074839560) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12147990661) (lf 3391869) (lf 12147990661) (lf 12147990661)) (node (lf 7583670313) (lf 6346436651858344083484) (lf 7583670313) (lf 7583670313)) (node (lf 1549304248956272724) (lf 9150548947436481200212) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2023639) (lf 9445795890026731372552) (lf 2023639) (lf 2023639))) (node (node (lf 12684861595) (lf 1080959577409585198) (lf 12684861595) (lf 12684861595)) (node (lf 16711622825) (lf 9298194926834138529820) (lf 16711622825) (lf 16711622825)) (node (lf 1008928926708973726) (lf 806229005090111500) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304358985967) (lf 8781343811501069385742) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123708011454623) (lf 123155906297886) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401632412) (lf 8486457129393218813992) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7584145449) (lf 882793492458659872) (lf 7584145449) (lf 7584145449)) (node (lf 3547567) (lf 8707863086577828479002) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3260741) (lf 8707863122861712195676) (lf 110512261243017)) (node (lf 499757) (lf 123159664394326) (lf 499757) (lf 499757)) (node (lf 7449862223) (lf 9372080992216517935150) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363565) (lf 8117206978352254140424) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642899) (lf 11678081070) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 7084324429206577840156) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 9372026976508780085344) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 8117261023746805940236) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 136352864755832) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 8855211861385427648542) (lf 1548349) (lf 1548349)) (node (lf 141302345490653) (lf 1071933684510515212) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841345) (lf 7231970431693979353102) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1017911383462019235) (lf 131952670539816) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325103) (lf 9150620980841263448104) (lf 12819325103) (lf 12819325103)) (node (lf 1007723) (lf 846766893926080548) (lf 1007723) (lf 1007723)) (node (lf 3244303) (lf 8707709967489032486944) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 8707745996286051516448) (lf 286725)) (node (lf 88253503491431971867082756) (lf 98967589650476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 9372062974519473537064) (lf 17114325151) (lf 17114325151)) (node (lf 16846282987) (lf 1071946878650048548) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502150) (lf 3244363) (lf 9445804943405474496604) (lf 900812294652502150)) (node (lf 7315234853) (lf 136354475212896) (lf 7315234853) (lf 7315234853)) (node (lf 16107962568) (lf 9298023803242437673012) (lf 16107962568) (lf 16107962568)) (node (lf 1007733) (lf 5903651732698609958920) (lf 1007733) (lf 1007733))) (node (node (lf 1677910025) (lf 1638539) (lf 1677910025) (lf 1677910025)) (node (lf 11363716799950966136882) (lf 9150359765465805717532) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332555767837) (lf 9150621013826612281444) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 6051252709085342334988) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882882575) (lf 1117024658312331376) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504365) (lf 8264979101420431556638) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821469) (lf 806229005224329230) (lf 17248821469) (lf 17248821469)) (node (lf 70927023743041) (lf 9445579720543152078862) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1204363) (lf 3178789) (lf 8707709969688055742500) (lf 1204363)) (node (lf 125906229502117) (lf 123156980039726) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695649) (lf 9150422824656682041388) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104127639725) (lf 1153057306910392380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1216014782356905990) (lf 3162463) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 130304812884109) (lf 8264898033328603856920) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241820741) (lf 8855446067257749012544) (lf 6241820741) (lf 6241820741)) (node (lf 1859795) (lf 9445453616455050592264) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426501148690) (lf 954848892238331932) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023609) (lf 8486340029205837201436) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 1112467182413004808) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792886373586534460) (lf 8117414146134136815628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122608365592731) (lf 125354526933016) (lf 122608365592731) (lf 122608365592731)) (node (lf 95507501207548606221221916) (lf 900815594260381736) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7315693637) (lf 999897533097164814) (lf 7315693637) (lf 7315693637)) (node (lf 141304359002353) (lf 6051252716781923729434) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11074117765) (lf 3326257) (lf 9445795905419894161444) (lf 11074117765)) (node (lf 15503515811) (lf 138550948364346) (lf 15503515811) (lf 15503515811)) (node (lf 116561655931012) (lf 9371900847131911159852) (lf 116561655931012) (lf 116561655931012)) (node (lf 110621361578709332567638062) (lf 1071977665580089436) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10537345171) (lf 3285391) (lf 10537345171) (lf 10537345171)) (node (lf 104465350049934) (lf 9150548914451132366872) (lf 104465350049934) (lf 104465350049934)) (node (lf 1108007568553951382) (lf 1135030264822464608) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 8707745983091911983112) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477261) (lf 1080956277062393896) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120705081) (lf 9371909845535072895004) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195735) (lf 1062924286836965384) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345131228) (lf 9445732841830971326476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53330676293657) (lf 136349911810076) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472885) (lf 8265006128515753967656) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099004218327990436) (lf 1112510064575086618) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 9482770506747171700960) (lf 8781496940485470027802) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1237127) (lf 3309885) (lf 9445804925813288452156) (lf 1237127)) (node (lf 101166412513416) (lf 16644636792) (lf 101166412513416) (lf 101166412513416)) (node (lf 647235) (lf 8855301942174068244526) (lf 647235) (lf 647235)) (node (lf 1974385) (lf 7231754255613330292744) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519273106) (lf 3383707) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1369155862459154472) (lf 7822176177757792567324) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 6376104027) (lf 8855473099850629562452) (lf 6376104027) (lf 6376104027)) (node (lf 140754200477940) (lf 6936615359831718608908) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10805813389) (lf 109963646165050) (lf 10805813389) (lf 10805813389)) (node (lf 8254890043) (lf 9372080982320913285148) (lf 8254890043) (lf 8254890043)) (node (lf 6510338141) (lf 1112479277309526028) (lf 6510338141) (lf 6510338141)) (node (lf 140204578824383) (lf 8117288046444081840142) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 864779649745649816) (lf 94569274638376) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 8265105207707556298792) (lf 4362592303) (lf 4362592303)) (node (lf 8121098281) (lf 990890335050367008) (lf 8121098281) (lf 8121098281)) (node (lf 3260681) (lf 9445804907121590779930) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3326235) (lf 8707854082677108604960) (lf 548871)) (node (lf 95119098552483) (lf 116559775957036) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362575929) (lf 8264925065921484406828) (lf 4362575929) (lf 4362575929)) (node (lf 68727060930605) (lf 990895278289027123) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1269899) (lf 3359055) (lf 9445804952201567518828) (lf 1269899)) (node (lf 4094009381) (lf 136354743648356) (lf 4094009381) (lf 4094009381)) (node (lf 16107962568) (lf 9150449853951027707962) (lf 16107962568) (lf 16107962568)) (node (lf 2023669) (lf 8117261021547782684680) (lf 2023669) (lf 2023669))) (node (node (lf 10268893321) (lf 15301959780) (lf 10268893321) (lf 10268893321)) (node (lf 12685058213) (lf 7084333436405832597532) (lf 12685058213) (lf 12685058213)) (node (lf 12839366271999406669852) (lf 9298276032309361573990) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727732019293) (lf 8191075021639542636556) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88521357615255) (lf 1144052853146370172) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 8412670147600688250910) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 738668407637180430) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590849) (lf 8781532962685419290638) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1089541) (lf 3326245) (lf 8191237164420267802660) (lf 1089541)) (node (lf 8412490009117514285188) (lf 139649654702126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151776) (lf 7896071249239915102252) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139104127590573) (lf 1062957276212330564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86871016292486) (lf 3318163) (lf 86871016292486) (lf 86871016292486)) (node (lf 129754989961356) (lf 7084324427007554584600) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832804051) (lf 8855464081656258527296) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 8191093033839028895752) (lf 8389599349) (lf 8389599349))) (node (node (lf 6862900449933387776138) (lf 1080949681804935196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564839) (lf 9371783744745506291740) (lf 1564839) (lf 1564839)) (node (lf 1135028616763703452) (lf 1112477078017802248) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180221) (lf 9445579719443640451084) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191075032088930599054) (lf 139648178307096) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899516968988) (lf 8855220874082240544808) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 64328745918533) (lf 1071955127135223822) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358969569) (lf 8191075029336124031002) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 8707746011679214305340) (lf 13221798021)) (node (lf 1384489) (lf 123158187999296) (lf 1384489) (lf 1384489)) (node (lf 15503909065) (lf 9371909854331165917228) (lf 15503909065) (lf 15503909065)) (node (lf 140203907735787) (lf 1112518865231642718) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295670931) (lf 3391859) (lf 14295670931) (lf 14295670931)) (node (lf 1071961176664227982) (lf 9150666008041444212760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967255) (lf 1080990367828803686) (lf 8120967255) (lf 8120967255)) (node (lf 991351) (lf 8707854069482969071624) (lf 991351) (lf 991351))) (node (node (lf 10478020867438799962124) (lf 109962706640940) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12416622761) (lf 9298167905236374257692) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 1112519958971924488) (lf 123710025162911) (lf 123710025162911)) (node (lf 9335178535360133824700) (lf 5903651735997144842254) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10625756967207516225560) (lf 94568603549726) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103915996946589) (lf 1008916278968844328) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040911075) (lf 1062947928685772826) (lf 16040911075) (lf 16040911075)) (node (lf 9482770504547611443392) (lf 8707745992987516633114) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1188963496369373188) (lf 3408193) (lf 9445723865418042146884) (lf 1188963496369373188)) (node (lf 1342104577880981538) (lf 123159530176596) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 876611) (lf 1080973873409556526) (lf 876611) (lf 876611)) (node (lf 8657969263) (lf 8781280757807751200776) (lf 8657969263) (lf 8657969263))) (node (node (lf 2080579607) (lf 3178881) (lf 2080579607) (lf 2080579607)) (node (lf 1466419) (lf 8855193845887406506012) (lf 1466419) (lf 1466419)) (node (lf 14832853203) (lf 8855446079352376918102) (lf 14832853203) (lf 14832853203)) (node (lf 140754200477880) (lf 8707502790911056789516) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121506840682637) (lf 1135009370007896122) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001528627387) (lf 8264898036627138740254) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510338081) (lf 1112496869495832588) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099733975230) (lf 9445453619753585475598) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1008911880453079192) (lf 105564391079976) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 9150593959243499175976) (lf 4228341791) (lf 4228341791)) (node (lf 1621361844068057128) (lf 1062937480237834272) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3195149) (lf 8191093047033168429088) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 9518817198302440767492) (lf 3408159) (lf 8781650066171335786528) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 131952938975276) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362543137) (lf 6862999537914772619308) (lf 4362543137) (lf 4362543137)) (node (lf 13429788193594314407980) (lf 999902483382517820) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 147337511141389) (lf 3227993) (lf 147337511141389) (lf 147337511141389)) (node (lf 7315365933) (lf 138554572243056) (lf 7315365933) (lf 7315365933)) (node (lf 14295916691) (lf 8412670162993851039802) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 9445426594857286320136) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349897) (lf 17046790270) (lf 101715631349897) (lf 101715631349897)) (node (lf 9002857885867424759972) (lf 6862999529118679597084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890978005) (lf 9372081032898448162936) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889361469) (lf 6936714439023520940044) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88521357582479) (lf 94568200896536) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311925) (lf 900814494748737576) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 882783596854009870) (lf 15772475619) (lf 15772475619)) (node (lf 70926621089889) (lf 8781641049076476379150) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 2483134469) (lf 3260715) (lf 8191345250811324891172) (lf 2483134469)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 811075) (lf 9371810775139363586092) (lf 811075) (lf 811075)) (node (lf 1135037413930598572) (lf 1153029268759904324) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 9150359763266782461976) (lf 516143) (lf 516143)) (node (lf 16443482325) (lf 9298276011418640646208) (lf 16443482325) (lf 16443482325)) (node (lf 8389566517) (lf 7231970428395444469768) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539877081226) (lf 109961767116830) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023591) (lf 9371810766343270563868) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 882803942382665736) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719037) (lf 8781532961585907662860) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140077751713934) (lf 95667980976156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472891) (lf 8855247895680004816936) (lf 139101174472891) (lf 139101174472891)) (node (lf 125909316706469) (lf 720660606197432346) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224751841) (lf 7231862351899992031258) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 8707854098070271393852) (lf 2617319431)) (node (lf 2751766537) (lf 138551351017536) (lf 2751766537) (lf 2751766537)) (node (lf 15436792008) (lf 9371972904725949218860) (lf 15436792008) (lf 15436792008)) (node (lf 131407411994799) (lf 1071986461069115443) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12147957893) (lf 3187075) (lf 12147957893) (lf 12147957893)) (node (lf 7583686697) (lf 8264852999531353325596) (lf 7583686697) (lf 7583686697)) (node (lf 6510256153) (lf 1144046260170244208) (lf 6510256153) (lf 6510256153)) (node (lf 2040055) (lf 8781650052977196253192) (lf 2040055) (lf 2040055))) (node (node (lf 103914654638235) (lf 1144008872681259052) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526425) (lf 9298185919634883772444) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612319) (lf 1153057303420731400) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634747998) (lf 8117261024846317568014) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 123705863954589) (lf 13423067166) (lf 123705863954589) (lf 123705863954589)) (node (lf 7084401006900703232156) (lf 1117002670025932840) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8121016421) (lf 806234503990509600) (lf 8121016421) (lf 8121016421)) (node (lf 3252619) (lf 8707854079378573721626) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325703) (lf 3178821) (lf 8781713136357328388164) (lf 92919001325703)) (node (lf 1342130966965370914) (lf 136353669906516) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794187) (lf 9150593962542034059310) (lf 1794187) (lf 1794187)) (node (lf 925805) (lf 6051171642093026263048) (lf 925805) (lf 925805))) (node (node (lf 10268893319) (lf 10604339230) (lf 10268893319) (lf 10268893319)) (node (lf 417811) (lf 6420241642551826022428) (lf 417811) (lf 417811)) (node (lf 16846151899) (lf 9298185957018279116896) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 6051225687487578062860) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832607389) (lf 1144019867797536832) (lf 14832607389) (lf 14832607389)) (node (lf 9224227824150620029082) (lf 7822194193255813709854) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313249) (lf 1112511163147206668) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841401) (lf 8707601871202370748430) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11208532131) (lf 123156577386536) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 8855464068462118993960) (lf 12953575599) (lf 12953575599)) (node (lf 893035) (lf 1153009474127421472) (lf 893035) (lf 893035)) (node (lf 3326221) (lf 7231970441589584003104) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 9445804910420125663264) (lf 1335429)) (node (lf 125905692598437) (lf 98967723868206) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744829) (lf 7084387488397454164012) (lf 141300197744829) (lf 141300197744829)) (node (lf 139104396091627) (lf 1071960072789655603) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 94567463469188) (lf 3244381) (lf 94567463469188) (lf 94567463469188)) (node (lf 59927477723149) (lf 139654889193596) (lf 59927477723149) (lf 59927477723149)) (node (lf 981902380739747986) (lf 9298276008120105762874) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023603) (lf 8117288043145546956808) (lf 2023603) (lf 2023603))) (node (node (lf 10404224882845128286226) (lf 810733704162213916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515699) (lf 900822190524940316) (lf 1515699) (lf 1515699)) (node (lf 139103053766813) (lf 135805658841139) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 8707601870102859120652) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87421577519247) (lf 13423018008) (lf 87421577519247) (lf 87421577519247)) (node (lf 33538661785629) (lf 8855211866882985787432) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 990869989521514510) (lf 1876069) (lf 1876069)) (node (lf 116061638510497148122693696) (lf 9445732842930482954254) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1122437) (lf 3211569) (lf 8707863092075386617892) (lf 1122437)) (node (lf 11745435815) (lf 116560715481146) (lf 11745435815) (lf 11745435815)) (node (lf 1459221259480481796) (lf 1144024268058640428) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 69826572574767) (lf 1062970470351863900) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 3309933) (lf 1269907) (lf 1269907)) (node (lf 7449468943) (lf 7896161310237346398232) (lf 7449468943) (lf 7449468943)) (node (lf 6376054867) (lf 1117010368754810966) (lf 6376054867) (lf 6376054867)) (node (lf 16712114389) (lf 8781496930589865377800) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129505521691) (lf 864783496760524840) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639449) (lf 1135017067730141212) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 1112510063367127048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 8781641047976964751372) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342749209) (lf 117658213859356) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021037) (lf 9371783751342576058408) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705543946405) (lf 846761396367941658) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304224555201) (lf 7231970438291049119770) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1122439) (lf 3440955) (lf 8781650081564498575420) (lf 1122439)) (node (lf 101716168319113) (lf 15034024032) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646789) (lf 9372026947921477763116) (lf 1646789) (lf 1646789)) (node (lf 1080995317913796782) (lf 5682227753418909384712) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295474309) (lf 3416479) (lf 14295474309) (lf 14295474309)) (node (lf 7583834157) (lf 6420223628153316507676) (lf 7583834157) (lf 7583834157)) (node (lf 1549291054145634328) (lf 8412724220483030745172) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2039929) (lf 9445804897225986129928) (lf 2039929) (lf 2039929))) (node (node (lf 14832345243) (lf 1116988374428614702) (lf 14832345243) (lf 14832345243)) (node (lf 16711622809) (lf 9150666010240467468316) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479582) (lf 1112473779751305228) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304358887647) (lf 9445426598155821203470) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677893785) (lf 131951999451166) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298010295745849426076) (lf 8855392010868080934952) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8121016361) (lf 882803943993278496) (lf 8121016361) (lf 8121016361)) (node (lf 3383707) (lf 8781650062872800903194) (lf 3383707) (lf 3383707)))) (node (node (node (lf 756688309476966532) (lf 3293509) (lf 8781650099156684619868) (lf 756688309476966532)) (node (lf 368653) (lf 136353804124246) (lf 368653) (lf 368653)) (node (lf 6375989263) (lf 7084387492795500675124) (lf 6375989263) (lf 6375989263)) (node (lf 16175194349) (lf 8190993954647226564616) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546503) (lf 11677491246) (lf 10671546503) (lf 10671546503)) (node (lf 1466515) (lf 900814493943431196) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 9298276029010826690656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816747) (lf 8191048000041778364428) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022454287) (lf 1080980468130512980) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026805) (lf 9150359766565317345310) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025212065) (lf 1071955127001006092) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808625) (lf 8117414147233648443406) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 9150666016837537234984) (lf 12819325087) (lf 12819325087)) (node (lf 16040960235) (lf 882803944261713956) (lf 16040960235) (lf 16040960235)) (node (lf 3260687) (lf 8781496943784004911136) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548869) (lf 3244315) (lf 8781532972581023940640) (lf 548869)) (node (lf 88255274378863047984037892) (lf 102266124582956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 9372080988917983051816) (lf 1581121) (lf 1581121)) (node (lf 1126030764565946594) (lf 1071955128611618852) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 900812294652502148) (lf 3260747) (lf 8781713150650979549278) (lf 900812294652502148)) (node (lf 4094009357) (lf 138553498501216) (lf 4094009357) (lf 4094009357)) (node (lf 1835208) (lf 9298167918430513791028) (lf 1835208) (lf 1835208)) (node (lf 958515) (lf 6051225685288554807304) (lf 958515) (lf 958515))) (node (node (lf 2214797321) (lf 14228217940) (lf 2214797321) (lf 2214797321)) (node (lf 11363716797751741530148) (lf 9297933718055750565916) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057693) (lf 9150666049822886068324) (lf 68725987057693) (lf 68725987057693)) (node (lf 9372081034554964132026) (lf 6936696424625011425292) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52231030431759) (lf 1135039056821846128) (lf 52231030431759) (lf 52231030431759)) (node (lf 33539064504349) (lf 900825489194090526) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101304993) (lf 720654009127665678) (lf 15101304993) (lf 15101304993)) (node (lf 70927023611969) (lf 8117450176030667472910) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335435) (lf 3195173) (lf 8781496945983028166692) (lf 1335435)) (node (lf 125906229436549) (lf 131953073193006) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118368) (lf 9297996777246626889772) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139104396091621) (lf 990899682174271556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1216014783430647814) (lf 3211615) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103365704188044) (lf 9150341748868272947224) (lf 103365704188044) (lf 103365704188044)) (node (lf 7852499029) (lf 9150593972437638709312) (lf 7852499029) (lf 7852499029)) (node (lf 1859763) (lf 6936714436824497684488) (lf 1859763) (lf 1859763))) (node (node (lf 87421711769747) (lf 963856091493089308) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564851) (lf 8855274910680699322396) (lf 1564851) (lf 1564851)) (node (lf 1135030266232520916) (lf 806229004821676040) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224768237) (lf 8191201122429109239820) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606218043535) (lf 131951596797976) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899919687724) (lf 7822203205952626606120) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7315693605) (lf 1062947927880466446) (lf 7315693605) (lf 7315693605)) (node (lf 141304359002337) (lf 6936696432321592819738) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 9445804912619148918820) (lf 13221601413)) (node (lf 11745419399) (lf 13423345728) (lf 11745419399) (lf 11745419399)) (node (lf 125357748953220) (lf 8265105209906579554348) (lf 125357748953220) (lf 125357748953220)) (node (lf 110621361578709332299202606) (lf 1112519964609069148) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12147957907) (lf 3309935) (lf 12147957907) (lf 12147957907)) (node (lf 130854635823270) (lf 8855446045267516456984) (lf 130854635823270) (lf 130854635823270)) (node (lf 6510272597) (lf 1035953272043389028) (lf 6510272597) (lf 6510272597)) (node (lf 16443547861) (lf 8781532959386884407304) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129505521677) (lf 783720902490964012) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825541145) (lf 8412724189696705167388) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862875) (lf 1112518859460280328) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131196) (lf 8781713105571002810380) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625612834976808796184) (lf 138548935098396) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557073053) (lf 8855301938875533361192) (lf 106115557073053) (lf 106115557073053)) (node (lf 9003074083391570215076) (lf 999883785980239898) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 9482770506747171700928) (lf 9445579727140221845530) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1368199) (lf 3326269) (lf 8191345268403510935620) (lf 1368199)) (node (lf 101166412497032) (lf 16913072252) (lf 101166412497032) (lf 101166412497032)) (node (lf 745551) (lf 9150449847353957941294) (lf 745551) (lf 745551)) (node (lf 7584211053) (lf 8117197971152999383048) (lf 7584211053) (lf 7584211053))) (node (node (lf 954862087250788484) (lf 3408255) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1369155863667130412) (lf 8264898035527627112476) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 6241869851) (lf 9150666041026793046100) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 7231763265011608305676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684894365) (lf 954865384912748602) (lf 12684894365) (lf 12684894365)) (node (lf 8254873627) (lf 6346436652957855711262) (lf 8254873627) (lf 8254873627)) (node (lf 70925010329693) (lf 846775145632071692) (lf 70925010329693) (lf 70925010329693)) (node (lf 140203773386943) (lf 8191075022739054264334) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1008894837821505688) (lf 95668786282536) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592287) (lf 9150548923247225389096) (lf 4362592287) (lf 4362592287)) (node (lf 1621361844068073572) (lf 1112510064977739808) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3293449) (lf 6936714450018637217824) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3440925) (lf 8781641058972081029152) (lf 286739)) (node (lf 99517145063587) (lf 117659287601196) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362575905) (lf 8855220876281263800364) (lf 4362575905) (lf 4362575905)) (node (lf 68726792429613) (lf 990895284127760444) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 136354877866086) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 9298023806540972556346) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 8191047997842755108872) (lf 2056437) (lf 2056437))) (node (node (lf 10805780617) (lf 16107266160) (lf 10805780617) (lf 10805780617)) (node (lf 134702859460773) (lf 8264925057125391384604) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441861148) (lf 9298276037806919712880) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727731888189) (lf 8707583855704349605900) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 88521357615247) (lf 85772107743256) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860061) (lf 9150539910550412492830) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859683) (lf 806234502782550030) (lf 1859683) (lf 1859683)) (node (lf 70926889525345) (lf 9445615749340171108366) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 872488965) (lf 3162411) (lf 8707745998485074772004) (lf 872488965)) (node (lf 8412526037914533249156) (lf 102266661453876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119008) (lf 8855301941074556616748) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1135039063399416036) (lf 1112518863486812228) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95667109314694) (lf 3342687) (lf 95667109314694) (lf 95667109314694)) (node (lf 1062952877763625100) (lf 7822194189957278826520) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916741) (lf 9150666030031676768320) (lf 14295916741) (lf 14295916741)) (node (lf 8121131093) (lf 8707601867903835865096) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043492070650799079562) (lf 1116978478823964700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564823) (lf 8855301932278463594524) (lf 1564823) (lf 1564823)) (node (lf 1135030266232471708) (lf 806234502379896840) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067049149) (lf 8117450174931155845132) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8191210140627843104918) (lf 86871887822876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187765) (lf 9150368779262130241576) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162274341) (lf 1112519959374577678) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358969537) (lf 8707583863400931000346) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1105927) (lf 3522869) (lf 8781532987974186729532) (lf 1105927)) (node (lf 335911) (lf 125357211287616) (lf 335911) (lf 335911)) (node (lf 14430052487) (lf 8855446056262632734764) (lf 14430052487) (lf 14430052487)) (node (lf 132507192090799) (lf 1071978764487606323) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537345157) (lf 3424627) (lf 10537345157) (lf 10537345157)) (node (lf 3154485289) (lf 6862900449926877265948) (lf 3154485289) (lf 3154485289)) (node (lf 6510272537) (lf 1117019164847833190) (lf 6510272537) (lf 6510272537)) (node (lf 1040503) (lf 8781641045777941495816) (lf 1040503) (lf 1040503))) (node (node (lf 10478164998020239958042) (lf 1080958477897957420) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12416622745) (lf 9371954881531346681884) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 1152996279987888136) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872510601273245884) (lf 6051225688587089690638) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10625756967207516209176) (lf 95668115193886) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971885) (lf 1026930677478359080) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040911015) (lf 1071941381091909658) (lf 16040911015) (lf 16040911015)) (node (lf 9482761497348356702400) (lf 8781532969282489057306) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1188972292462395396) (lf 3440961) (lf 8707863109667572662340) (lf 1188972292462395396)) (node (lf 1342130966160048162) (lf 125358553464916) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 876635) (lf 1117002670428586030) (lf 876635) (lf 876635)) (node (lf 925807) (lf 9445363544462503018504) (lf 925807) (lf 925807))) (node (node (lf 5838725143) (lf 3211649) (lf 5838725143) (lf 5838725143)) (node (lf 434227) (lf 9150341751067296202780) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 9150593984532266614870) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 8781289767206029213708) (lf 8523849851) (lf 8523849851))) (node (node (lf 121508719763613) (lf 1080969473014235200) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393243) (lf 8412471989217083588638) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329633) (lf 990890333708189708) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881518900173848766) (lf 6936714440123032567822) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1008911880453062808) (lf 13423149096) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341883) (lf 9298167911833444024360) (lf 8523341883) (lf 8523341883)) (node (lf 1925227) (lf 1062947929088426016) (lf 1925227) (lf 1925227)) (node (lf 3244301) (lf 8707601881097975398432) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 9445732852826087604256) (lf 1106053)) (node (lf 125906229436579) (lf 136350985551916) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575969) (lf 7084360466799689891884) (lf 8657575969) (lf 8657575969)) (node (lf 13429788191944845590572) (lf 1112511166368432188) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206988891270258692) (lf 3277145) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315234829) (lf 139654083887216) (lf 7315234829) (lf 7315234829)) (node (lf 14698602707) (lf 8486457139288823463994) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 6051252706886319079432) (lf 2056439) (lf 2056439))) (node (node (lf 828750302635278472) (lf 756690508633669660) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516147) (lf 7084360458003596869660) (lf 516147) (lf 516147)) (node (lf 139103322218715) (lf 135799215906830) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 7231862344203410636812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014166282383) (lf 95667712540696) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221912093) (lf 7822194198753371848744) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 882803942785318926) (lf 15504007331) (lf 15504007331)) (node (lf 70926621089857) (lf 9445723835731228196878) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 8707854084876131860516) (lf 4630618117)) (node (lf 3154452519) (lf 131953475846196) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 963880282963492908) (lf 1613893) (lf 1613893)) (node (lf 1135039063399366828) (lf 1153057307447263300) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1812127763) (lf 3195245) (lf 1812127763) (lf 1812127763)) (node (lf 385039) (lf 7084387477402337886232) (lf 385039) (lf 385039)) (node (lf 16443416773) (lf 9372062987713613070400) (lf 16443416773) (lf 16443416773)) (node (lf 7852564533) (lf 8117414143935113560072) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286173) (lf 774711504212951080) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 1035937875927810076) (lf 2023575) (lf 2023575)) (node (lf 69825498701855) (lf 882780301741817864) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653533) (lf 9445615748240659480588) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1318945) (lf 105563585773596) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 7822257249148155150376) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081079493) (lf 806232304564568090) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751809) (lf 8707601877799440515098) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 8781641074365243818044) (lf 9597689991)) (node (lf 466985) (lf 139650862661696) (lf 466985) (lf 466985)) (node (lf 14362935430) (lf 9150620983040286703660) (lf 14362935430) (lf 14362935430)) (node (lf 140203773485231) (lf 1112519965682810988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295441541) (lf 3219847) (lf 14295441541) (lf 14295441541)) (node (lf 7583834159) (lf 8412426952121298173980) (lf 7583834159) (lf 7583834159)) (node (lf 8120868889) (lf 1135043458961997944) (lf 8120868889) (lf 8120868889)) (node (lf 2089207) (lf 9445732839631948070920) (lf 2089207) (lf 2089207))) (node (node (lf 121506840682651) (lf 864786795295408174) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 8855473069064303984668) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 806222408020246540) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634747966) (lf 8191048001141289992206) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 106113677910169) (lf 116558836432926) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697964) (lf 7896161319033439420456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040425) (lf 1112479278651703328) (lf 6913040425) (lf 6913040425)) (node (lf 3318163) (lf 8781641055673546145818) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370119) (lf 3195205) (lf 9445795923012080205892) (lf 110511187370119)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (node (lf 1925259) (lf 9150666020136072118318) (lf 1925259) (lf 1925259)) (node (lf 8657969261) (lf 6936615357632695353352) (lf 8657969261) (lf 8657969261))) (node (node (lf 14429659287) (lf 11275427880) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 6641602571436743295004) (lf 1482931) (lf 1482931)) (node (lf 14967070875) (lf 9150666047623862812768) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 6936669403027247153164) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730829) (lf 123158725222496) (lf 121508719730829) (lf 121508719730829)) (node (lf 1126003273486450842) (lf 7895981169550786134046) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838113) (lf 1062947927746248716) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841393) (lf 8781388847497343172622) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15235063971) (lf 125355600674856) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 9150611973642008690728) (lf 12953575583) (lf 12953575583)) (node (lf 909419) (lf 1153019921635999776) (lf 909419) (lf 909419)) (node (lf 3162383) (lf 8117414157129253093408) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3277089) (lf 7231970443788607258660) (lf 1138823)) (node (lf 125906229469349) (lf 102266258800686) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744801) (lf 7822257251347178405932) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507057873069) (lf 1153024867290284083) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 94568470126730) (lf 3277149) (lf 94568470126730) (lf 94568470126730)) (node (lf 103915460010125) (lf 6346382606463792283672) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1008916280579457088) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 8191075019440519381000) (lf 2056419) (lf 2056419))) (node (node (lf 10404368998033204142098) (lf 837755301926486044) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564857) (lf 7822257242551085383708) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 806221308240166920) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658288700) (lf 8781388846397831544844) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076311) (lf 116558433779736) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570810925) (lf 9150359772062875484200) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693667) (lf 990890333842407438) (lf 7315693667) (lf 7315693667)) (node (lf 116061638510494949099438144) (lf 8781713106670514438158) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 8781650068370359042084) (lf 11074084997)) (node (lf 11342766215) (lf 123157785346106) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910645915652) (lf 7896161321232462676012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438324327) (lf 1112518865097424988) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1728659) (lf 3342701) (lf 1728659) (lf 1728659)) (node (lf 7449468943) (lf 8265096191712208519192) (lf 7449468943) (lf 7449468943)) (node (lf 14967038163) (lf 1026943873765376096) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 9445579717244617195528) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025421) (lf 109962438205480) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639541) (lf 8412670146501176623132) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664186910) (lf 999897532694511624) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139104664527037) (lf 9445723834631716569100) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53330676293663) (lf 123155772080156) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 900825489865179176) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008066820260036) (lf 1112492472388780058) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141303956250817) (lf 8117414153830718210074) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 9445732868219250393148) (lf 10134610055)) (node (lf 828755251310133384) (lf 15302459492) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490495625) (lf 9298276000423524368428) (lf 13490495625) (lf 13490495625)) (node (lf 1144046262788374702) (lf 5903588682303826657288) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14295670941) (lf 3441021) (lf 14295670941) (lf 14295670941)) (node (lf 7583834153) (lf 6862945485923151052828) (lf 7583834153) (lf 7583834153)) (node (lf 1549304248956272664) (lf 9150593983432754987092) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 991349) (lf 5682236762817187397644) (lf 991349) (lf 991349))) (node (node (lf 103914386186381) (lf 1135002772938129454) (lf 103914386186381) (lf 103914386186381)) (node (lf 9150449853405299277976) (lf 9372026939125384740892) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144037465621446814) (lf 806232303625043980) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304358887615) (lf 6051252710184853962766) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123705863938201) (lf 136350046027806) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808193998979228) (lf 9150539916047970631720) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121098341) (lf 882793495881351200) (lf 8121098341) (lf 8121098341)) (node (lf 3178761) (lf 9445732849527552720922) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900803497552822404) (lf 3342661) (lf 9445732885811436437596) (lf 900803497552822404)) (node (lf 892973) (lf 139652339056726) (lf 892973) (lf 892973)) (node (lf 7449731087) (lf 8264979113515059462196) (lf 7449731087) (lf 7449731087)) (node (lf 17248952559) (lf 8707502788712033533960) (lf 17248952559) (lf 17248952559))) (node (node (lf 14429708439) (lf 12080734260) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 9372063005305799114848) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 8707556834106585333772) (lf 17114816731) (lf 17114816731))) (node (node (lf 52229017165851) (lf 1117009265149542484) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026797) (lf 9371720695450234617886) (lf 35738222026797) (lf 35738222026797)) (node (lf 17248821471) (lf 1112519959240359948) (lf 17248821471) (lf 17248821471)) (node (lf 70927023808609) (lf 8191201123528620867598) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528357437477) (lf 138549740404776) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 9298239969427482083368) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 990882084149420068) (lf 15906726115) (lf 15906726115)) (node (lf 3293455) (lf 9445579730438756728864) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p42229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ae2bd855ca3d31b0c3a351df8112477a8f3c1490a1d479604691e3817a1d3a8f0c08b23bf015c05651dd805e024a2b0c6db0dae15828edc6db0dae15628ecc3290d4e17428ebc25d01054756459843ca3a702443f587ed11aa235c40187e1023e002403751d1805e01ba404c8c51011473e3ae855ca39b010404147298e521cd435551cb80ba117c22c517d84a643aa45ec8b5117a235445688030fe645f28e4d1bb0125471e38c829d029618548e2d0970129470e30a91c1a36222828dfc41f084a0ce28dec2fd05f600aa8ddd0970c2943a6017825921d146e608181c50106093417551b786c6281a421c8ad108546d602584b3088946ce0ca8197067146c645688bca3430d6408b512d88e6156a4c5c64d08f11db607d84c4876f1b5c1ff912c86e31b5c3b6431585f20edc18a83710092084c4c4c0bd0055261e17c91a092eb19fc24549739316261c4b9877512e9261e3c0878d131925c64c3897113121e444c251af83e642f2375c6d50dd546b6052806d0fef1fdc46a87dea3570c8c18f81b4a35315f429551a7812646963f688d70fc201b2445c88b08e1468e2c3852aa3430ff41b8519f87f210a248fc363027e247a8cec7ef233701bc8ccc8d10fc543fe36a90fea32f0c3413146ed8daa1bb28cad195123e0e3448c5195871e0e8c4a45193858a092432d51918032007c1aa835300f9462e23a855d231615628c7c7f9231b235c45b516f811a022c8b746e986ba1ba28c5c08d01160fdc07f81aaa29b022c1fa914ca3130c84217436985e2046c1b4518785e20da28c2c323063e06aa471c8e511c51b9e36a835b0dcd460e2748183023d4606197842ea2ff45c4049517d8122000c08f487791ae21da8bdc7430a5545e684e87eaa2ef10cc8b9c03722e602428bac433012645ce21d91718fea21a443f516f88020b148b6c3330355450604591409097234c425485991ca21628b0c401058925568b08954a2a323cc8a888f4a2d7023404580891e1a3bcc0c18ee0a2d30ee4893516782823a128b2c6c501d1458e1a68264a2c3252c3c08950a2bf1b54373515d8daa1ba28adc6c10c4e1d128acc3f7085d455e11e82c4a2ab1a843a4514b880619720d8c6c1036144fe044913ea1f30c6c87c881692bf1e344af484f87fe452a3edc7db109d0c161778304a2a71b5c37a8768a2a306e4481514f811a0224012801901c6039c1e88178930f261c3c6878912dd261e4c3879712e5453621783210589452e046914985f21c041bc514781120ab40448027003218a411782a6a28b18ac3a551438d821d228a0c653059144fe31582ac8363189c3a341ad835a0cbc0d8513d839244ee3f6913991ae206a89bc6c10c4e16fc34f8744a26b0d8c7d651338d8a1d22898c36312d521c63ed8870a25f16442df48cb8daa1afc1a886e68fbb1f74465868a90db21b4424c8dd109144b6380876c90a31f74428831aa2570bdc18a512981160adc15c8f76931726244c5877b12e12ad614585f50c290b2e37a876a85930b2419682ca955f2ad42698aae8e9f13c4097474b8e9e1a3c3a5512785f21bec1bb51238db603dc24884c497af0be41b84bc98daa448a5e1c6c30e992f0636a8bd68b931b6412285970ba1170e5e48bc309922f02218c5c30d221722216c431063e10b2892cbcb178a1dfc5e4512386b61af43755121995633ec3cb8cfea23f32bc687877b1a2144760b484b30a51446e36385bea2331ec41fc876ca22f0d641325115808a437a889c165221d4446069910f8112010c04d510d822e066c19c510b86aa075c08b48b390fa17a43ebc7d71165027604482a3008a0272884d0d921b6441e45c887991a221e2882c35304ca440e1968428a203010c0b9809aa1ff0d5c37650fd90ee235c44950fb808e111a87cc8d310a943d636a90f4a1ef0224023809ca1eb0d6c37650f38b4a19cc68345518db6193423c84970aa21bfc262832f0ed9099e34786a10971098e131832104cd2b161ad86ea958311d40154abf957e2b0456284c715912f9e1ae86ec97af0d743754ac395862f9c5f684c717bd2b0e5618be509922f62561c4cd09a62f5a55fcabd1586132455f4abd899a134c55e50f1811602ba877c2490b221742876c6bb0dc943ae01a828f21d3024c873c2e521cb1fb446b883ca1c7022c05680af010201fc07f840106b23422870c67521b1437e044809ca1bb235441750db88661694019843c8fab024c3f787d510f210f286cc5a50c2510ae1a5842aa1af1fc486ac8c5113d434e21985af007210f2868c03104aa01ba41bc7d7106d433e01390cd8bfa11e2865c87d105722b441550c989e61aaa863c67d0bfa18c2418c8d71061431615e80a6a187029c84cd099106143062e0867d0ba142fe27b8478a17b00d44148092a17717dc15c826e8dd31ae437450b98072094c2d58206a16f020403f90b586b20982859c355085d42c646e88cca15f235c3f050ad8cd6184a855c5f50c2542a641788d50fd5429e33e8488a14b029c851c46904dd42863f5909f91aa1fda84ec8d51005426e402909991ae1fe284bc8bd115a1fca414c2070fde033e4688828818b0314067802a9a131b64120833897f70ffc380837484430844110802a8ba7174c68485e117f5174e2e985d717f942562e98cd0a12709042e8509181ee1312847c06508b5086e106821b0055) (q (ReplayFast.packedGroup 6 0x144862521780a2029a8f1c2b9181d47563708c58a21b02f407150e389da13bc2da86aaa1830adc05450958bea0adc1384abd8e020ffc1b948f18306460c472c0090149237603180ac91b701443f5909f014d235e053800b04dd235615b80a691a70be495348d188664752467c0f32219233602b90e2918b164486048b18866499a3eac4330fa922b626c8abc887710cc21d443f886610fa21cc433087110f6219843c8eb31b3c3ac47558d9e1d523abc6cf0ead22962ea909486030bbc180430385de0c0a183c2ef060d223e0a891e290e70be490b485f90e6217a409c87310251a2e469868a8637234c18d486991a6223a00ac8690029219e4348866907321a441c482d90d220b2406c8691019200643488009103235c440482791ae209a408c8b11021225e46e88cc912b237446d485b91ba216a240c8e50901223645688f090cb22b44324889918a225a3e9c8d10fa5221e468889490a7235442947d191aa1f42442c8d511491a2e467868a890322342404471910e11c2441c88508e12206441847090ab22242384853910211c218dc85506351f66429831a802b1f6400a47d38fa600523e8c7d100294c0e046808b03594c060a9809aa3b3010422346e98daa1ba23b6c7bf21fd126624c876c85971b5c16551198dae44623a7c08d0e9d2f9e36a8be6a1db1b548764ac58daa2b12877c6d921dd04c60468130825b02340964133811a04ca09ac08d026902ce04580b28ed31b5c3b4437985f20de21bbc2f906ed1dc636b87708ed71b5c3b5412f811a04ba04fc089013d026604480988dcb1b54372476f8dae1dba849c6d92125174636c85d083f70bec0fd40b1811602c2056c08b0159026e044809aa1231b6c84844c58db6131234ec69d23b14bfe24f8528a5fb19142a088c3918622a646288a8a5f70ce4088830b01c14be643b87e0a5ef013425892f58b7a112a96fc4ef25bd478e04591e2918f22b446352f38ea61912978c169021e07ba3eac037053616bc3ea52ed8fc21fe403680a5020605ec0f3405980b24bb2977c28b01254bb602d8338a5d710f4974d1070c254b9e044816d0076026a3f4c5a51e45021e43487e8810b021400b8086a5cb1614245526d8e32143a8f8c1070ae6073a858c31b0d1642c4429423384660b5c936423388ce47c2115c233003a08aa057c08b00c20b0405752e3892613f2970c19d06714b7e27686aaa5bb003c09152db806e1f5296cc17913654b5e41b880a90af0c6c4398856a4371f2c90d87cca5ab0484402c8d7100949a6038881fa4d2207a969c353084d44e628781cf113744e444d52d1855a08ca95dc08b09ee068c95d52cfa59e3c1c77b813d1e494b3e9678139028e3efa967cff702823e9a966c25900e14b2e3f087ed91ae1fb2964c417148d4b1e10e8262a58b105c3888a54a587498452652c1809a111a5fdc2f917f5227e44f88c510f54afe2758528a57b135428852bb825e008405652b9a5723ce40a18efca57304fc0a58fd2a3c7063c8f152b78dfe0dc295ac7190c294ace01782590126491e87282eaa3a700bc8e94c0398062fbc3bf8c06905f491c41752b1882200bc04992afa1ca0b9a956c35524aa045a955c057007a01f2954c75f0586197a953d2170a554a2e1fb928b03650dd617c83fd06e94a963f688d70fc24a8e083806ca5434a840a2813b02923bea950d2a10296050c77952a19e1604fc7d5529f8e2a295294ec71914a94a6e1b18a3aa53315fc4ba529786c6322294aca57149a1dfc52952938162194c2ae52918aea143a947c2f906e94a361b18c22a5170c8c21352898e261c647cb5287800a09ba942c10305fe039a941c25905d54a0620782e6908b21a4422527f83d6079c1aa8428a4fb0c2c1145271802e49c293dc4910d5549e62ce85eca4ef041c03548cd919a1a2a936c46724d949be9378122a4eb010c0ac80bd01d149ce011822ca4e3008c114526f801e09ca936c3a90242427443051fd827647f2935c59d0c2549a646287e4a4cf00dc2d287d4a4cb127c931c5730a1949865288483148d497e12c925d820e01c292dc17f0ada496608381c88fc720fc039c8d10fc601c6039800100e1495e2529176a4ab0cbc213510181124402929c7e311a220fa928c4b1095648ea885c0f32215493e3f891f9039d493684b8096a497012c2255249895648f2923c8d510e9491611e82c6a48721dc40d51fb812a47ec3f6437385f20dca401c80311aa2062920c363159d48fe02b90f0a35313ac8d4482390d2208a91ec4792477181430186aaa473013c0365237881e072a8f8d1f106c620d44048120a46b1c24919c4eb0afa05a4295523182f6072a917c22f06160ce2916c2b7014548ae13f8614a45315c4285522782d214a2857c587090d22de85788b6a44b040c07151cf8b06473a911c7670ab9488601f811504ba021a90fc6910d3e1d3290ec75d0cbd486e35c874ca43315f488e52178df60dca90ac56d2427041c0e75211856e0b9a907c355084d48362b3850ea3e311a48f8520ba1ba22d2904c58b12e9481e087807ea40b15b40e5520388c646d28fdc8d7103647ea900c57f091547fe45d83a910c7231443151fd86c60ea23fac8690fe947ee08381c6a3f3231440f51f7907a0b9a8fac82f11aa20ea8f9c8d7113547c61b18270a3df13ac2ae51eb89d61d748f551ed89d6) (ReplayFast.packedGroup 6 0xbca7bc14701214d769ae87dea9eb127ca79c14109ce1432a78c47129df435428554ed82a2064c98953dd8c6e18c437b93dca9d71f4c3f754e9833202b2a32d35509ca5192a73c6a50c0d539615880b0a9c718042ff84b109561aaaa70c17d014920b641688bea9bf095414190bca9bb1cdc29354db83e6081aa6cd18d0c25535e30994d5a12e024aa69c4e71101534684f883aa99f164422c51d78226475aa66c57b0a55532e15b909f21ba43140059482a5d710cc2d2867525d5532627b81b2a12b09fc0289095056e20dc3ff80a2a98f00cc99854c58bfa197aa61c8011115523e364948ea98302ec19c531fa63e2152a5fc00b00dd50f6158943ca97b0dcca5dc70308f152e633a9108a8fb1294a3e54b78df64a3aa5ac10301cd52ce4299494a96300e4a5653f980724fe2865d0cb040d516613f9458a95f00cca56c4a52957498c44f843aa953021c03754a7834e02b2a52c02101cd528e2c886aaa8ff2014418947f023d528627a84f328cd527e9a38612a93b13d423c549b807216bc21f549989ce498aa4bc8e70ead525644c9262a44b00cc21d922500d9524e86a9262a44b127c9125491a4c6226444e909d10f2047c001843aa91f0894895541f820e507aa46d1df080248faa45c1a923bd522629e84bb08ad521e15e80a8a90b0adc13654838bea09fc13754818bea09baa3ed47d0875233602e8459119a115aa3fc00f04dd431623f90c4a8fb227c9b8547b8e2215d4289547986660b1aa22d4450e9d51de29585290d861bdc3555475802a21fc21e47018e020ffc3b5547387fa04caa38c8950e3951be0bd81c8a8db207c0e4546b80ce174422a546989f613e4a33c5b10b6e1aaaa32d0d508e1518e9b8941728c32004451545f82fa11fc0548643118e1ffaa0fc051283d498e2529262a8bb09142cb81faa8b716bc856c5f1215943f621d90fd09b94d1627394350ad242749a254598bea4382a2bc4e928ab11ec4295453a7c2025aa28c3fb06e5513e16082c30671513625693dea897132c0e453718ad24dc2a24c15d288f02f409954458342510e23c81330e060dcaa20c4eb0a4d50fe3f087ed262150f60bd80b2a87702fc25f849ca873085c0155437863e06baa1ac17f286713a408f54318bee09baa17c05f00c20ce2970c1a125c150b69ef8478a857139c0be811f10060722952c051254950a60898058a63b4c743fc5427804608baa12d23b281d508e2fa828b04e642a404a5421a13202a2a0fc1810ada505c0e4941da3f21ff2a0dc7df213e505aa0cc0670671505e23e81810149505605290a10121504e39e84b50a5950462fe940f811a42faa06c3fd10e5502e1a78116a813041c98a5407806e1694a02d3e10121500e14588b0a803159c28553ff856e07cc85253fd8076026a9fdc2a3008a02629fcd0b9105621f49b653f7807a01fa9fac47d030602a29f9c08d017a03849f8c20f00554fbe07086cb01c546be1478253235d4fb605791b323c14fae2e585e8a7d3162429553e7869a44aa9f2c037051e16ac9f1c09327c345c421e53df8c024f762ff86aaa7b721fc3fa93b6a7b3038407186cb22554f5e3eb85eca7ab0a0c99b53d38a3618d299bc5f703e64cda9e8c02501c54f3e13e85f723ba4f363fa888aa79713ec98953c9a5be1aac3008478a77f00bc9df53c78d4a13129e2c04b088d4f0e13189eea78316ec96053bf894a10ec43f87f527354ef6017828f04a247743f987ef1056466443c91d100e210ec0058103093e03ae10282ff01cb03ac00d80e4a7770a3c12892cba3ba4b2c8e853b98fda4ede13e8092a76b0a0c04953b3801642f29d8c19125f54ebe017825526da4be48e853ad85724e0a9d5c5b10b6e110496f852d2753188423c53a789f21aaa9d2d2cb01254e8e31793a18e7a4b7c23c539f831e4cea9cec3fb10e54e6e13e91dca7330a0c8ee87eb213e499a9cbc5bb261d4e563f68096a7271cdc31748d78fe61fac41b909f11ad4e4622f85bb23b14e3e01a81f3012e4e3685490baa7171dc43e553898fd6025a9c3c04d0b76112a9c2c3ff0e021dc29c1c66f21d14e062c885d0a6ff42a4137537d815a017c19c537b88b64de624884c4a4cf11fc933537784b201bc97c843aa6eb222c406811ea6e7139c091537189ca14329aac4e526a94dbe3fa8090a6db16ac21e536b8d861d229b4c03310f24cc29b3c00b01454d9602180e8a6c7017403f53618eba15629afc0f901fa00aa9aed09f01494d6e24f843aa6b31c4433b8618a6af07cc13753558aca14329a9c6c70b814d4602e802aa69f1c4433b8614a69b1674103534b856e4c243fc80a6a61320c42fa82b726122202861c2b7218642529a4c00508754d1e42988b4a6874d0c1375345913214329a1c83911154d06023809aa67f11cc32d533d8bc201ba99dc15126254ce6252843ea66f0afc137533589ca222a999c0372663129421d532f83ea00aa996c4e702414cae25786aaa653217c47553278c2a4c96237850ea21b054488653238b6a16f435551cf89ee473a990c75d0f954bee02492faa63f231c3215317a13a139c98b811ea63b1394440531b82824c6684e84e702464c5e0088852a62b01440365313817a04ba988c02f01214c3e02584b308954c3601b843aa61717d44295309802609ba983c05101494c1614b91dca54f042c0888338a4cf))) (q (ReplayFast.packedGroup 6 0xa241b1847110aa202441b8123001e553ab09c2a5013d584620782eaac1f139c09e811eac1b05242b484e524d9582e0a28096ac13427486e812104da53960bd94e4a9131394442909f0ad2505c0c0804f29114ebe02893aeac0f11cc30e852cac0b15e4243560382fa4d9aaeac4172ba9580696f8526a5ff04dc97f55ff8876227c28555fd90fa46c430855fb892257e607f84c4abef063c46e55f588ba1112af9c50f26df4dbc45155f1820607baaf7c57f0d0212125cac263172957b60cc88dca2c708b4118824122c557ae0838994abd32274af3c879087157968bc8090abc71ce431b54dd89d615eca6e5571828e5066ab8809480cb0194a0c55d188225742a82c1612a0957861b18c1c8ab703cc2ad4cbb8dc232eaaefc4eb0ab15776023844aabb7015442855d9805200740734c4198a2135c62055d780665022aeac577039d574e1b98132aba3105c7fd55bf8272552a983c06308ad2a3e197831f022d0806547852304021d0439e873320c61b0c35c8693260e3d242c38579203642440a295b9938a26ec26489bca60f148c8874a8f8d721d0439986c10d861cf436295b90402574476d90630d224c1cadf8a8f026e04fc29484f11fc52a3e0818a8ea62b005ca134a8f805e025c3f7919910f24c540178487091601c4036804f21e2117483b9547087a178c2eb8a8ea62b4c547d051a780a200bc8d355d1807a56e4ae7c4612b93017404055c7938a134c4df55c58092039ca52c029045d080639e873304024c1e8808f48a08b509c03e42018e661b0c39e86c50e82571cadc86c101ca4c3c0b4815d20ee3f8c01b80910fd6427c84e94a51db64c1c0738049208a57144c9899904022692983d01b20c6008405a93071f4202b40bd836302394c1e0be930708ce047aa52c03d294a01f2adfc277053208ac82255b9a2021ccc361873d0d8a56e47a495c91db600bcae380910fde4664adf55cd86fe28c2ae5c0410895572636186c52b7200f4073802108c201faae3c13701c956feadf95c581ca05a4083901aab8701cc3f755c183064c1aadfc24d00e156e639e87332b723b6c360874120c6093408180710fc21fb49879077006644047a48293012556f614c8096ab731d0439e873320c61b0c36086b900f601e42249077021e56e2addc5d514c156e680d91011e9200dc0a2954b0fde21e421d8a651372134c2918a5cab6f05b404f55b582ea0392ad9c51f0d861d12ad8c54f080a1dbaad7d5af1ee216947ba55af8b56169c7c555ad81ae032401555ab898a2afa02dc1f508ea00fc02d802aab534c8cac7c04d0895333e1cb839d071631f260acc15070e2bdc1be8afa870f30541c08387182d2f466678bd50bb22f429aec05126ba01ba60acaf9182a0e4c60e5585ab1e5612ad3d5a71866306c1be8c26ab4f569c60e8389182d569e1c183951829569621181eaab4703d4078802aab431774530559f806e024aacec65108b1566e6c780511a5d4d9617b82fd26c956660b795978e7614baacac25317e9563e14b958e91e3427484f847d11e14e5633d952099bf4fd466f87f900064e52a02c0372809564e07d802aab23173422d558f85260a3c8125585ab0a3ca41468f1cab1b284450784cd142d562e37795310e3e225447355898b9a423aac3c25904a63abaac2c29705220a5478a558388e619ec31755818fb623825abc5dd16ad55fe42c88d8999f17942ed8ccea2eb00dc8ba557d88e655ee36c86d70cb555e6028806eaaef019422c5377809203828c1c0bb01c1426e019937699df16942d38dfc99bf4fd466dd09b23052afe55f88ad19b3336426784cb19bd336666d84d519dd22b626b88ad09a23362a60c04901ca038c17b94c0979f2f3cabb8cc90bc63342abbc5e10bca332a5e7cbd317aa177c5e755758cfe1212ab9c2970cd61852a49d4930fe12396472811eaae3435c286556f80ba115aab6c401058d4d9e13f82b705ce20f441d8831213e4d9ca41556b85ce20f441d87ed213e024c00080a2a8bf0af4a2f556982720a5c04a5551828e072440d88190fda427caa88090aacf03f4079807eaacb00dca7b50b580fe020411e90b4aac71d4c2a051bba376025aab0c2b121e1557e44f8510aabb1184243486790ce228aaadc4a52ab310ec44f850caaaf063c05655558226554e18480e0aaa30004052554f8bea09caaa6c1412a9700dc04855498ede1da418f868f22bd551e328954584921742aa1c4f7026144662a591190d424242aa0c02b237a090c19c46f78dee1be423c553f802e008c118553d8586065c0584ac5857209c23e6c7cd0f961ae456254d7806a169ca6b52db88664b6aa9dc587091554e63799186aa6f0fcc94755358d66142438f553380c643c2a98c6ef0ead54be8008711200954b63bd83e9083154ae34786930a9613141978370aa530f9c20c552793161daaa92c12906e9548ea918bd517a217545e75523aa46178c2ee8cc6aa47333c2eb8ccaaa4317f4319551f8dea0dc2906c4e52419530e0c184e929860292a8ec4eb08f1546e01a95198536024aa8bc0010121545614d95138b4e42f2a88c4050ee144b68968559080a1daaa87c5fd0c5d51cea399312aa1b1d743e6550b89d6156aa84c4730c61541e0ab950589e214a2a81c4730a5154062bd9360a9ff010c0b98098a65712dc99554fd89ee53ee0ac9312a9f3) (q (ReplayFast.packedGroup 6 0x5ac6362912aad5f1edc1ab915cad5b3d841b18f4cad5703cc0d556a982de5a72b53c6b90dc95a964258304ad47100c3b747598ef61bbc3ac56a187b20fec1bc486d90da1062b4fcf850306417aa8cc3fb0cbd50860138019119643d41175337811a0ef489352dd827a028a4b0c96312c20e544b64271a1ba4274138826d08de4b728a0c47f28424cda495c5dd125525ce01b951922e2526a4afc4032a3d255e4b889732282255c4af895cac47139cb11917901295a7639d852aad371bcc3ac543f805e0144a1f806e8d7f1674a0243518d7e0d4208fd56f023d0d461a886eaad330d4435f912aad2f04fc1b19691812e0eacb1ec8630fe155be23380a492674c0c499519f88ea161c294517b8e8618ca466c16f22f5230e484802a8f5f0d5c3d7919e82cb38b471781651d8a230c80288cd20ee105cab78f8b00ae478491f963d2ace120c2bb86e12d1329343b68a84aacf100403f80812ace044c11e8338ac7b059401e8ec4aadf230c80288cd20ee105c0b28ec501420adcab78f330076026c86f968b14420b243289648aadf0adc4619005119a41dc20b866504fa55ac173817b02fa060441e8fcd20de1fb427b8095026e4c4a466c67f20ea059476288cd05620af4b1e48cd919a41bc2bf9696919b230c802856d02ca3b14b4488cd0cfe41d40b28ec52c96230c80286652d22060405487ff0ffa231c454864308de14f425d956ea1cb0bac87280949187230c83785812d2f5a442434bc18d7a2f023b0c76103361572466c1651d8a11f4b4448c3ad22230c23d969720e9230e0b28ec52d2242bc83484e50aca14c4332805d119a115c22c8f8b0976172cb4b9075057a191c3a990770b162894aa382490d4a0b3419784c48c8f191c461853aad2f0594762805d119a3e2c22c867f0ca241dc3709693056e28a2b4aca652d272f9c87a8084ac87590c29e48af900222bab48c16508c23b12b47c4e706c658c496b8ac4ad1b0904130568b878e10b2a68c0a929a20b9ab44c8cd1f151e7620887150f395a1e0a3809486830b941a082e6ad0b07cc85d5683806a4ed2b40c7410d55071627581c4aac3018cab0565d88224acab2dc18f02aa04b4058836b058d576e0318458a473014caed416582ca3ccc12c92390cca09f417282b1056e54cc7c5565780c600aa91cc83d0fda05949cd8f328407161c0f380ad020648e20e2c5790ab90596101900502ca3f34b2b8f8b038a40bc022965d20ea499c15e87ff1086596cb2fc1590131597610190052cae3e2c332867f20ee105c12c82b705d259ac41f41c5840640140b28fcd2cae3e2c028866504a200c40e290750cfe41dc20b80432cba4a0c41f919924ed597613b828d0132057c82641c58062094410190052cae3e2c028866524ce0af43ff87fb0ffa210c8cc91f905d201ac20b81c5037a41dcb2e965e840705947e6815301360114101567da4ce0af4b3e4203a05e0944101929f80d24f0a0b2d6772cae3e2c880906902ca499c83a867f22264014216929eab8311f4ae04165a20241a40219677209a595c7c59681200a059404d56818ffa47e43ff88430cca05f4207962f0aea41dc33f9075057a0964174567f91aa59f6a6882e4acdf0114b37567ba47654720bbc177221d59e615b82e4acef05c4887522d80a248b2b2fc0432cae3e2c33f809920ea0af4b2f5657acce595c7e6566782b2443ab2bd10f2cae41340bb96672cdb011414f90deacaf595c8899005081e443c09b84ff2cce011486f82772cda20f441d88052c13139c1b19631001e5822b3ac1a1017a510ab39c045013559c6207814923e159be14f8098ac6f1044b1b4ac58bee2b12b36c665250559ae8cc925caccf444c80290690406599c243566982f602c2b33c56300c654cc46e845908ae0ac40bd86510976153483a906f08f6139429e88ab115e210c411965f2cba027ab32c581090d598e3dd81ee8407598c0348263086240bc1018f330062094433293b521d61fbc158919900de013c02890f11f15080e1289113200a27dcb3280710fce210c10189ed081e070c82681711361080e332840705d609dc1468203013e41341e189e8accb041c802566380d2098c81782512cc3120c4fa565f8cca09dcb2d82e504a240bab2ec137246e05c4826565b8cca09dc14f92812099475e01f91d6919b1184716803d11994c661b185f726314a7e27f904d20ee1d2c209929eacb3043c0425657a20241a2b2acf33050e41323a7c0bd267613e43a79653a7de12e407156518ea629a2939c01724e5593e01185c908b1593632188c990722322b25c5cb2c931184b23c05d08b159162418a84ac8722bc40080a4ac83010c86f563f8dc22992b1ed23f1f1558ee01d90deac73439c04a56378e2a0ea2b1ac27d1e6558ce235801108da58c41b1880b106e09cab18c3630286048a051c17d0396206c40c8805213e02a405184670012047a060c0c1031a04bab17c149246d58b61868228ac57056c95d562982ce108c1ef562784b607d411456258176043407356238282047ab10d0d701294bf62dc85b30d55179e36e88cb0bd6179c126859d04550cfe05690f102f60ac497e4307867e0c1ab0fc7190be246eab0ec049061a08bc01482fb03ea4beab0dc3c90e9558663a1858702de18d429585b90b664b7ab0bc5f529710c3e116822b03ee0c3c35556158bea) (ReplayFast.packedGroup 6 0x53475f846320a244042559059113a129443c84390b4a16ac52d44ab8e56053475f846320a24ff409b84ab1f8e444c8808fff2932416252dd063013a40a2395c4ab1f8e053475f803b1c4a388439592e720b24ff4b3296c720be5a7c2b289d503aa2972395cfff09563f1c0a68ebf0076389471093fd2d265b1c5328f8502fa27540d684870a9a296c26484d114b2034c4ce44ab82b205349fe8ebe8403033c419414d84023ffc0a696d6840712949aa414d895641441008fff0066080c2c3858120b2417c92b9331028221d47e3909f029a57dc7c24203840641643958f8509160144b7f867d20ca096493387f723a11cae1008fff0956414446e818f24ae05047e3420389564144395820327ca40a2395c20102d23ffa101d6ff04023ffc0348e251c42080c29785290e561cf423984ed25be4bf40fb859b2a760124315916284075bfc1008fff095641440198e251c42127c25684b5261a45d49ef887f04ee021c9768f850116080c2458199032a19f426280632a66116c23c90ef27a54bb643b96ff00a208047ff84ab20a200cc976847f288a122ab7fc4ab20a200cc83187d520525c0409b97072e124164b7f80490a5e14a427787470d821b1407280e9020600a4118822f04ee0934b85d5c301255c2683184ab2e064142b83c4ab20a208047ff858720b25c0e25296f6ae0312ac82882011ffe10cc8b997010b0e5c0ab80c2011ffe12ac82897012e07129482c5701893e05a4297852909de1d1c35c95c6adff127cb7bc28b22e95bce063802aadcf145c23c54c3a6d21fbaa37c49f22e9505e028941684030804b799062a44b0ff4a2143f189ca143a100d6f728de3cb49d697010b3a12ac828946f1e5a537c81496f70bee1824b7f81b70866389471082770c6e5c0c7c280512dce11fc1f892670402417c3fc87fb27ba530c43b9199009202fc7e3815d24495c0e13b946f1e5a12ac828970320b25c160a39256ae075bfcb80859d091618dc255905128de3cb4a6f90290c1206dc0348e251c420804291851f27ba237402480bf01c603a4079830b022d5c0625590512dfe5bdca378f2d006610f4a02887510fe04dc0a38139213e1fd482c8fc724ce024c27880bd26263e1413b8133034221cc1b986010c65537e0f985ab29bd5bfeb7b946f1e5a199415c96fd84fa43a2b7bd46f1e5a12ac82890652dee19f4a019062adef4194255905128de3cb401996f320c617f4b7b887f0fea0244a7c813920b23f1cb7dc08d2df313c423c56f7ade6418c2fe84ab20a251bc7968033087a1674318862f04ee024c3f79199020e4cc4951807120b201441008f850dca022c23c951d0a2e417c2f185e10ada33dab7ac2592cd759ac3f756f3a8de3cb425590512de300cc14580930fde21e486d546fa8de440482c56ef8cfa18c2a37c4ab20a251bc02181070ae6129404d89a301a629b2a37d10128de4162a0dc05128364a8aa37c107095641442b1804300664cc443d887f23f2021c951804f00a23e1404d80ad026e51baa54c2592952436ab76d479035d511633e906482c3058427880890136006ca2256e98fba2362407c159257512ae40784ab2cf3117487d52778d7a1b92255c80f21ee0964b74804700d212ac22290ed258e27ec4f889fd09062e5626989f48957167440796791f0a43dc13b8047013604dcb7682592dd202245ca90631c4a388424f84410d8e121c2b184ab20b25bbc3f0883d05ca0ac487880b1009e07547ff927713de08748145679adda0964b74880f008e02245ca90631c4a388487b934104ee04dc22e95f521f6121c24f86c70b3a158c25590592dde20f4b3c56efa3e64634286846f0c2549de0189276acf309fcb3c56ed972a1a0cb6c56eb80d6002c10356e9972a19d483144ab8956145491e55158b3a42b2407c80f1e594fae00b90f0901f11745ca9063005e545481492c1009a167422284890cca096497787f30fae4fac22c84552aee018c2488f85098a59944075515972a418c12a9514adc7153c1b856df89ee53b2b6ec7df213e2352711d36b0c5d2e5622e93c1205209e4711845d278240a412880691729388e22e93c11c465b6622e8488a19711f4a444e238c5243ec1534e1f8082117c222480fac0a5b9a1f8c1b72dce5b8c3f088770fda13ac2bc83f08e9f117424243f1805e024409b8529093e12ccb6f4347a19610f211bc25104f2014401896d8830b138c441414da0a200cc0a687e110ee4cc20a6c47d00a2029c052818507e205ec29896dd20a200cc70f8e2300de01b41a382370636203ca63887b10fe43543fa81031f8e3ffc8288151094a1d3c9aa8049029a4ed48145643830211f42b484e52c855b9e7ff905929f21fbc8cc96e2adcb02f409a56e39ffe5b860179408adbf4c3482856dd8142417cb4f96db88fa0292b6cc06f27ff1f7c84f87e110624ffa852c2b7214952a6a54887eadaf444c79656d588fa2352b69c57909095b462729454aa2b07cca8a56cf8b3a4c3ab66c297051e418c9e09028ad970a3c04b56c98592288ab63c05723c2559c91f56c5817a04b2b61c067265d5b062c5848a8caf195c23c56bf9f4e060c7fc56bd8de21c7a35bc6b706094b3e046808925434a8496756bb88ea462c0eb855cad7311dc045919305915ade3f98092ad4b0c3411848df8e3e5a9446f56b587f60b12b59c6b50609)))) (q (q (ReplayFast.packedGroup 6 0x582ab0bc27f2c2d22b608188acaaab00f4aaa536d80724db2b12c03126d938162cc8e04ab3300f4b124759807e589a1f4c3e90eb11ac61f7969a860f1ac4183556f8d7a1baaaa6c5892b3154e61f79538a39f064c8e752e9a5d210f2a76c0470889126636d84989b5700346d554eb8cfa5482a5dc30d0455524e17882f3288b17dc1394d1985da36ec68c92fca84716ac727c0371c9d4f9e54d8a570f1a2a729e5c093215209ca9dcc2f105e60a1c13953b581e606ca99cc461091145e68bc811ca66704e409f8dd8a6631cdc295531b89e214aa97fc4f102ae14aa7c2c0371f0a42a49db5265882e0b9a8a5c27d22e93cb63a18e249cab19ac3214e4fa76a0a3c3f9882b25fd38c6272853c9c0b1c0c3034df3828e35eea4995649a930124a224d1d8b3a4ce2260c0f70982594a50ec8752665201e1498a1c88d709f4a37426b828255348bc820985ea0bc49b9415385ea0bcc01b94eb2a9502968a5865a802b1184857400d82a635ec17a82f105e600347188433006e0054aa587eb213a1f440288d4908c202946e78123023a139c0be8d1d1c8102960068e310866054c6bd803705ea0bcc00a954b0fd61f440288d4908c2013c48e401582a635ec0068e31006e10cc17a82f3026e11ac3e887d30fd61fec04988071b9e00540bd80a508fa393c0c98df32aca05147208e1d0af2082200ac8071b9e054c6bd800d1c6200dc21982f505e611ac3e887eb01261f4c3fd8015026e4c4c27184f71c9e11f4445826b014d201e0a98d7b001a38c401b843305ea0bcc23587d3100e1fec3e888750fd6553409c8e411be6161c70281831c9e13ac8f24e0585ea0bc4ab7812488d7054c6bd804f00a23524230803d08d6390448e8dcf027234768578df2923b00f4255c08d017a593c015420989e214ac3a193b8801b054c6bd82091a92118c00684ab08c64764020846b012a024401a8e05052e16ec72a446b9a3a0bb409b81410296051c6e78e1d1be602f4710810f2aaa016403f400d8412352423191d902a635ec17a82f30fd61fc486a800d2406390423587d1006a38142dd8e55123a04dc998491d85e20bcca11446b8082118c22284af02a635ec24f91d90d8e3474176804f2c8e16443558465239a034c08780d91be6051c17882ef26aa393c27a891d29762c52232c591212500363f5909f041235240208463088a476436381531af63474176846508da0034052817b2c8e01742c8845709221aac23584aba36a3902235c2f12636373c04680bd09f611e438181348413054c6bd962d1c8200bc02882f505e6012c1048df329f2051c3f587f10fa2435423592652be9082602581531af658b4720802f00a20bd417984ab08ca11f43e88e4f0fd62094afa845d012212bc22381410412373c27a94ec8957012cb168e4102a635ec017805105ea0bc417984ab0fe61fac41587d11e5a11b40bd95f508ba12bc22382092636373c0a893ca8413167468e82ed05e60bbc9918e0504aa0822255c04b02a635ecb168e41005e3474176809123ba04dc0a0814b1b9e387405e84ab1c4257d422e84af088e4f9c0c684c508ae019c03292a72aa54f9e05e8d1d05da4c4c096870526464f9ab16c4b32acf012cafa555189d652162be8528a8b70124b165445861a5b0c9539376a7cf0a0c70253b985163952998c1410296051c6e78e1d1be602f4186810f26ed4bfe17982ef006a082a7c2c27d1f09479698692ff2a95418e340863282a7054cb20505f808e026282cc15d23c9414641b96b69f8f118c8ec4a1d85e20bbc0a28fc682a709dc7c288370fe6054c0008a1d276e35ea50ec15300a2352402782b701420b24177803b08c2116403f8a1d01020d3c10c968c82a709dc7c288370ffe20cc17a82f311aa054c23287d282a709dc7c290dd116a20dc3ff87f311aa119c23481531af6477401b80351a9238c4702846123b24e442ce8e551fff19d43094153805a09dc7c2883510c6202415b80a10592026c13b82f505e20bbc09b8123143e373c1dd81531c3a37cc7e3c40f07493e1617882f329093cb617a82f3213e1f4423280a49d7f0a44a2d4e2589e2058c2964e2182aa0dac0c8812c8957064c27b8155025d084615290de829b053475f805d266212ac796906320be41440a68ebf08c6121c2bc90590ac659947ff84891c42389402096c71f0a476422286c700fe0204081955102fa3f1c04684f708f2186c2c985c1042256b2998d06320be41440a68ebf08c6121c2bc9059266212ac79685630082111424f84672d9a5062831c14d1d7e417c828846320c64b9c2c68486a663053475f905f20a2118c8ec8041088a1b1c2558f2d026e051c0a08fff1f8e043c05e808501c2087c9f35063829a3afc82f920320a1417e2558f2d029a3afc01b92e71ffe4cc49dc905f2aca024482c8137027200f47e380bd09e204bc09983fd20c606cc19180f301fa020c9f993d8a0c715e4469505f8fde21e499884ab1e5a00dc21e930d0b4a127c252906320b2417c27585790a4e1214315861d04fa253423c505f8fd6427c9738fff27723e1482f847d030243029e9c03726d94ee60a68ebf00ae4cc47108e2523c248fc01e9566a66305342308ebea5db15e424552e7829a3afc903c05d08c200f490351638b02122a832d1e12ada48fa814c35d22bd296e01b93b68e5700dc9dc44ab8e56) (q (ReplayFast.packedGroup 6 0x9ec9dc527d807e097493e5675805208a2b2dc30d2b6958f609d9236ac0f0b0c05856018b5e4d5e14891b10bea4d5c85552b5852a4ad2855c27f21554d5e41b882b29b60b549ab549389ce524aab6c1cf1136144aa74c2b90c8947fe14a86770e2647fc30a54a790564664b755423a8461862a49c13d0a1951d620b856f03955156278852c9d7f0ae413f8ebea89309ec09d8363158a4b5c1d35439a362185aa18c17f09d214f2a11d3cb05d5470eb06871923854f2e8c6883ca773103c09d836305ce09c441d533390b61f6298dc0bd02b64dda973c4f1026145e6454853c9d7f1f4c9058ebea2e313dcb724f858b5e393e14886129c8351dc23c4e1d91ba55b4a994e1387ee109a706c28503e617d4870882d217137fe0ac96c49bf7105c1754df5829215a4b06889b246d378e0a281ca9bb313c4a244dd18116015c01f91bc9b9f089ca1c4dc78aa6116a6e1c2f30266030c9ef4dbdadca05e26dac037028236446d8d0d7012d36ae02f94a69b23139c0a0850e9b1b068c05980210269361e23986329a3b1b6436d806308b5346e31b96070c6934667fe814b201d345e24884b8912b025c8b8843a902b139c2728e8e900f07cc1a347d383e650c23e8c14726e11c6e31784730a4d1a1e2748852875713942fb9454874f13a40bf8120874b0bdc17c83dc85e70bf417c813285df3fac0a08fa482a73e1434387d11b221c6c6c3815304ee0bc417982ef006e024c9dc87f3106e2194a118d8d04da524c6d5867d074e0eac1d2870905a60b5c3178225043a2ed21d3c137029604fc6ce8d83074e161c98d47d19f0a1a1c0a982a12846363238dc68702a609dc7c282f3006e1c6c0498d910fe60a8441590b91b191a1e0a9827705ea0bc417980370866024c3f987eb106e1f44027969721e10bb6252917484d7068c056415384d6054c7c286871b3a161c7208d910526345c17680372772024c3f987ef10ca21e41d386350b3a393c21f8d8d093e16e42d99600874f0bc417787090e6e0e9c2088db08d0f3e140a98e411b220a4c17882ef006e052c04b87f310ca58dc1d58db10e121a049dc863284d73e140a98d870e36364413586871b3909ae7c281531b0e1c6c6c882ef04d6051c6c1815b04fa225457b830d1b1a393c2ce88148e3700dcb8446879f0a054c17a82f1006e1d0c3438d83027202443f5909d024611bc9e5468788d63892260c0972c7a0e9218bc25d00f9054e34381532a7619f4340880705ea0bc401b8d1929d202b40bd818f032e1dbc18b84c1052604fc8bc80928983384c13e8e1d09824b9a18bcdbd1ba2373c6e382930981054e4038687062e16740a994050e3609ac0a58dbc8e37383409f8dc282a7167472782f505da0bcc01b8433031e02b4010804f0fa6054c3f78137012604bc096829309f21c1468d92fd1bf50c5e34388071a3202b40c7871b0c6a0c5c384826b2d2236f268cc2f505e600dc219804f0fa61fbc52d48078d0e0bd417882f3006e10cc40385870e8605bc297852b093e124c23984e309e213bc21d91750c6a21d484e87d1009e02b40bd8125051e3462403c8070b3a393c68e8db505de0c3413e8a049a3b201c2ce868705ea0bcc01b8433031e51d2403c8071a3a36d438d86350e5a0bc4177830d2a7e28bc6ddc37907f643c26dacdff04d636ea68ec687031e4cec05680bd2a12018433e965a900f0bc4177828f102a28141dc8a068d0f1a1c68e8e4101160bc417780372e1a1a046da80910fe621946ec8293100e0e942088df49bb300dc04887eb213a0bd4178871b08f2138c27881231b7936d67208d1d266637646da84f12ce9376672093331a3a022c0a28dbd0e365be268ece41006e378cb4780910fde21e468e803701221fcc43282f12dde376414996912c6e1c246fa86810c6d5bbe01b80910fe243543f98865100e1c6c31886350d021c240a685752e0d5a3e0a5968f1bb1390672086878b3a1a1a720ce410e862052720c03714b61fcc3f7883710f210ec25282f304fa4f2c85d85ef2dde39029d3c0bd02b6012418680e8912b0bc41778af707722be240ac6350e3717bc9e5468989f64e9a343c03727c2296a18cc1a320b10c5e0db8f8506320bd434483170d0e0bc41778609006e383414980930fe61fac432909d2e22370c09f811d02460eac1d284e90822062c38d889510295c460c7803708660bcc17a8e0d0526024c3f587d1009e4e7c0a884732d8a02cc9ce8634a7970bc4179803727955c3e2398634ad230bc417780370526052cb48570d85e20bcc01b86310bde4f2e13e93caaceb022c82c815d2ce9378e01b8e0d1bc65c2614988072c7a024ab83c4a50a254ee601b85ef050e41449dc419183225b0c97d57018dc21382b7fc19901615b5e364912aad9b1a3c34f85c4a6fb46cc9be5475815a013ca3a569f8db603fc19c569b8e72547ab4bc2b104d95a4e0b392a703c95a3e0a281471c195a363a1816f23514bce23d92f289831d4c50d40fb81f613021a3c039068d594e1439696a633050c98c561f853a587a9f9c04927e550ae09e942aa18709fc861530984fe4c22949c08b25254ffe13c93fea2830afc8a0562384f65a3a667c1412c450e1e6678386a9af0a6ca6b5345827a4d129c7c27d271d58ce01992a2918b1b64462563189ce58c2a10d0ed28411d862c18760ac4f004cb19560b805e) (ReplayFast.packedGroup 6 0x4db2c27c7432f85613639b97c4b097153426258498e765f0ab40c72f2d01611e3488606b08b0e54583584382ce0c341ea5825b04a3d940a28f7cae6f12b405f80e2a2cf0c34b9b4ccda2ce051c09c8e8c97a32f446688ccd0bba2f4ab9bc0492e6d610636384b90d4a1712c1fc11d0242003c2378272b07b104c2bb81cab07760ec09f814b1fa960ee7e1814120a95ecebd98fc3028a3ebac1cc49f290906460b48190b06f53240995835879a039ab80c5712e0160cec19814502964032c19cffb028e4152b9bc43d0876167424f9736b06301742308456b05f55041238338b05b0a1c0a6582b8c6e361c35f852ab0530504478582786c6119c234926ea90b13ac0b49484b04b051c0a58f60a41b1c5490658238c4a11e2c10c4730a595f4e2fb97d2a44b023405e8dd902ba13c4912581f806e60769528090a44b489482c581b88fa46b235fc1370d7d606688583dea57f15e495f581782723f52c0ad00d02823ebac09c3b901d160461419036b01f21fc04392a2b01b1d0c31a469b8d3612e28b3d1671d39558e23f84e90306558a68dc7431a3550a601e808128520212c05c3f90cbd43ce37090f2b01305ec0ad84e326255f4e01b97d2b00f0bdc17d8228b00b127ca205803828a051c75b580184aa536abffc57f20155ff62ca8478aff745748af86bd0a5948be02497250046017c917540da0b23764a069454af370bdcbcd57f9a2760242bfbc3632a9e003c08e57f582064c6abf9c751252a1e043c38a8484030804a6d57f182aa0792bf7c60708f14ba601b85f10b4a199c97457ed89fa11e2bf5c3ab02964e22bc7c3ab2f1d20be41787d2a5f7054497d57e988fa214aa6ad4d50c3111c623897e7a1aa1442bf2c6a10e895f8e33990d8ae575cac21e57e18e12468abefc5f10cce18428d6c05123595f7618690d2803b00a400e80e8afb7139475c52fb817a4bea869d0d328b54cee2c0848c832313c4060816900920234278933b017a06429f1c59d27c55f6638491baafaf00dca6a90d8afab17c43339108afa711fcbe8c2bf11af235c04957cf8b161232bc6c0930fe61fac41b909f2f1a029abe6c037094a052c44a561f8296587a138c363027e09c49c457cb8b9619228f2c7ed10ee4792be4c5852ae95f1e0a39290af4704e40bf9474a5231c4494854b5af4605fca5a57c5806e149c295849f026e2252be1c4f102c614aabe0c03d2d8d5efe68e8063011600f48de96c6a6370c3498d545582ba5152a20c57928815e16bc284c481d7002c075561d8cf243a2ae1c1672c39512e12895c32d05131e263944aaf7b0a5c96d57bb82720722854d0a92a9d5ee6239849d24750fc62b483f0af6f0d8c13853ed8afa47ba18bc057062e4fb26c6c361056213dc6c657b582ea14babd9c13f02723feaacbc1752b2d5ec62f8866721b14b9e0ab92e6aeab02ecbaa487387e60ed443957af82d214baaf2c1392bca5e8abd6c8bf2f571fd4b4157a983ee00aabd3c56f082e0732932c67724c92d462f18b50af4b13c409a57a3827250d2bd0c7091569439e87392eeaf3f0e0c173579d82de14babcdc34b06715e662ce92daaf2f018c22c9795aa66092470e577faefe4c02bc9c4a52abe531abc8c26717855e3e43a94c6af1b002ca40578b817e12e2bc4c36315895e1e0079342a383470430c57858922038abc1c17b11b95e0615495b6aeff005caab577d815a0084070834b03c95dee18580e4aef31b6c36b855eaeef0a5438c8618aeeb0ae42fb81f32685201e2d58279100d5dce44088c0aee31c640a1850e85971ea41654759855a1d62bb7c49908b50c5e01f8115062d5db611e8260aed70fd4214576987ea0b1abb3c5f12da152fe0bd90589007124484880e0874f04ec1d388032dd5434e0149376868f00cc86985af0522094443f8347010e52fabb2c4e7295d5d8e3e1842caec3294454b876f87f21dbaba7c6770aea5d3ab3dc7332cf558260a19608aebf4684117575d88f25d6e3818376aeb305fc2748540aeaf173c22d43a786c60e9abaac0bd035d5d4e43b94c6aea3135c2f5574f882e1c443d0574d90fe021c92e42b3912e0acaba5c1f70b355d26883922aae8f1c24915c5f524555d1615c93b8a507093411747e384b21f8c941436584da09bc1b285f9112d5d0e09d81cea3ff10448ff54cd89d65332ba0c36107514c9e14a871902924c9ab9fc7630e0d5cf6117802901d15cee2ce8438ae73103c15c827b05cd5cde07480290461511e0ac9446ae6b0c2cae254b5839202d4a5a5357a6ae21f2905c67524155cce207813b2c7a13540e3570782265c1a9a4d34310ea4d22b98d0d52931583e001909d2c1d5cbe43e972da3625162a55c4a509ce04f4a555479865e51e2b95c87d2e5346c430c5483a1ba520ab93c0390b5e0a44974572585ee0bec117572386460982b90c2fd05ee039ab8fc0032c1d5c762f78614ae3705c404c571980064d12b8bc2f705f61a5435385bf045d5c5601e810d0176038a15ac32d035d096e12e825b06710ace15982b50fb15c4e25a86aaae23056c099570d8b3a42aab84c0f306715c1e1859376a5030a5494056f987fa0f62b77c2b918d95bae0bf963cadcb05d4294520b8b4a17d413f920b000a4ba2a48c4a509ce04f4a48561589ce050cb0a5697a36242aa905d4592416520ab48c137246d5a3e1fd82c6a773))) (q (ReplayFast.packedGroup 6 0x43c8f0923f25564bc40ca819706a6096cbb656fdaa660ac4b7e594188ba121aa43cad11ff2444c79380151d72650c395c25900a21cac3f091d095a344045684fc188fe521a568cf2732823dfc9128fc102fa06dc0d681392c5a412c01b954b280e1fbc82d9405233216ac811804928123ae402e8461126a2b4422b84990056593c866867d0a321212ca0d941328758b482559419c2e3854ca08eb92f831184be05941a44a3f0409c96f52a9564fe2318486b27b1484a76593b8ca243babe8c28b2fa164e6370814cb26f1154abb9378b26b15349bc5933863e0b12c98c32f058964be3f592eeb25b0b7c4f2460b942a28643058a12b2570f541ef86fb06f164a6087816703c9649e33a867920ed6496370867919a1648e0a595bcb24312948a5591fa2361b1c35284b8b23b194c201876ab2370a3c14b9036b22f633c163511fa7ce344ec8d911f1a26645ac8dc77d0f0a1ddc65a59198d4a4242689c7970f02344ac8bc77d0eea32c2689c78d1a2564563ba877f1951644e19586a90989616e01b985b012d6446b0981650b4e3c5ab09c5a50b563c72aa3c1712c2543063fc90c0a78f4c1c03184590912237487880ff278e551ac87c4f102ba14a2c69c655049262228dfc23d237d518e3e8814728c6228c00087f529ed5c4627d9710a99f3f1c22f805d299e63b2c09d8131c494fa639b93e8abbb1674aee578d852e0adcbc655438c02017470f98d30922115a6decdbd2a8564360468478b217426413a521989d64862c84c4eb304715e404494ff02e6608a040c05d08b211940405907857209f441c8417255d5b962bc96e4b20b118cb325903802e019c9c08446b20318a4244415f82be4aeac7fc80d111509ae13581a330f20184b4780b0b1fb17c433592b4b1f7068c2ae53218b064c82a51c4f309ea11cc3ae867b272a18c432d87312945603ea63803300a2603ac7cc59d249563de2bb8a24a4a34944a8e58f58e724e52be3c2972d0e1fcc3f891b121aa4d3c23797c6b1e715fcaba526584fe0adc9a793cb24c963c620b9366b1df158caba559dab3a1222c76cfc726a6387ac75c8dd090e153498358e98af213ac3a198e782ea14aac72c5490915638e09b910eb047608c29558e18cfa122abaec3770e0a5d72c6fc02f012d63760af966eb1b702543f987f123624354992d3250c2d604e0ba80bd30263762bbac2792ee9574e37286ed0d220c842e8532f817a5c1c046869b1b7e00fc02c95d3021a4cbc19c55d3817a099c9f7931b0972124cae9469b8d1a1a6a6dfc6a90d2a12e260ac1411b7d0e1e60a838731b62c541bf8b16b1b70e441c28b1a996f636c65b8ca70f0a33fa65bc7830f3632dac6dc7970f2a1df465556a580925a9207ac0f301ea02b2c6cc77514a9635ebf98a88b1ab17fc2cd58d3a8ce3f1ac68c28b2fa5633e87884010159509e01f9427010563362a38478b19716ec026822cb1931cdc9ca56db82820242937c0512db50b5e4fd89ed05ae279a41cc27d2d0d2036406883924dd631e17c82fd031e054409658c58d2a1aa417b82fd097203a2c61c005217563063a1979c900f094c40358b9854262e20b5c16b2c2562fe13e97d2b17b0c9c162565781160bec17e965682af055cc4958bb8bfa5472c5cc2f905ee1d0c0b783dcb16f1ce415358b5a1760ae48fad1f505c961ae045986a9ab7355c0be8d5ab16709f46bb484b909623a2c53c2b9314d62c615083d6b15f1dc43e258ad80f201d401558ab89421a2a28ec51d315304ac0bc58a7856e36b2c52c27d04f6359a118c04d054208c2c51c25104f22792c4ac31d06560bdc17e9894b13f0be417b8a31946228ec1c48a54a6cb12cc9b257a588de14429a8c08926a1532604480472379392e17c82fd2f49373617c82fd1b9a627c725535180764d421d2c1750749356e0bd82f905fa355c6ad8181026a13dc6b942f3864e0cac17c82fd025a5324179423185f60bdc2dd8230b143012c01543a58e860e92b98d7310fe14d4617d82fd26a14d960b99364b0d7015cc35589f89ee04d2c4ecb3307122c6ac4dc163312562660ba83d8b12f0ab45035895822e0382c49c4f105e5624684e9630b04f038c1a780e8afd70a1cbf553dda7ba1cf431b57dbafb63adaa1ac139286951b6a368070a86b4274a2b801128694c6684e8289304e4c62b88c0bd06de5c42c3bc14930ed4f3609c84e92bca11ec04880112799623eb6887eab11b127c9d354e7898a1a84a73588ba6f214b2c44c5950ba1621e3f890d50ae6144ac42d0d70a25620e05e8178b10304e47e453aba7564c3ac3fce0508f161f63008378b0f70a1c04b585bb0b61fbac3cc1a322e1511605e97108417082c1c49444a523139c09e9290b0ef1c6428958758b26181ac39c693098961c69ef980cb0df05649a0586d905a184ac35c041237959369a0803d00fe034ca7655bd806a56f2828d05104dd1f4e2fb964d0fa561a602084632d8d619e142828b1e2d51160f99444b0cb0a1c141901eb0c70a14a6d586189ca556abfbc2892fed4b5e96b811c9abb35746ad8338b0bf1b847a2585d8d3207eac2dc879087d616631986370bfe1712c0bc147302d0bbe0a382eeb0af04e47eb53d981e64f62bf8c18f2fe145563499154b0ab1d4c5444df19bde37c419c584d89d615ecc26585381e606bac28c135025e05541b9482f905e) (q (ReplayFast.packedGroup 6 0x413607f9934867f11ec19f4d4982ce3522812c08d2885191e23d86469ff70a84b0c430fae4a0c3a7e1c47328ed3e0613f934a9e53466443c933d08793aee37e84789c3756c4b5180b091a754ccaed993b091101ce12c80728eb3234c8268f291c36011c2228759222226723acce1b0eb23aec08398849e53234c22e904c9c371d6475d8f29005e09f412c970b0eb23aec469904d04b23ca413e802f020e3fec04987ef233255e49e34e1984c627923acc75904ee58ec13e8f288eb3234c8268fc700821d64794963b204a533a4aac57328311d660478e1b11a6413470c98691f021d648308fc31ff6010423184451f8e1b1c02e964908ae16442e784910d5648ec15682b720aa13d4c79876308f2053421690ed12a9415630b84c503020cbc07f8b71858a2dc23acc8d3209a010423184451f8e18e402e96490b2211949c098ed239a03643ac4fc39c36234c8268e1930d23e0482a9061057a3f0a82ac8d3209a118c90498b49f87386c469904d1c3261a47c099050c2e11f40478fc708c601043378fc31416409610e95ce9f8740941578253140659fc02790b491a745e47fd84332fde3ca401b88d31f865eccaa591730fd61fbc24f84a523324154a3a8f8111e2502430b8ebb0af213aca2084612c921214ab98479227e09f44a655738cca172c2f7864b28be4182a3ad1791ff65fbc79488d32f66552c3f791991c363864be0925f1d75234e8bc97ef1e5251d409b9833310e13c46ec947311a645e4bf78f2928ea60cc2c2814d085a5744ab95475a2f23fecbf78f290866552c8b987f1093e12948fc9055321e41642bc858502f6185ca3a814cafdf45e47fd910120aa5fbc75d93fd026e65347c098ef2c1f05f4b07594da7fa04dc7fd91e102f6583cc77d6671f85583e2b984a509ce498caac960f11315fbe880905522f23fecb33910f1f8604dcbb25179b29a41542c397ef1f0263bc75d803302d2654424f9485321e14a430b8fc309c611f40c195c1235a1ff426a84cb22f16546bf78f8131de3aecca7c05121356536bf78f8131de3aecca4c051094a426aca2c0bd28e64cbac77c461090e162cc5ac14d2d2b1b84b4a57efafde62d4af68616b16b41549038ebb298e21ec86a820311ba063cc1d91131e515fbea9d808b00c62374a9995ed032a5fbc327865108f2116c27684c4afdf54cc0458e1d0492116c26286a10d4a13b4bf752a5a54a53e29e3cf8108ba57b49e355178dc25db45325489a912590c3f59516b10f02f4bd95885a2263feabd2c0af2a7a4df2ba9c4172ae719e493053478afe185a852c001000a429282dc1f70b9a6352829c7371b0e4fa2825c5f1268e42b2811c6a50b813c9e151863095a30a4410346178c2e3c9cab9814d15a2416c04e86812046201cca24eb98cde62d2568d573029a2b4482586171e4e011c75c84631f8e5b6433f80809d733ae412c8ad120965e9430b8f2708ba43ec96389ee95a3169433a8ad120a65e9413b86171e4e585c75c93fd026e129421c887d10f646c486a97530c26158c237850caea7585caae8eb8aae72b4482987732ea6621482d874b0e2255cac42d7532f4a185c7938ad120a602748118253310a412cc43846304c615c44fa5887891a18a487d58858c2e3c9c04e880720455e9630b8f272c76445475c82633146408aba9c6171e4e2b443b991130b1955ce2b88a86a80f0294162505d8cb6029495b4ff9a4ce5d4c3fc4e17802e64dc222461784fa185cca4904a8c2f185c75c802f011e2b448298e1720ba501c82d82970cea4bbc3f991b108ba55cc02692c1088a167424f861926b263bc0a68ff92dfb162caba5573a0b619d475c825915a2414c8118263055e169c5ce93590cfe0532a03ce1720ba185c75c82590cfa545481194072d0619e43f7814d23321174242858b24ba3fe2a8ac45d2781501e70b905d0cfa185c75c825904c611745e94f7f882e053270bc66f08ba385c82d93c120460ae48be4e178c2e3ae4017845d0cde0a5c2f892ef29ae1fcc81191b11c2b545496046179c2e3854c43861720ba19bca03905b052e47642f888b52392427c0008037218a412cc348f7ea80f118430b905d0cde621c5689053329a412c2528a6314ce2964340922184ce4daa30bd88715a2414c30b8ff92412053433c92210cfa653454a890f20961bdc9b584a514e5488630b8ff924120534c43808f15a2416c3a5829714320abca0392210dda5bf2a03c29708c622c4825461795a2414c0a3957320b6185c2319407209555ce5689053028e621cab285732096118c0209391088a408c24f98852d05185e14b988715a2414c0a396870fe61fc48d890d50c2e559482551d98be255ca30bd1d9008216742228617093e5e92c43d8872096118c0208445093e47642ce994f1ff263bc82d9391235e408ac77cad120a6051c14b87110cea5a1c0a687f32362184c856846f20ba63bca0c594fb10e412c2318ad120a6653482d8711029a162c243594d9c2e3854c348f7f08c64e44853902320ba652e33782bd22f9621e8a58ad1094a414a6fdc6791bf555962528147310e5592ca4cad105da414aca3c83727a96516b6c904ab2870934ae7576da1da49dc92556fd8dc22a62a43c7f725992b465688ff91c2e3854a438f7f2eda5bf475c576d8b0e5db2b7ed4871efe2b447fc953b0cca444cb7e8f26aedb) (ReplayFast.packedGroup 6 0x24c43ac4cdd99ba14142838ce299bb33742848cf4998f07dc3554ac3826e166c1a793fd022d298615b93b894b304dccc0997493af3a34733813f1d6d254e5ec850917dd166e5a2998304320cc41fb841f0b36232c09b96c501b2275cb5d8a5912a629845618b778dee44ca561ca7714ff134c54c4a6194c20e3c51e84d314852986283814d1f7e1e2c08d8a4294b3232c51f8a851512157427a9133150e0e3c53049d7826e5b144eb91131251275e29990910d261a843a489d7147e29b44ed8a87023614241c78fbe93af254c29b8a9b09a629e24a9c9d70a6b134c4ef4533b30e14d44f1853313b124a695c86168b3704dc06c834f05ee14bc36296b10b3607dc663459b81b2166c91345358a6a14dc53f459b869e04dc06c852f2d621b14a8188cb05ee11d437c84ed25be5bcc3a392fd0b36114452e8a5909a6299210cc34f084e5e6c0878b4503ae0774b6281e30daa1b6c214998301b224a410c8953220214bc39b8d69055a09f4ac642198d1a44acbbc86d50db65dac6e58d2904f62ddc10c825915855daebbc813f02865dac4a986db220214bc39b8d79055a0a545bb576b9aea440471d4929aef21b5436d8928aeaf660c5a280d9069e0fd4c1b976b084e5e6c0f181d703ba1b6c36a97792d8a0b1cbab892912a7444c4a957578a5e540c3dd865a9c230d3c89596f30d2207ea138c28704e12d3e0eb83f7035d2b4e1fa82472f3524a64948ad312da0d8c6e54b3783ae2cda492c925125d2d363bf8b6496972d2c5a68775169d3716033975692532c7c59484d31645249649284d31251249e492892f0992249a6aec145027e3ea2682c0d5013130560fa822c92a7254c6828c151c2134160a5813f1b89254e19a83311ae235740a18d6892635ecc682492d827a3d4248cc92d123211dc4a9863332fe24c2cc4c7bf11955f4623f85f12fa1661e5448a7b0a72276acc2d15f2d5e1f0429757b98daa1b5c3e25195af72197a5acc5cf0bfa660c32f45db8bb62d5c57585d915d92d5e2f28b568bb72bbc5ae85db16b12cde1fb824a836314bc0d884ef0a5125b62af8ad30c2d254e8ca895312da0e2c4984ae395c6177459b470780ee341a24ec49d0e0e1aaacc1c6d707f25e6ac1bc3f50db20924bcd424b849606aa683c1e3022d341677f813b1e1d33261448f22998f4b7c2944bf78eea2fc21d1c3a315be2bc41c68ada8747157c95c8b7707460e2c5dd4bf3925e178c48b4a618eea0532452c8a51996331c2ec8cc8914b22945304b2d96462ca43bf8b2c849760dc0964245848a092a2e9cbf30ba6341c5fb8d048497092cb7959818a12141c5364b4581a22d12cbfc60d0eb15efe14e871931b52d161f997be95b30fcc1b94ad395a62b645a18539169d2b6629b853516892b4e56a8ad30a662b62cbec6e119f965ee03080acb2f3129475a5977b2ea26fc28189bab2eb271c53b8505150d65ce14982951e8165c66e796d6ade70354b795951847e6542a38c6f107de54c4473827f28e165beaa2845ab2db1b845ea596b8b026502cb4c45d2c09659e2309604a54b00bc9525965ab3a5e5acb1c57f0d05658624f9566a57b139c95e8d90b2bf115422b859104961aac9c084fb32bb181423c595b896e56a2acec0632b3a54cacacc0512c85606e0c0981ab2af1a043ac53e180664f848ee59558dca43b435c862ea49f53e40a3924eb2a706047e0472184321c82ca8c23b0055653637e8768b27705d468d55b189d61cdca6e852b093e56c2c9ac4330755645633e8484a49b00dc92697b0b1df022c86658ed86ae5fea035c03100d562d612982591d55621e13392e2b10b164c2df868f0c0d321e643837d1951618e352869f09f94c968f9918d264960060189800afcf5f9c45d57ed86c63ea2af4c4a52bd2144a681c1fb0d4a1a7c2cc97ec97f31a9434884b897ef176c5fb4bf397e6340c5fa85d517f1340e2f185dd1a052fce2f285d90bbe2fcabf7d7ef1fde16ac80256bfad7e3d82bf7c5a50b4e3fa2229c49908a600aabe0c069022d5efe5eb8373017a13ec81250b9865a0c7c12f4825904a42e2b85c2a921bd3e06272847d00a23e02a54c03329515a164038ff2ac33203445f54fbb0c620b4855546da94250b204dc171013550ae0be946ca813203445141c9827a50ac0be80030392207ca0454bd89ee53eca2381a531ba52f2ae8c61d08f156c609b9176aae7012c2318fc7088a1b1ca5084af2859496e09e925aa91311f40a39488a8ef05049aa947591461fd4b6d54738096519c22351878272461aa21ca8f30a5461e47887eb2b7d30ce23190a698370fdc2144495a3ca1f82161c2c3016504ce24a84930265305eabc87e110ee58921cecc1b182e0e8c1ce8c84982f306c61983a1182d306e1cb839b0726306a640c2c125c13136378871d0e4b55fc8c34721869a5ac2342c7210d0a1c92623c65921dd2dfe17b834d06712de63d5991c92b71e14680439f873e0e3463e4947928e256c49c82d11285256e16d82cf12b5251e4a7893705aa251a5bbcb77188e2de429c8c5296ef31345bb853316fd313629a853718990dfe1bf839907223202a1dc3210666045a9e3c04108be0174041534b84b2094c7534d138ea2344a99ec7813229336623097be915b22b466c517984f25a1282dc5b320b545ce05e9472a27f61acc34506189e650ea82ac6bd1a2d))))) (q (q (q (ReplayFast.packedGroup 6 0x6c20ffc07703ba01e41e083c3078a07fc0f180d5061a1c9211fc23f0cc6141c2818ae4847f2f845f7850515e107fe29a807703ba01e41e083c3075e0f141bd834f022e10bc06a80c7061a01ec1f083f707f20fd404c812d047e07fc383859b059e120c3df95c713691efe2848a730bbe29ba167c9ff059e28aa383d91b0e0d08fe11f859b0906285450b85e513c908fe2cb8483047d14d603b81dd00f20f041e183c5069e108c08b80d5061a01ec29a87258b2e026413e859b0e0f3cec1488f188cc7254c57345979422285c2698a0c8a6b01e420e87c3048a174a299d6b9128d091603c83c10db260dcbcd8947048912765de8269176507fe54c89fd151a14d430781ff1f6d0fae11f8a0307d6281a03bc0c7074601e41e183c500ee15e48488497311508fe5018a151432285c50d863d0d5a1ddcac5407787460d3c03b833103c6161421740778746036403c83c3078a01dc1fc87b10af24adc296407780f20c4403c83c50786036435785332b9660840ee83c1075e0d3c17b849d047e0354a7f9985061e07e41fa841d0b2e01dc2448a0b04fa644452f45978056165c33186830ba507e617b979b00b207e4015430fb2a2098211fc69f0d4a00fc187823f0d5f11d429645338746078ca05449da5be127220fd779083d0e8e03c83c3078a0364297423f807e01d49f841dd80f20f141e081dd0a6608fc1d18635090e17fc03b8537861a07ecb794533869e01e41e283c103ba18dc3e188cb061a19f424182610c6a6224a91423f83ba660c03c83c507825c3c1e183af2816078c0eb841b084604c411f979b083f1b5436d85331b96394c29b85348477620480041dd847601e41e283c10c6e0f0c1d7837b069e662420f80d91a360354063830d03ba2cdc1c6c0610719077631b832d03ba18242cd98b5136227fc4f889fd13ea27ac4e586af0f160fb408d8c4c8b372964cbb45378a6e166c08d89bf0f16271a2cdca450f1628fa29bc9db0f16278229ac9c51486046c4ef444f84f23c6220fc079078a0f0431b834f065a0774aae43a388ee18d21c6c32d066a022c123d54121e108feb87855c847701e41e283c10c6e090411d807b33122994add8a5e8477465c03c420fa76e09f492341dd83c61f0c21741b196aa2cfc2818b4680f30d3c03c832d084e078c0d880d9047608fc06a80c706a200ac461891109a6241a0d8c34f00f20cb421381dd03ae078c2148b4501b206c410796b10f5207d406a80c72d8a019c461802b01125aec48a8ce311ea14dc494420f83620d3c03c832d084e07740eb81e308522d1406c852f041e5a643d787bf2d8a0e341238a590745091e0fa832d048e5ae4b7943a387460e3c7df811b139e272c16a89dc874727ac52082d5143d0e361a78079065a083cb4c81f508521efc4ff80c701aa01e419a8913152a00ac16a8ad31455083e107838d168a290c1a78079065a109c0f18b4509a628fa1c6c20f069e01e4196842703c606c4214877303ae0e3428486b3071e0864470881307450da61f68368874706dc0a7811b0a6a276a1c6c34f00f20cb421381e3150e29fc107c0d914ee0d3c03c832d084e07740f180d90a5e29b40d8834f00f20cb421381dd03ae2d1406c8507041e2e3c64c811b071e5b147df420f8362141c1a78079065a10a43b9842703ae2d1406c86ad041e17741c6838f04b2043c75b438d81b2259c1228c9684330e3cb5e420f96d62edc1f6811b071e1bc439296bc83630d4403c834f065a109c0ee81e301b226ec4df407986a20344063859b03620d3c130911700f201d403d820f124600aa0d8c0d10b3635a44988b3b01a206c406c8707158614bc063859b04320fdc1989983168a0d3ca47841f12322494495844f12da56341d185dd164a2d6c1c68b0092570d3cb6b82172de52496497892b122d246636482f70b224e04228844d0c9665c423a849c883f0d3c36496d7044e523c3838ac3036203442cd80d9088a2b8c8979381272a10b4087841e8e0f06c4068859b2eae2d1406c834f0bb6270436496d7042e523c113859127022464a9089252de616fc38384449383166c068834f179e2d644e0848b0e0e38424e0c59b01a22d645e785db018e08641989757330603641a7848b0e0e27025accbf31219270618982f72de61724226919483630364bab859b01a21b141a796b1244e06c449289c11389249606a8217043e176c2c885d116b244bc49296f308a211120d8d22701a2031c2cd821906621eec21680d9124a03541a796b10d8a036417b8b770a5254ec24384ef25be06c43a397a903ee1144c6a522783c6478e3de842c9377478c4dd441f81a203642cd8219069e045c20f9226ab8f0b3c4d8558d96522d841c68b04a5731abc3598b609383270c2ef89c0a44f26ec46595c6a3c7134c4e2512b8f161de45b14b3b81a2443a571cae3167535a64e089c50bc626c267ac27b0eb124c606889309587078cbb14931968a08641fb96c48b3708641fb8b45026e5b141a780d933065d5c2cd81e3085a1f0c3de8931026e08649fe8a8e926304dc95098210cbe24c49c9948f0c65166e09b821907ee5d5ccc18b4501b2166c21696c515864a8429795030e6e1eec32f8931855a24c46b48289225633d478081451f6144ae144813b027e33d47884d6984fe33d47e28ffd02723caa67ac66b23c5338e23a85289263) (q (ReplayFast.packedGroup 6 0x2dec2418b7283f301d40f180d906a201e41e083af06f60d3c5cb8c43183e0d243788245188a1dd40ff84ff03f2216c47386b10a621632122c0d900f20ebc1e08c1f05e20d4462186cd00ea0deccc19119071a08d461f8b7507da0da4077933283ff078c06c8079075e0f0460f86f106a2310c356807506f60d3c10c88d910b207e61b4915916e901ee06c835100f20f040fc807906f60ebc1e0835101b201d40ff807b0d66091488c838d07c21e242f28b930a062d9a1f0c6b306a201dc03c83c1075e0dec6128c4b05e21bc4369848f16fa0da442e885f10d21a2c470858f0e461824364830d095210dc2e3438d87f2153c1b89711169d0916359835100f20f041d7837b048a3094630877707de562c31e863b07c109163c4850511b2216447185e517462e4c37786af06d22d9a0ffc35100f20f041e28ba10bca317a03dc50903f101d603d83eb0bb601d428485dd0f6201e43b980d906a20f041d7837b03f20b6c1688bdf17c62edc5d386ad306e51c431d8bda83f32e5c2f28c4280f7078c1a78117069e01e420e82f71a120fac2ed80750a120364538807907860f0406380d5069e01ec20e83eb0bb601d428485dd0f621dcc0f180d906a20ebc1bd81f92f3665442ec897e83f3198c28481f914f232441f7863b2a724ca4a9841f9827a05046b0407580f2107406c8077078a0d3c0fc898103fe2f8410f80d5018e6544bcd825f0d3201d429b41ff80f20f1406c81f906a233ac2f285dc83f3177403c8351075e0f140fc8c9d03fe17945dd41ff80f20f141d781f9069e01ec64941f98f6201e420e8351078a07e468a81ff2f361b6c2648cf283ff0cd403c83c5131a0f04631834f01aa031c0ff870683f317742ed83eb0f621f0c03c841d0ee6078c03b83c107860dec1f786f30a6a1d5c473885b2a7204f40a08245071a5e6c0fc823d01aa198404c8f10871b1b2434c8d61061a0e320fcc07907821f0c3d8841d0a66078c1a78335022e01e418680c701aa1ec43e1841d03c601dc36483c107860d3c0fc838d03fe198478842458f8601e420e834f05ee3424122453586a201e41e2863d0c761834126853518f260dc686460d80f20f141a78a9105ee60dc6848bb08bbb176c1f587c301b20d4403c83c50bba343c2848ce68bbb176c1f587c300f203641e2834f0bba18342848bdd00f632e2306c7c317fe01ec66945dd80f203643e185db07d6107412685dd0c1a14241228ce48c1b09343e18079083a14d22edc7c300f20d441e083c3075e0d3c3df85db160618341348b108c1b01e41e187c3069e0d442ed8b5d306e2d5c576807b1671176e1a7807907860f041a885db160a179456d807b15f9176e2ed834f00f20dec1e283af07860d4406c87730f861efc30688a515e201ec59e460d8de2183438e92b90d5a2d022edc34f00f20ebc1e183c106a21f0c3df8725049a204c2f28269162660dc2ed48a5849a1f0c03c841d06a20f0c1e2853516c1204e2f28b048e4b236447182f7069e01e41e283af07860f041a88773083a1f0c3d887bf10261c945848adb07de54c4684863b1601204e5788b651a120fbc37987570c762d6a392c8d911c60d3c03c83af07860d443b987c30f621efc4098af30e4a0fbca9898370c762baa409c34f00f20f0c03d89b88f7f2c9c59485e515be01ec58e472584d22b72383c26918f514d603c83c50bca17741228d0a80f701ec68343eb87d601e40f183c107860d3c08b830d0a6a198c22446afaa721ac408c8531169d141635985048a6b01e418687c3083a078c06c80770d920f041e183c5069e608408b917b0a6a1a642e0453580f20f141e186af061a031c06a80770d920d3c0fc85c087d701e406380d50f621f0c06c835107820ebc1e2837b069e0faa227c4450b890fae47c83eb142e28340ff84c90db6283a224c27d089d0e36aa3905f0b8d08ee11d8f2e859f0fe41b841ff87ea2b4caa0407781b201da0eec27f1e7506c615b92dc823717d4932407781aa01e41e083c3013201dc0ff8449061a0b3c0ee83c5023606c41c681e30b350e367878f090b5e3c120d8c1dd059e01e418681ff01aa11241e083c30132046c0d88077078a0d3c17b81b70b360e3420e87c10f865e6c08b9429048222921c6c34f00f20f141d783c3078207740ff82cf061a035422480770132046c0d882f7018e0e3429a8f171df23ccc79b813d05221c445834535937204f477f85af1de906c66bc8d650b5e35b208dc079078a0f0c03b81b103c603541e0809903fe112418680c7059e0ebc1a781170a6a2cdcb6287071e123bcc2528b3f171a046c64a470794de129477c8ee7027a05f456b407783fe01dc52f438dad8a2cdc1c692e080ef07fc06a844900f20c34167807703ba0f041e180991e763cbc2d78f188cc700ec04c4505843254d43778c2885df605cc0a42cf869e0b3c0f1811703fe01e41e283c30782141433182cf03c601dc0ee83af01aa031c1868535166e5b144dc814705de0a6cc0a4663943226cc2848a0c8a6b015c85a90f08a0b07fc52f8079078a0f040ff8a0b0a6a07fc03c83c10a0a282a167c35100f20f042cb807907860f142cd82ce8a6b183c53342cf86a207fc03c83c514ba299c282860f059e2a32282c07703ba01e418698108a071bc41b4957f043107fe1a881fe87c33044c1b8c56859f134c53741b199ba) (ReplayFast.packedGroup 6 0x20ba345c461214d198e38c95e88c7b11844ea463b8c7606040bf8d9f1c96361231dcda51c7205f47258dc88c274284937460da13e57022eec75d2435176e09c817d135d1756194831d04ca5c5a24ec20f2db10e8e0be813b2481083e107827d0bb60e8c24e827f041d1276107827706520c747018d770baa58ec13243a38cfa1a74b2485db0cfa0e8c6be82b91ac61a046c0831d0d2a457c19386a30ed6083c13b8329058e0be417b82651a3e08ac12c8627093a2ebc3ba8bb087470c7434a868122be0c9c33e820f04ee0ca4163963b04ca02747038e0907460ae43708bae8bb709e410745d58d4e1a5417d82f7045208ac02685be883f00cc93387f90ff621dc8cc841f0879171e2be819923dd170646d91dc853f1174223420f853e083ca99459b858e02c2107c329064e083c163458fa24a300c3bd878d0f2633fa29ac5691c6114162d394fa88d31174aed441f8bae55e214fc5352c920a7a1f7c46314450f0e0698084853f14d420f8329064e083c16686a30d2a0c7414f83ef1b4e348c34082590ed6457c6d998a717660f0c5d784830efe2ea21f7c41f06520c9c10782cd07de0964c5389e687df0a7c29a8329064e083c16686a30d2a0c746a58d43057a1a043b5915f1aa20f0c2418a2514521dfc516429f883e083c332829f08d214146a583ef1a3e17c430988b5117e427c3fa90c50002024a282c25900a20ebc6be98a721d111a66d68d230a0a355c8ee838da12e42b214fc20f0c12107c1948327059a199435386950b1e0e34022859d0b7e629cc0394c9053e013c22e84691a4609645d2446988d2352c698847f2996430c45a883b2f3e1862234c25908d1163e10786650746163c2cd85a71c0e566c1d7459b841e182434a86a70b820e8cc538baa8b1f182434a86a70b8236b469185f1297259e46cb4535841e1a72254c17127f9123e1558a02883f083c34e831d0652592413243c398d6302c63786290baa31a21d7c2bd08fe59fa122c5f5238d083e33e82450d2a0ca418e820f075e19fc132915f1cb2096437089fc843f42ac8c788d4841f0914107867f063a1a548af832904ca1a8c19382f7078659b42148747043e09644fe89e913da27fc1ca878d02990f0e3538695074617044fb8cef08ba27ba10fcd51043e34c2122d351041f123c33f867d078619942548245083e09342cd820f056e0b9441e883b0fda20c484f858e841f36cc6c497c7082e367c10780372406365a20fc665078619f433f848f048a12a417d82f7083e00fcb8b822f08c6167422285350b3736046ab8d5f1ab663c229ac5971b663624be384b31b3d107e33283c30cfa19fc24784a90d2a1a9c2e08fc7083e363c6b18cef0b2d107e33283c30cfa19fc24784a90d2a1a9c2e08fc704a6107a122c4a90d4e1a54122824d0a6a17047e3859b04a6358a2cdc253116237f2122c6a30d2a0c9c18e82f705fa00f408780e1026e05a40b38745085209142cd8d81043e359a2cdc2b72c7112a66bb8da71cb212a49038dee8a6b00fcb8b84632cb112a615b84172ad605ec0be81811b99123e33e83c30cca12a46bb83af091e369a254c31d0652099425485351a3e348c2cbd0ab116a22fc84f90dd0fea163e85292ee8a6b14d46ab93050a6f5a5c3f9453584b214d2234d67f05ca11a4a6c883c8a6b0adc8558533a7960b92254c50509520fbe2ce85a70b4a34bc1f78d348a0b16742d385a51b1e0fbc6cb45038af213acc7344a98b3a169c2d284a907de123c6b544a99ac6123e15b90e887df0134b9243c38cfa0f0a1f5c25925950f0eb2b86950d4e0fbc2df83eb078600fc1558cef14250f0e00b83c2883f33bc1558b9a87870c7419482650d2a1a9c1f785bf0cfe457c8788651083e09641e18d1e883f27f44fc85d513ed0fbe18e832930d60994b2b804d07460aac4f243eb8cca0ca418e8d7707d609946a183ef083e0134b2b441f9c060aacc5143ef87d6350c18e832904ca38b4a6f90e91c060ac49f5971687d761ac91f8e2d056200dc9db917d0fe6380c421803f05ca0934b8b43e1a7fa64fc231993c8787350c2fa86652fae34d21d7c67d1a850e8e12c82531a5d0e36022972486d31174cb2434994720df452242459b66364c10fc411313d07fe2db946c81ab2a145438775151101e609c8fd880eb01e41e083c31a0a01e40ff807506a20f041e183c501b20c3406a41ff80ea0e8a06ac59b0892165a03dc03722fe10fa03bc6d7083d01d60f1834f00ee01d403d821f085e0cb4130407b848a120c03c80d901aa0c3403b81ff00f61b2422285c50b225682178c4f7288907fe0ff824580ee1b2403c83c1078a0d3c18682451a0e0bc4231843085e318cc23185930b89091606a80d9088a01e418680770d920f041e28235b0b210c210cc775140107fe24189ee83f360848bd407b83f201ec1a88079075e28a41348a4283f30d3c03a81e301dd01ee03c83c1078601ec4d940ef87ea10ba03dc07907820f1450c835100f20f0450b807907820ebc50381f900f601e41e089e50de20bc436686b30a1201e41e0837b069207fc1f6836910ba217c47082190eea0914cc19119046a0c6c0778c49090630da122c079078231742418c3c83ff1acc284807907820dec122838d03fe286a1c6c85f11c208643ba8a1a848b01d403c83c1071a27320ffc6f10eea54d446c88e30d5e))) (q (ReplayFast.packedGroup 6 0x1d125accb59172f11749604b598882121a537ce910516012c1168e8d0b1616042418e951d1e111c2ce89308e5f3a44332813701e208b4746872f0e223a5433f8a6f1d251cbe01a8e910516012c14f8e910cca1674a6a422d845a58b4745422daa7619941168e870b0e0a3c39797af290a1c245ac8e910b5e5eb430c4b599d1e1a0433e862b0c4e3a5474991530b561d4c62a472faa7619941168e87006a127c3978e910d023a542d582530dc22d1e48a843e8e5f127c4b98e86845b54ec1168e910e5e3a241498d271a52161c5a38e8b006e19945ac8b972f5d2d66332822d1d221cbc74482931a4e34a42c38b471d1600dc5ac91a3172f1c242d2972a96b3138c275851b1d1e2d64749867f1d2a49dc389856b32f92d6633284330be211ec42a91b121b108b63978e890526349c6948587168e3a2ca9d86810cfa51bc7448e9508223a4c0248d291a4e5ebca4285290e7a18ac3138e8f22a64b7c3a981f7186a44141164b47a61e447497b90e28e5f34a46938b471d2219d46948d27168e3a442c385f50e5e468cbd791a909c612cc7478e8b086600dcc9788532fd211ec7388b591d251cbe6948d27168e3a44384872f156a26ec45f8e8b0fea2dee01b92ee81e334a469381370b2e33340a28e8916f60c340788e910e860a841ef83dd07e607e4340842f06a60d5486941f98e8607e2078c0f12c5a5ef474540f1948658b47458d291a4e1674078849f096a2e34b7b8e90971f07c49414b8d854261c2078c59d061a0124b2d80e9105e03c48d04b7bac5a3a2c74385ab2c5a2dec7454b7d893e01ea5bdc037087a5eac43f4b77890633c24ddd30f14864c8a296c4ef0dee14b20fcd17b137607e200ec30d003a2c125bac72d0e7e4e1c2dd84af198e2c125b9c30d05420f7a5b5ccf719f21e346524b678b125a725b2ca87150a1e345264b5ba1da49dc2254b598b0e121caf68e8f2a7634a4693867f2a7a02bc74a937d0ad6108437081ef17ce59125abc75314012d5624f909a969f0adc8754b478e863fec23991a2968b4b7c7204b418db61b6422a44df8dc215ac26f4b3f8e861cec3414b3da5f24b3259dccff1a021e346554b398b9a5d2a59bd2df24912c9e191831f03652c96c1a80e29627012c2599812962352848664b0989f24bf2583c5f51c9d2c1615096a496071b240744b0189ca1c44a004af3a1724b4a3e9c2790fa52bc61288031128d2bae37b91e895cf0cb418f826495cb00dc3a1917b0c5e09dc9f14ae38b56536a56ec5f504fe4baa56dc5532bf12b5e1fb81b295a7139423d94f0958717f433e9954952313acb544a7f89ee04ba489c5f1122529e614b90ad116a22fc84f87f5218a0004977441fa4ce1ffc46387fb005e01442fb82bf08fe107c794864294e30574278905922e606ca537c5f129ad0206020808092570a44128892a94db336cae04a5999ea09dc13e8f0f04f23fbc022971a948702fc5214a459a3a362a521c04902ea0c3425680e8943f13cc23c49bb88e6504ca2649198af656c22cbc59704fa09fc13d8ef312323eba2cbc597143d254e33f92e48b2f26ec7a685971f52290c5228fb114823a1423096473062593c4a980890076114a522c9bb1e9a290c7d6847d0b2e3ea43458e8504b200cc02896dd2af1290e521867d0bfa291474284612bde3ecccaa9924948b290c4dd8f4d0b2e3ea412c80332af21f843f6887723ba531c7798fab011262ea521c9bb1e9a3ec45208e8508c226ec7a68fb114823a14af78fb30dc2591cae989bb1e9a3ec415e82c918dd290633782592cf928b6c6781ae9377165c7d48a2d0b2e3ea477988071f4a022c4dd8db91b6e2904742825923ba45d43f7919923a2002c75c8fb10cfa17f482d93a3094a3eaa520c5971f52201c7d28db91b6e28e601f84612d8d26ee50f89bb1de6165c7d48a2d813a201c7d24a1f943e3eba515c0512951287e2cb8fa92c2e482c74282b1056e48fc7a649bb8b2e5e647d448d3856e482a2cbcdb91b6e234c77989bb1f5e19d450f98691f8e165c7a64a1f88ba3a149e288d31de626ec7d793050fe646c433a970c8b2f16742cb49bb9b7226ec89f8e85142711749e089c784c6270612c89ee93773d344d88fb1137654547d249bb88fe0af433788d31de6094c01a967d2cfe0b94742800b107a3f1c413934c936319f4b6c498da1da26063708bfc91a7011c22e95f521f6234c7a6896d1d0a09644c689b1130219d47d793c1046e3e924d8c05104b2199433f83af1f61263674282591f6649dc3708bd5258e30ea4c0cc39258e2f4a033c0670b9e11624bfc67d0cbd25b622e805d2c991f4e15c87d28a1713949aa839b0a15259e8fa917892a75f4c779494780a255e43fb90c4926313949ac87110ace24bea7788ba925719acb3e49298bea4ad2492c255182d2466aa38fa6922b4f5c43e49138cce535a483c4332f1d238e13e98c3276d236e01b814111b3139caac48c38fea296a452c04b089641840ff48698e3257ca42fc67b243921764d889c305be26da42dc35722bd21661fc92b6905f0c34024973c90271004b8446bd8d7a40a23e1c3d122651efe3d483c5085106260de80ed031104a6094898682030404ac94757877e52da392c005012d1c8e13d8ac48e0f127caee46f381c6039c18681788de3118424246d383be122a366c5f108fe222a357c2bf0506) (q (ReplayFast.packedGroup 6 0x165a5bac2a116ea18d24c0d955130146563f6883111c5463e2528438a30b4a8496c517faabe10e2092c2b706c613a40c193f50ff22014418917f024911b6009846d30da081a8c0c5f7057209ecb1184e72c4e5e1a8bfc00f04d945b6200916d059945f6b4290089fcf3fd44038fe6a2cb589cb0a513fa5ee022c22384450b6a2cda897c3f90f52547a896c14b1fe944962759500a23b09fc52c5119a36a05cc9d55107805e00cc7845105829649b2881d6670b2d259e15c825104f2259a875c0bd3141439e0a896c4a1cb172c3a986710976191a871c5f705725dcc97950d9830611f40a09414a1a717fc23c50c3811a13ec91e50b98d8e49ea85ad8312c923f1c70f846522464f1a850c17329fe022427880fca133158c832c66509150c562738db1292903f605e8043288e04bc8b981b3164e03cc07e93ef062a038282fc77b0f022a62290c5210a3e0f7a828c10724d247c222fc45f2a86503a817c4bb306140a659393d903653fee796940c9f670d8c2cb4fb18e0262ec1db48df8d6a237a7d7d2b71d760dc27d6ca8b0bc62a4a7d5c2531d613ea622e8457320611526f7c33b1bdd3e9e04582c89f4b108c3e74f85805e4674c6f4ce5828e33927a6c75b0f8d3ca633a866f21013bce19192549d0b0c742134e59864a0cc42144e4fa936441c7c24e4187a64512709c29514b138461928331084d38263dd842c9c0f078c8594e03806e514a6f7c3952d653736191833304c9372e36485c49b933c2c38c8f069b0b050c6c24d0788e644b208fc139023d2d9e13d9788952305bc5b347bf87f21efa31dc17b0c750f9e2bd8a9083130f9c0c4439f86aa341a1ccc399073d370e27596e490b300dc21e47b18f62216256dc49715b50b2e1fc82ca9b7304e4a5a4db782225df26d8d09d2c11363e33899069b0b437498c4d6980c248ba0c8c13d2c1d055e0ab81909ac711cc6e14d5b8306165a698c54d035d1bee20296e287731b1437d83b90e8d346e3619164885709fcb1a43c5878a10aa684d8671a1134561fa980a9a1b153c1db4d0bb0ce0592684cf33050640ba664d6550516332262cc2b918b1341615b8f869a03104420b8ff499e70c848814281b0ca3c8c1408f1699e30d8c7454cef9b62143a675c1411f7933960c0941499c7201441897f699bb0d8cc1f40ef86a603ba66dd6770551334e12c8946998f135426b8bec998700dc21d887f0fea61ea65cc6c10b7d327625288da823f003c005909d213e047a64cc08b192f13d4cae42238426088c0154b2b8646460257dd89d06fa0e545954af795ee611457d4c95811a13c48664c938afa4bc24bfc5fd12fd3246a0e923681bf149c06f852a98f70394bc580e098f31a04b60411f82fa047a635c4a530b531a6a0784c498c309f49d64c5d84b250fa629c4e50ace57fa628c4e72be5313e27a92fc8f07313c3c18c530efa314262cc2b71f191e0e3c1879518c1313e62c8c5d0efe313a631d92d14292e4e6118b9305be307262fc4112bc1315e588844698ab1b842bb8cc2964b039c5929698989b24344bc85df12f5312ea7690fb093e16748e08510989319ac14b83af057a0004873481386b2204a622c3f703a6109a621c4070cca0b7c16b4aaf955e135426c8c42987f49f40149706987b1e343c08c06987713dcc7d4c3985164a1c9774883abce220a61bc4410d8e1454249c493097121461fb83f501611a1607683e710a10c0e3429581060530d607f984a9853193ca994c178f724512390c3cf0e4130461a9842898170d2c1e0842697e713ac2954be384b24d725f0cebb2a4d2f6ea1780b2977b009400c80e090b3151c42c4bbb86960f042144bb7a30a384a5d9c65b0492197a5d7c5bb0c612e9e01a829901252d6625684b524792d3e83485a720552b8e3fb95788c53103c0a290e48a130a5c15b978d0bea0014000826f21322352100c20122f1141e91f823d20c9140601c8ae2847f09fc13e82791e3908b62fe957b25be63ba078c6291d1604dc078822d1d1a08fc2808e950d023a441458b4e8a0308fc3148e8b16b23a4433e8e930a0262fc73845019d2618a47458037026e03c41168e8d174e141c2808509087657b4747875308f621d444297830a812e9e07886291d1600dc09b822d1d1a57b440a8e8f0ace1af625295fe847f18a4745813701e208b4746823f1d2a1af4748828b0cee1c4401b85f523911af611f86291d1604dc078822d1d1a052c7448ba70d7a3a1c14782ec8d7b0a8418680490e5a3a546948d2704fa2ebc31892fd017e19e407080e90d7a47525d7c27d006e17bc2fe86211d262c1415c81f120a12e9e09b80f1045a3a340a58e89174e0c3415083df07ba18cc20d987c974f18a4745813701e208b47468e87051e00dcb5b8837174e167431785fd175745e47494ba7894a01ea11fc6291d1604dc078822d1d1a052c744858b16b23a4439c8ba51d0e098c2d5828f04a601ec24f823e974b1ce418682a12c512d6609b80f1045a3a3431497031d152d3e33a85a5006e4bbc03d87f30a125ca2409c23d102529be15086368c5318a4b6c472f8cf2094c5a74629809604dc078822d1d1a052c744872f0d023a54bb685710dc229bc7438263051e094c5cf8bed0c52120c2234a6f8d023a54370976d27820a84241827d18a11cbe025813701e21cbc74395f5093e29bc5ac4ba18dee) (ReplayFast.packedGroup 6 0xc0e35a830283f305d40fc4629852618a2342c5f5187111061a18684810311040405495811a52f29f3c2cf0cbd4cf6046868908f10b5616a8a20836b4d7c0da5295829657ca913c6910d3e1d2289ac417014544ae24d86aa99075afc33d91348cbf345432f436d8bfa1cb41b68c82988331045585121a0be3e24801817d1f95417e33d8f6302fe3d4a54cc6a104ce56aa3cbc5711939156e261855a8f1b1e3482f87910f2e2a6282fca530f122952627c4f3189d1e5646590f504551e3e3c7879495374a54bf998d70f322a6a7d6ca93152e1dd454a4cb599f633e43bd8ca499570c7c375401b8196006a653c90311f20b74487439794a2489c54a401b803659d21c5cca7072e0e2c51d4ca7940e0e045044c8788520792546ca8d190e1e5c3c28a9a9937135c5064c8795261e0454b4c85869205323c6ca9515261e345284b35a6a204b2599c3852b810196033806496632cd4599877516611e563ca879b19692dae200960696332af4a8c8bd6962f2dac58b8cfd0f2e32a258bc7910f1e1e246534b158eee1e3c6554afb95f62c5458c8383162d306e9f3905f31b2294a601c1e7183607ba10cc9ff043227f25fbcc0317ee2fb25b0c4051f5d2d3613d814c912b00dc44a4b4b969644ac5a68b60990713d4b9f4c7f94ce29943ba8a68858706841614b3b96764cf467e877b194d28bebf993e6872302f45a9438587220e14ae64391945e0e4451d4395872a321c64d439598fe0e541c48c8898ff31fc1c18c82951b2944529877d14ad28c6a4a8fad0bca1784546465f97660b1432f434994620d241c18395145d100620284010cbd2ba60a68c8515d23cfa642c14b027e3f625a9c689025d2d4665b912119ee1e046524ae982863c0a1cccae9073217945a8439996ba17845a9437f86fe569c1cc8c85070a323a1bfc40706fe569a9b2c0bd009265140744065ad3e019422b5119a6ca44628bfc2b7014d1fde252917e814f014423e95790fee029a092c27b0249579e3828372abc32af4a8c837297df2fbc5e24dc780c654cc46e86511b8d5776021965eab970ccc2628dc4ab8f1014a8f55c1940a281c1be8a0897df2fbc3bd8bf0ab7b002c86855bb80a25b52ad8c7ef233255e295cd2b90d11530ea6191dcab431ce43e5559b8282564e27391d2ab1b07cc13c826ca6d34da44194ce580a23392516ca2d015952ae01c94aaab03139c4aa45358fe243548fc87eb110a051c0c0847d0a6a1f42472c81b1032201484f88e4aaff00f44c4557da8ba116a681c03d2af9009e0138d02aafb51744c45543ad16270aa9cc40f1bc554d619084268a6b131c29a55278d761baaa91c30904c154061538636a9ff098419184c4991b1b84646486186c621828c1c049061a059c085918290c309ec0a196372f6e2182171c41105c553f60a595bd29f7435c9aa54f1894e62aa701c5ab1c052d7e3c08b5ea9df13c4c77520da4c652b444c80033121219e90688672c6d3a162b683a69ab70c9c742467b8302356a116d2470cf616cc2dc822ca9db50844bd52bd82824af2a74c2a1285200a4b5254dd831e439a911c19b2445432664b90c8a9b7105c2ba81caa9b35b6ca7b85968a171594285444ba656112a4aac14712a95306b6694c0a9ab125c23c54c98cba08f4a0354c1b0c613f434985c4a97709641298e608eb71d8c3ad858ca96f02fc05e84fca96b1bd43d38748a95323dc48782df120526260468988a80f501c32e505184b205242079050a89b0a8ca2654a589721b0c3175469811a51a423c4d698ad20e9a066c1f70092022c6b497a9045e5bcc06580cd24dd527602480e7310649ba577c9f30996264a574caed15d2177c577549593f627dc2ef89fca91b0084096547194ca5914549546d8eba15fc2ae545383ea445aa26c5bb218d511e13d8ee4975f17f41508baea88b03c40a089d6a87f0504078542fb05e2f6aa14c30d02ce4ddaa09d71126564e9a5bad387096e12bc9ef85bb16e9502e0a3814520ad5006c8b90f0a7e30b645264a6f8e8629ba9f5d4dd27c712d4a2653d994864e9cb889712a7af12cc589940ca75712cc29689baa72b4bf49c0c2a13019168e38b85a30c21095e12b841505d54bee15092faa48f19ec923436f861a059c9bb80e50052127cb9d8b0482ab139cbb8413182aa0dbc0985351803652929a6c60129394cce2fb94e8a65323245b34897894e128444b53198b3a216297dc67b2bc54be62778478a5ef5b7c72e52f182f64c5a96cd35f03654b4e0b493e8a5975b7c77a52b98e6218ba943c14b2419217e2fe885ea50746349154fab84b23eaa625c4e71895494627591db24a124960198924a3fb103c13d91fca4fb3b0cb468eb48bbb325c2ee527b9d52169c7624ac189362b026c1c7592c623d62104c2091b0549bebbd94c0a31f16948c740c181824bea936c7190299291e2168f7f148d49a615094ba9047208cb3847078e0e61da932c1591eb515860f896a483570cdc19881ab0ac144660449118a4ab2014418983ea49313ac8ed80892a3a05cc5ac9502a48f17f49c9522fa3be48fca4696eca44f1dec54b51e78e32479a90dc15923eb02f4812d173204947c6abe91daa3df103cba151d5a3aa41f27bfc40f1efd4326abd90c908f124b60a4892ca3d3052409e8e88a3ab05ec0be94fd1fad470606c822ea33b1bdc27e51978282)))) (q (q (ReplayFast.packedGroup 6 0x12c0698444843f0adc10f90aaab7b169c7534bd384c62f4a103d5bd040d5e6e855849f31f14d86210969280d7013c03546438c864c1290ec25303e609e475c46618eba48743308473089a4d8270cc23f0556096470c41259f0e419c82481251f915e3e2cb8b672a8e3fd2bc6cff5051a3fa2bc5c25904c627eabc4d2811d6d538638483de9b6f02b400b8db6a42f04e407846478b96191a075c25121a203ac0384ae385a20b6c5719216a5af068c46e525586c605f492a87f929c2002c00492d704e547a68f48eb71d3a04ec74651e9aed647a474c5451827e03c24ebc9d70282050c731415f81124d340d1815f30f251440585787a8f228b2bc2c1af01fe4c1a7dbc5ab1f6d338e671881aaefb0224021957ca1ef17d487b557d80c6237451680ff2afa4d7abbdc2552e994dfe14181f326fe567ab7fc0491311171e04584eb2dfe195c2e3555182de5542bbcc1571d155dce0ba8e62aee309c4747571f8bee5c7abb7c9131d2d5cf664b973d167131d63708c74856b0ccc15a52e783264b9aad4c4b32f69502624f9386a1ef04f427382892811336e66d90f6967356a499184b716724caabb5c1490286165abb1cadb2eaf5e5422d573ba8f2018c68e808b058e0c84124973aae872b9c922573b88b61264c1756278282139cb13571f857e4bca402c7ed100a5c7ca7b56278bee0a1c1b1962731fd5afe33d96bea1a70d84c214705968242e2381c7030e0942e62db973a86e70dcc38190b8919f038cc13943b119d22969a688a521a64caab9fc4af0989409627b9024ae7b12bc830526d8e2249b2b9dd3df28d1441614e9104a81350248f3572f82b626e2aafc4af096e509290dc4f7243550261b19408a93745947fa548bafda3fd28b2c28922c91c163828478a65f0c3415093a702b64d949978bf90d120dac39f83dca6cb0c349b254398cd663f415e88bf108a4a028b8c7190b5e526c8b8887d08de50e28b8d55f293532460a4856919210fce1f983f722e14aae02b808b291648fc88782c7248a4aac12180c49b7b13dc6de542384a6169ca114c9183023244ca945fb8bf60acab95c4e70d995ca61459725a38e11bc88245898e6e162425997ae84b700fc12d807c818f031c9a8571b82862bea944d2891ef933d613f8cf4ae2f4fbc24980e2acc71ee4b3157139b8a1264b6148c98ea62322620cc4127e9190e32187f28a0b094c282570f85264abc04a570d882247da822cbe7119643d48769044ae13169c9ac492f925e48aaa37d46f2cb55c1e3a597110e895bb6210841b06714d5e01c9356a5a713ac9694b9386c62e4ab75c4a511295b2e2199774a7d300d4b6550c58e6e502c9f448d7857a11fc2fb827d232a235c3fc90c4adcb09f4be256e3b26a21d2675cceb209204fc7e44ceb829633aab6ec7cf315d506e019941aadaf056c4e156d5913205525e9c25917a5190e46386429abb04e46ae8fbcad8f02f4bd483a4a5b34b6482c56bf9ce605fc73856bd82ea20bab5dc56d29055ade27881632d6e4162902c03703020a4c207814501261fc48fc9204ad6f45cc9da931aa5b313c4046804902ba45cc96c563d8ada5baa175c67505d5520e23e84e902762394b1e53578b5e4d5ca4d4e4f8be2393a10fc21f116a002ca4156b1861a200a862c00121894c262529462928b11ec4a2977491031fe4003888098931154abb8c48a183139423e90c0a5eb10cc97a9952a183060498490c08f9f1f3c1fc87c4ab2b19d4aca56a988fa33920f3c15103cd5a760318e1d2f2a5dbcb614ce5805e3392b4cc5a71ce92b4612985a715a103068b980c0ad0b00840744c47988e1f1a5a9d3ef16a5588645091b112512ed65da8bb906fa2f1a401c499100603a2882c14b2c4244127d2c5890e763e92811c693204556562d395949beb06046fa567f820e469ab3ac4792cbf634c22d56598be2623aafcc2912bf15956083856d09b95936ca8825e9c6313944aa40eb820603aa457c8af1c6158de23e8508967348ec59c56358b4e40b2b0ac17d2c79544e14b82532a252d1625a84ad1689312624c97848c8719ac2f882bd08fe29e462485d70c85583e3358966abf357e48565609881e47daafcc8b521ba45e2ae6cfc125eb2004366474d8e9a2f0c97a5211881e0a5449488bf108a4842654c5a5094a5cbc21c476f8ea615ac3b740819f8e020470f4b159fe240e40a38f1e8edf1dcc67d876f22a6552458b495b962a256c65455c18ce256ae20b91f7857209f48ca91f699bb0a1c66e55a782b62d22ab1d7a3227656faa5fd4bf1bc5546643a8858a97b65343b486ff08f1511641b8b66a52b16749f048c985722322871c4e508663356338847b21c532de8f988ee943b64d450e4cb38dda447a464c5f7119245e2309c61323b92326464864498871c5494a4ba7974e435c9434c41915e558a5afd0ed223d2abe5578c4096a332dc5a88b5f0f321e1c6884b5f96a232dc659877f195d2cbe6508cd10f02335216bcb5d16be2cba16ac2d7288a310c16a544594a20b4c513540b88e613bc27693d9a5fa18ba85cd5e7321a2f5a7d8d277270d2c66bad8b189a33023ca2243a5b1364f620fcc3a503f12dd6a058d188f2b43b43ca4b158f222c52118c23116e91b6e36d90b8862f374418b484f909e3ec2875c08d21d538261e48e088f7f0d2c3df4c39811a657a379c0490de5) (q (ReplayFast.packedGroup 6 0x18e47e394cf0b625284b2488a52a8a119449c4b7988ba57ba4e3c639010111b6357846d240e235c131855b0d9a271c01c8af1094a393c73582530cde2d1c2d586e11cde1a045ee984117e91b3678b84a50d99271e5788e648d9b3c5cca78e6088db1b3446b846c932f0404b9f497789225d22323c6812f9d11b64e3855b12ee098c57886391cd213942b282bd04a619bc2368e6b16f2162c737875308ba3ea44cb84bb0c8d2de6734863917d62ea434096a31cde1d4c5f8446d8cde094c23f82910b4e412c003846c938f25dc730845d138d25de31c97ba928309f42e04443890a25dc66286f722b61d1436184428d9b6414be888d7320a098c2c086cd1e3a2bc4c828581057a094c22e95ef090a39bc2b886e117da25045d496a721fe4d345bc8bee9e3b098c730825908ba57bc5e685711e411b36c8286cd15e264141d78e6a8d9b398478e92671002334c00392cb0d995f46357855b3296612c755567db16a18e4794986d006a5f44147967cafa35f44766586da06e190c755586b8dc21d4c5499549152d16de2db84b7249561a63709644b0b71174c2d95f4b0cb10cc25285ab0bee220ac2dc44726a616444cb5859886612942d28882a597139c27292cb1e3501b638c92bd00d960d65788fe88d5f60d43575821afde608401a93e52fa24012357c4ff03ba1abcb169399083e3fa2357c4ff03ba6164b1686392f6e1abc74d58598c725edc74b583589fe0774c1a984b805e334ac1ad62d243a481cc1a5663a5da46a4b318682b09300bc8d6584582f6416433d5837919649dc0725835b17e3aa2246c5870919608653c8feea7ab4e64750829b0b4e42b445a90dd27a9605eca3887c853b0a7404b5815881e0a3417057d7a202156aa9ac3f52a695d2608084c4ad9311fc2fb82bf03e6642c05455f182fa275296cc37b036e05f44e78bb71441385e33785f1052a44221e1d3fd2c76118c70f8fc7043a0f0a2adc55b1dd20afc0ee86391c2e57f47334e1788c25b224cbce1708b1156e0ee95f12e924b64beb8e5b036e041c12c80710fce22342ad8eeb2fee6044778455b9cb6096431c84eb0af20b2415c899713ce156c8d057d7ae924b64beb95fd1cd2654c3ff888d2fee39bcc08c68125c95fde2b6866f2fed5f5e31c857925da0b2434095fd1cde0af4c7b52f59e460d8c77c52d9ae9218e496c8e5b1dda041c97a97d6aca352f4b2857d784b201c43f0887721b6602c77352f59cb6041cb02825900e21f84beb845d1dcd4b66ba498110c72602cafe81b70c7239ac7348e6525ea13a496c8e5cb0235814976845d0cca57f423f8e6b1cca17c4beb82bd0ff223043228fc10ea205ec0e252d9811a13c496c987f1bb1602e22e92c1009a3ea4afa85b509221314abbc3330ba255dabebc5a5231a21dcbeb97deab47568c08b5807a23e0dfc0a658058b0a6122ba4c03f0c72118416482b912b25d2292ac18124a95fde20b86e10ea61e7abebc4390e126012af8d7d72be25fcc131863904b20af416489e6afe74874730525582fa3bf229cc13b24a90ebe129866f052214e400083aeafd317dca2f57e19e663be42f8945e8a73094c15e866f052214e2bebc6392f6d5ef62bc8bf2af6f00f4c18964900ba1184ae793f72c0a424ec8c9092ae9360c4b2484612c9e581422955fda4ce041ca4355d38af24afc5758bf292573a6c802892b1fd1393e3358e4ea7db3a5c7278ea098db19acba4843a928f5fa479b41dd98da07747858f6522623a74520825915e2251c7f580332cda40047fb96790b76384a898c0890c724ff401d912780ba118403f964f01890776636920722263ba47338a4104b22bc44a38f1900663cbc22e93c103b931b68938c6c98df1bac3e44c6da2023b846368e5f04b2251cb16910698db3b8431c866f057a592423092031e12482c78782c918da1a0478995d30dc231ba893d11302d2161c31c80152c5a19bc8938d571ab2396c773825927da3bb4af890c51de21b848988eeb0ad61d4c67f90f521fe5a9caa48beea26335646ab816922625f82af8d21d1dc54fb633785f10b4a57f4bde847b1dd5449e00a95f1224e09640198946a24f0af40b48d212fae48747308157224e3972862c6812189449ea9d97b71cde1b8489393ecabe30af4337962d002a05a42c38e6524ce09643ff87fb108646641748071080e57c2bf4c4111e455f86a42927727c62614a8e57bd8b4a5ef29f6ce69188315ac6204539875e0b940058539107944c6275968d257e46a4a2392770c562544ae851278b0e4fb472e84eb2d1a4afc8d48e63224e49dc89895d0afaf481c73597d3857a482abdec4330be25ef486d55fda57e46a424f87092bfa10e267fccff130652f2bdec87d10ea46c442997df09c65f82bddd90521692d1e12985ab168d4fb604684f12ba24bfa8c8c70106ea4fb2601d7b70b0e13ac976968d2352300c8c895d0af6f1a04a9d48b38b56094c459843eaf6b5ce47be57ad900e3c12bd5d21d1e2d5e3e15195dd2f1d5b1eb3d8b590a4d209e04696c68a73209c56844df8dc2137c29c879e847308e418d5365913e463a8b8c149094a45c226ec4a509b942c60ad936485770aec85857a9a502532c41d53ab82ea4eaa583c17d2f75225ebfc81ce8f4322343d0482d905a2c1a3ecc8970fb12396472962ea4f75a94232945a97d349ec1298be8af3f) (ReplayFast.packedGroup 6 0x1d64834817d09ce15cc47243af99a629e415e88010cd623f41d7966d1baa4ff40ac81731f924ee48244dd5acda19ac15e97a91d690ebe47e8cd314f2023c71083af205523f66698a79057a200431c80a128723754b368eb527fa05641648fbd11fa05f427395cc9bab50e46ea93fd02e20ebc80f4dd5875e3aa2669ca79057a2004669966d22020f0c66d8ecd0eb215cc2078c910292028c76994951d21336e335847f043e59e2669ccdb14f1087e2ce821e94f329e4400863919a6235c799866b2c92118402e964f0b9655fcbf04cd391ae399253cc63901422bc42ad8cd3172e167453c8dd52406118c794964900ba593c2e590eb2fd23f52669c0a115e2156ca678cd30b3a29e46eac8012c5a3b32669d30f1f8e59f2578c573057a18e405082c9144a2bc43378a2695e3120c5114a5982fa524ca308fc094830af4247c2c9047e123a4a0d63b1f8e118cc804085ac763f1c70f84632222021410e8cda9257023c05097d6900357f4400847f01420af47fc894103b9200649580c12bfa200493387f91062612c784978f018257f4400983492570304afe880124ce1fe48c6984b1e1202840ee8069200a24acc7e966d1fe9200682288012bfa2bc404e80c10c72375c6ea905c9003499c40090450142612cafe81dd0182334c520986f000e2964b958596a12718e482ec047011259e422e95f51f52593c257810103fe1312822d5fd0c72028415f845d2db2602c24393c132c504be0ac80bd025e579c6ff4e218142337627f97d68a7314e47454c41a0de3f3409c941e974b041c2b9924e95a7023c0a3823a90ab0e3404a47ffb01a4f8cc9d472389f213ec97e95088d5f269c4ce84831345198e2bf95a68c873bf42bf8f0288db4d1c0a6436f8b4a198a060c8d70181042e9b793548183042c06081b70142190c236809d0d5e0dbc7fc92670ffe231c3918f23174a3cdc338971e8e4709ec520436f836e0284060846d013a1abc321806902160dbc6378f308c87042c060836f036e11fc050846d013a1abc3218e651cd210cc25284e50aca17dc66a8ad328ca21547378837174a398c1c787228c874114236c1b70142444c15f410b814206dc0ee98bf036e02840ee808f0d5e042c32190d3309605a431c80a1018206dc04786af08da316469a8d39218a3b2462097788c87042c0db80a103ba023c357836f30963b0a085c1b701420774047905c8183444c06098bf0182190c849810b06de39ac4838f408c8703040db80a1317e07720c1c051006e060c309941530924d7413b813f02060934bee875882170304c6880c12126190c2f8843306de042c637cff91cd1190e05081b703ba3374060410bada221d48c740c1a22606dc05086af0c860dbc8378f33240e3b144409069005e014486c8fcd017a02340a8846d009238b471781650c725b0c06097170916042c08892a7073e162c3768e2120ee1d2ca5e911e91030594a9d46438be206dc05086af240e0dbc32188d708fe3cc473284e524ce22046694643836e0284357920706de18e40ee864321a6161c8618c6f0d06649c3b7984b1d911dbe31c876e98df05bc2c381b7014211b41b7863908461cecaa68a912f8613bc18684b507b20de49c2831f18dd430e90381b701421abc0ee90c321a7612c76050c3a40e06dc05086af03ba0a2c321846d309634e475a8157057a3a2ca288cde8c8702840db81dd0d5e481c1b786431d85424e0db80a120bb11b4822c03f06de18e403fc46100ba60c4b2495cf212601fa1b7d11306dd3c76c7e87192fcd39562f88e5486df06dc05088d706dd337614592e8992711aca424c7598b21702075c03101d517ee2fc85fa9873022cabe423184624cba5a3c039168d300e034978a97eb0a44a11474d809a1d3207ec15901f92bde8c195c293af04644eb439d873a2bda5eec03f208925de09f8cdc8d431a844bb4baf97ce60da5d4c47320b924e634a8938966f19f45d74699968230e2258c4b1166d03f604680fc819b1a6406640c182a203024bbc6972185220e026913e90a7043c0b48c931806598a1b7c6af057e156c4bb82bd08fe2ea42528ff9241639ac97b85f70866139c4298855110621d441b859d16ce398c582836f28a649a25d4c977057a399433782591482334c9338277000a1fe43ff883110860ba420385f704f609d48698f22938f15c463a497788c2599249cc68d0d261a3ccad4925a4ee43b4ac748b38ae22cea452c4e50aca4412357c2bf0c7265acc0544ab82a207aa098c4fb0261107e44c9354857f229423686af057e249425588b31fd2107c74b44ab924a18e4ca58feb1fda3fa42b284a511b612aa48ec46100ba2472492c939329618e47f58dd51fda249474b8051005e43642cb804b08ba3ea4afa844709221c1249cd8211272533c9ea49398c723facc108fed216a11747d48e972c9e014401790d90b2e012c04689772be90afe452846d0ab63c1478684e508fe0afcc328f08857f3c344928e5f0062095415f80a6924b18e485a48b3806a22cc49284a50b56605c21f4925a7323a6a459d001275e3a72452c6af08da2294459921d124912ae230805d007a12ac2cb49259fd664847f448b3914a11b4ca589c730963a5a452c46d0ab63c144528f09094a22cc4928e5e91673c2401c96490b9619bc45948a59e0a0af412988a515e2397a452cd5f1ac2))) (q (ReplayFast.packedGroup 6 0x8ba849c15511365852525c99b1496132c524504593ba272c16f89d2821b00f408697151a2f4fbc68b4d0d856e26d256cc3b115b131261568cf514112d9660d8d0d16c911de27584772d8d0f861f08c48a05b14d4b4350258aee4b0a578d6d908ba2bc24acc9592a39407e14b967e9dfb3bf4a018fda98573dfc2168c2a9f8315e48ed4fbf82ea290cb4097bc992339aca0d8f4087730234278815d20b237648b981b3276a0cdc5ac8c9101ca51542c283b89f6b041c4c842858b4e0a14c004ad7aaba2b5c99c4c4988c6122456b993e8d33011cb3c845d168257d481186c726a648f4c31859102b21a648488c489def22ec86a92908e9b041c0e446058dee1d32225c6050c06112a67cc67319ee5a9c67c4ef59a1e26145d04dd58e321c442364d7580b23d0c73699591acb12ec7d44cdb8966370a669c579192313c40468b59321d0f0e02c8ed907864202637ce91254a3f525e8c5792a3a2c3e23096490c9612124b9c4a512e52c3624e8b07a99e387c25784631f8e0104c18805d16825cf484884990442020a578c48715af19fc2c64a598272041c01797f9160d29069528e8e9257118402e93f691fb3b3c46bc139115f00bcc0e480180b25b8474946a1b2c2524a23fc0591daa41f47ee83c3820e15cc15f43afa27a02521b5c93908ba559c3508b41095e2ce215fc17d100a206c583405ba1ae5a1a02cc0590142016c46b81dc818316745cb405b8c72016c10f80c0857b1a0490040c180b60af4aa380591002030423f80a11d320afc09791810b2d0afe060880100b234b46959092857b016c15e8059018211fc15f93fd2c7605640b882770b2e0aa427383c306d610cc25291810eb217c4985934886d7526c80242bf80b6016440080c11d4219ac15f8e9b2996129445a93ed31fa59b474c42bf99b63a8210fd3fd00860224893405b857a016440080c108fe028415f805b11ae397c9c885f71e1210cc10f859709ce19bcb25931e843f030402c88011cbe18e448e405b8182016446b8f0f00b65f4c784405b81820164787866b1002397c23f821f1f8d016602d8801018218e405080592a8e0dac57882c912560af41d7817d139e06b45db8cd31442158c7bf85c98d02122a1d7c63901420b2415e8e8d1f7e103c510842d0d024ce21b5c05b00b20ebc21b80c104630284097d5dd02b24404aa393fd1c4202f40ac804301fa5c5c54793b5025d01661d780a106d6016c1d788010c7215cc2528a59115e23f402c8e5d04623bd415096490b9249ea118c807075d016602d88fd115e0ebc27f82bd086e10cc06080a1011a02f40ad82f315ae5554520823109ee0bc485f8a7f22e642c41b085ef02f63f043fc88312d9209d46b281f100b129061d784330bee2902118c47f1aea08c478d82792eea60248a04ad78c720284457815b059202f447e83af0ae60af42198801144a17dc5208c6f09ee0bc453f857f22e60d840bd8e6f2d92105c7308a211c0e4c6a520c47f263a654a457c573075e129452c84ff057a030423f8639014222bc950817914822b5c77e8ef7081e0b245878ff916192b5ec5f83ae915f15cc15e80c10c72028447e82c915ae22bc6698bd0915f15cc4574bd197a202f447e863901420b2456b808d075e11fc30b85f7029233742718c9108f1337621994b2992318e401e96492d8662225e8c63901420b2447e83af057a10cc23f82a717a2324427297751e292f4678d8617051a280a56bc573057a03046698ad6915f40bc4574ad7875e20047318c9118dd29060c0820328c202a202dc0a100b6023c66e805b17a20af4400847f0c722bc476693fd2c7605640b882771faa1d640be840f1e52534202dc3af0142016c27f836a80b70ebc050805b06d762fc2ad405b97a20ebc2b984a514b2016cc5f8efe80b729046ea8bd1075e10dc06080a1017a3ed43ac830d2162056c9d397112636555427b84f900b60bcc34d8bf90d560434361833906d65b1456b83d89f6b0ebc252857317a20af4060863901420dec2078c911f6a3d041648a2514423fe62bf842c9483028431c8a409f6b05248bb4dd597a20ebc40098bf1cd52f46be983ae80b30164abf48fdae0a0eba353c6a726a50ebe40083af11fa2f446ea8e211f6a44047608fc908c260c4aae854d2be13ed61d788fd1baa551c15e80c10c7202842b982c919a728942bf8f7f19a53886aa3921a9baf02f48124dd5875e23f45e88801018237546eb4bd18c7238844a0863901124d34021967908ba57d47d485bb0b6257bc36d82632eda083c34e8bd09c4311747d48b41322641726ebd5470142375c9fe815902e604926ebd1011d813756aa382bd0c7202846ea93fd02b20b2489081ad139d375675a8c911d85334e2168a2091fb028447e88d70ab523f61d788010c7223f4669804911ae399433785f72c92118402e964f0b962624a2f8ef899a70ebc47e8cd32f5615cc1d78dd51bae051c01e82bd0c72118402e964f131257bcca58fb5226a40ca6ebd94b205937560a385730302654ca3188af0ffa47e426348af88fe0604457995299a70ebc47e88011cca652c7544a799c3e12bc2318fc72c9242d45a0869d21de25640ff48fd857a18e4472810180961174afa8fa92db2593c5a08447095e040410781ff26f123967d388fa875f200423f8a7919a60ebc76293fd026e05640b881731f9a) (q (ReplayFast.packedGroup 6 0x2bc207dc11b01f6049429cd66704fe14e231dc17d2d7514e615b853924163b0a29cc2b70bea060423e80a90ff24634a2c85391d6904969fe817302b218ec05088d3024903ee08d80fb0d421b6614582951cc51a8607d80490236028415b82ad140623e4b899161058a273454783f5132a06f60de8a088497046c12540fb823603ec31dd0c10c2e19d490840fb81f604dc31d827f2222142404a847d0fe65cb4833463b82360ab413f846104975f2461540fb82360ab415b827f014203ec17e82f906560c9c194863b04962dc207dc11b055a30fc13f86a108c203ec9508afc8d43046c15682b704fe0124b24983108c21b642e688032f920c4c7bf842d25be30244a5865508f11a66044962d0d31173e5aa8fcc83573b34834941b20f5047e1298b6e823759dc08f84ff0ae606ac2e7811b028e31fc94c86a11fb631bc0be8a59100a2c1c76d46a1828e15cc14b97c7012a3f043f890d5254a1a8474a411b8356173c08f857318fe4a64bb6811b1cd63d2408382590dc219e44798a64823706ac2e7811f18fe4a6427f8b391e9a046c083857303923c0a7a6ce5d1cde05f452e4c7f89fe2bc2479c6af2876445cb3089fa8b9f06ac08f88f318fe173c7f1857309fe31bc52c8f4c9fc7051c2b98fdb84fa3f022e7c1470ae60a5c7e097c7052e15ccb8285cf11ae3b2433a867f0afe2a0a7e0c0bd02b629fc4d9817b05565fd41d74c7f823e23cc0a381ab18fe3f0476293091da53f06c07941f20dd3d36b828ec498ff047c479814703560a5c04a853518fe3d347e5980f1d1d3d362b98a59193a3b0a63fc8f3023e051c2b984ff02b626fc2c6867f0cea270a620d2a51d8523ce0d5811f18fe23cc7a6811b253231027a6c0a10ae613fc0d6925513b6163433f867513b923ce4798c7f9e66603c73548f382b602f447982f114fe0d840bd909511a63992620ce6f301e3cda479c8d30e5339947c08f30868f26fc24189c28357047c0d58347028e1ca44794b079036536a479ce1f093e051c231857311e62c1cc798c4109ce09f4a0c4c419fc60adc13e8839082e19e49574b0784fa2532479ce1f093e0a5c4aa84670a111ca6231972e868f047c0d587291c3e12bc25b84631f8e15cca67805d168216d48eb86eb11e63bfc6bb9323056e4b742038417068e3d22479ce1f093e3f1c2ce84630ae623ccc798b072926228433a9696960f046c78148f384fe2532394c0a1011a056c1798b068c7b0aac4d941ab823e15cc27f80a12c9260c402e84611682019c2e681a50356051c31e84bf188223cc0be88051036536c0e58407193a059483b875d0afe1f2c71687289883051c01e857309fe0a5c04a87f121aa31040be82bf199e524c08180b5093e020c379952301cd3106be3970531e63f42479d7051f9918f6c1884bb023e11840d59489014213fc0d281ad1dfa05f431e41ab8142047c27f81a511e606aa52ec13d2522226ca6d48f38ae61184298983114ba15344ea817d1dfe046c32141ab8142047c27f81a5035a495431e41a588c2019c5a09831017a056c1799555021a03ec19c81a514fd047e08f81ab11e63104025956708ba2d0457896d9096e12bc223848731e6083c876923b0ac6324463f8ecd1faa0bbc0838259285531fe24398f3052e43b4482967f192e6334768915b18fd3246b1f8f3e988323cc08f8b398142056c1798b3896cb180ca094b39aace11745a0955f15e123ceb16811e8357047c90194cf03563cec13e8b388357047c70f8fc70d8e533c231805d23ae1bac2da8b41035612bc90188f3052e2ce24a6ce1f1f8e533c23198313226448c58393c7043a253259cc46316823f1c901804b2b9e1224578821d041e23e4b9e48f39df635bc0be8b390cea4d9c20384171e7e0d1e33f87291e9906ae70f84af1f8e1b1c2319203014202f40ad82f32aaa1bacb88815b017a121c24485630cfe456c2c682f114fe50948ac8b651c91047e08f81ab068e23cc7668f3b05de22ba479c8f32806399c77d95d702fa1f7c84f922c868f0d1c7668f3b20d24f940289037311a426a1a3c34711e73cbc80f8ec0868f500c73380332bae0d1c3f08f1910ee4d6c9d341ab8142334c0d588f31922059476292ed188132460508cd302ea3244682c46b1b85324605081ad0bb62d567ed941b1d2123ce7998e6b192201445aa8dc2835702840ba81ab052e500c2e7817d11ae04e469a8d3911e626bc0d684eb16b2370a2e7d67f1d1506ae05081ab035a49544ea8d051e6219d42e741ab82ea028427585791b864bb40d584b5095a1994107923d121223cc0e181bb26cd341605081ad24aa275451586751cd2173e2b690b6823f173c7e08f3b20d200dc9f29037056e09f49db91750fe61fac24f8837213e4e9c7ea817d023e428c05445cf8b9e3f048889403052e02847e495690fe61fac41b811f1a0a52022e7cfc100cb028405e815b05e655542e784f714fe45cc032511191a63cba032d64908c21b6403245cf82b602f4aaa80a105e603ee01e964930621b642e780fb098a0ce427c91729dfb3bf47e550d993aa42de4ed848313b93f0601e96493062017423086d90b9e173485b8175061a200cb69820f1f7d334e278989b07723f046694707a3e61c64383932497eb19d45fa50d3907a0b92861ca091422478c50c50b1817a02340259413061a4c6c2da81f7315a) (ReplayFast.packedGroup 6 0x9f402c87591162413a350d2030bb701647a388d31e69123e1e180a301a2016408d9203091e09f42ed840f028a02543f891f9246e071c2b684d522ee41c22edcfc50c2e461c827448f80b23c04795863b1e850fce02c87591fc218ec84343c381a22472178c7192e8236f2051d67701450afe2b982bf08fa518c265943082ef127c70f40a3814603440bb82f100b209a424783490ae60fcc2ed83c314b2139c64e829712aa658476345db8ae601647f08e932f8e041ca0f8fe5134615fc7ee43f38ae601647a38f011cda05f4083941f14ba0fcc4d1434980b20d22247c0a312550fce7a1857f1e950ece230936284d309a409e81471e0109a6c2b8f3c8147123c178817701a201640508269151e5aac051857306933cf476783f32cfd028e02c834901463f84780901f1d250d262ed86a684d3123c178817701a2016435080d31c3e0d244908825014705f409b810311e6101c1d983c70146274413489cc92433f5c78097051f9d23ce4ed89d30afe105c7a58fe5057e42121a4c48f0d42034c70f82f102ee034402c80a122da0d24412c57321023cf41f988b120d51a86178817701a2016435085db1fae15cc35345db82fa176c4d7813d1e791a9e7f08fd71e02051cbe389bf0afe3f92350c2f102ee034402c80a122da0d242b98f3d1fae04e46864349856e0d2451245dd828e0eba247c05901a20bc408d80a1035a028416482b7139d0bc60ad910f05e24c6c06885dc85e3056cb8880bd011a034405086a10d4e0bc453f819f2216045c8d08309091e012485f86071c0a164c117448f855608fc2478a0905a70b4c4f246a7814203443508a8f28760b340ad8177276a0adc02c89cf136a06040dc907d1e862e9476a46a1ae22023406886a11f8e1a9cc3a90be8d4f1a8406890b48d435c44046817701a21a845fc86a70c0e42fa353d12330611a8606893a70bbb028415b848e8a7319d493543f3a1020a5c79e43498a9a60c2154c56d0ae641f20bbc17701a2028415483f3035a14e402c811b02ea26bc1a486a10bb63f742ee8fe48d433d0c7a585dd8ada19dc86c45398142034415483f300b2046c0d681750e761614ad4858513b626bc2b68efd02723d0a1f9c1752f7a1cec34192ec87473f94845918720f10dbe4588fce86933d1c09c8fe0855305d40508dd920b2601415483b522b25ef459342a9ae223764046817501a20aa42bc90bf2f7a181c70283bd0b265a9411f89b31422070c50442a981a20284164817509e245ccc0290592d6e29c49da8b27047e0aac07f97fb05520d240e082b715e90d2661684d118610aa605082c9056e2aa208dc17d03023f7207dc4a526ad0346050811b01f603441548377085a15fc3ae918b0cfe38441f9920f084e0c841a583570f8a0d2464b8bc2869349d4a4e9585055e2aba154d22506dd034608d82a901f64a641d1921b0d4e022464b874b1efe041c034910f13360344547928f06921d640a685770cee4b0a154c0fb0236028429c921b06ee0aa22afc67f0afe17721bbc42d176e19fc3ae857f31e6157c2ae844d267d0aa629c82a901f6046c1bb86a08d4f02240b995d28d433dfc88081ab149a498433a86791db50dde02180890cfe15fc2ee8173312a4922154c0fb0236486c9fe817325323dfc21682a90916293433285770ae63f64b019082855303ec08d9299085a3dfc9fe81730e96486c523963b2532022464b853124c2120c1bb82a917ba294c3c6846d0692177c1128a4e8c970224aae964930624ce42a2864b08f1173e04692cf02f2248229cc0fb02360e8c94c842c874703ec08d92991efe31221b7c42d176e47aa0d5c5770ae63b4208fc179254226da07dc12501f60dbc1d181ab0236185c08f96670a7106ae034906f301e06aa1d1c0a1023e42840d6817302360dbc04480fb0c2e01a4bae85390746173a29cca2b1f9619d4530436f81f6041ca439416823f049408d811f0c2e103ccb980fb06de489429c980f174a3cc229cd67f1e710dbe05081ad049659fc92a424b80d2274c9568fb4823f03ec083811b0ada0604a0d94170ff21ff43f691f9039a103c7bf87590cfe4c149728af11e4503ee07d811f0496559cb3c86a70d31092e07d811b2b0a0abc125836f1d5a098c12989e48497046c4a6811f81f6046c1258b070a72185c7698ec31d5a0a548b88ecb1da63b0c75685af014242840d68e8f04c610c40be811e8a7303ec1258b07023602842b681810a723abc3ac8ec50072520c74890a11d9a0524a3e453984962c1c08d8538849703ec08d9585055e092c1b78e691da63b0c3ea8eac86df02840c089cd035a4a2c9128a09081e398c8168eb68497046c1b78759055e5614230824b0d4215cc0a488f31e8240f483785ab18d50dbe01e811b055e5614b24983108c2092c4128617167215cc0a4836f1e6258d4bdf4b39a06a3ce49f29066904b12ec2b681811266114c0f88b391bea52248658f23104a3c5259ccafd1672051404a913b2a712ce678c93f91e5d2bf68248f2527ca408207dc12501f5253667a894c81f7046c07d875915fa2c1c7698ec52cce15b40c0948316a92c1e9fe817315ad2bf608d80fb0eb22bf47698ec5240a39aa57ec11b0eb2118467a82ad04961a842b988f31e825c1483748f38302432c40c962e8d4341ec79d90690ada0604a9c913b2b3d03ee07d8125ac5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114cb2442f3889a292a0bbd11f190904062fe867d22f60a843a1862f30621184b2480670de25f242e685c50d2654ac26299312989019604c8065020205dc71082f282ef05dc08043f380b20fcc835412f80a20164c0d92a327fe40fa080c065011a0264080812e85e7012c22e956716823ea422384af322642e2141c0591aea3cf20d9c32b064e06cc725412f80ca016409782f3050641ac79a92a51d8d0a0e02c83c3006e123caeb967f0fc222bc13b828310ee04dc5ba91671629123eb828ece8787016479e980f1cd908c602c8231078641ac83896a91d8d0f0e02c83c3301e0fcea0d907c8787016476a93091d9d0bce04c82f30af20dbec27922485e702840ae82f3013229c419b82f189e2023423c93e31ff508c602c8e6d1e6a506c7a141b1abde41e2097c91d00cb0264050806506f604bc0d88047289a03f62fe808d08f213eca08867d017a0564af080fc836304bc0bbc231013104be09789b1013104be03280990bfa023423c84e3282204bc0a4817705e206c46bd8c4085e30264a0885fd011a11e42718065025e05242b9837b09f219f417880bd007a103c1499419012a127c3f891f921aa073c28781030e12039c319862f291e0c8c634983085e302640bb81490ae60dec33e8f31094a498c44e8879110e103c798983108c212ec262843909b63bcc125c5df194105de0a485730302507c125868b02ee3992125c1810ae6518c29a81c729ee206400084c72c8505de93181c7113104be03280990bfa023423c84f109c6504409781771d963ce48338145303d05de2b68181038e1fac0bb8145283e552c76041779cce506c797412f813250442fe808d08f213e403280bd007a04bca0885fd011a11e42788e3909f219f4abd983108c201740bb8b38825f060409741c788fa19f484f8885015215041588751298904be1bd80990cfa60c423086f1098a30d42078ef3170d019604c85fd011a11e427d94110cfa028405e80652a8e04bc02181592bc2513407ecdff080240a2032c0991362019404c85fd011a11e4278941101a203f430b98e10b1a63d413b81b105da31020d8ce69301e3cc207ec0d100ca02642fe808d08f213c4a0880fd31c21634c7a8277054240b43668807046e399207ec47d01fa518c672997881fb398cc078f2281a31a2c04c4065813226c404c85fd011a11e4278941100ca03f476586171e72419c06880a281fb02642fe808d08f213c4032867d282202840c080fd091263842c698f50e720a84ac18c37316a098c4e589f108022b6c9da8aee80cb00f405e80990bfa023423c84f109f219f4abd941100ca383cc18846100ba2bf40bbd0910106086c3914065813217f4046847909e2019207eceb728364122068d8f50e7209dc94a958281471634c70409980b2034405181770496026407e840f07860bc40e3857306de06c47f0436f829215cc02c829521263a4cc0796710d423f3a0e3c531081e01647678fd721024754083813b19c6071a178c40f00b20fcc15482f10c76424c1b78fdc8787034410f817681fb016482b8fc50ae6087c3a68ebc813305dc05181591bae05dc021815901320f0c247840f0496034402c80a1055218ec07e84e30d4e3b641b790868d4f01646fa91e71daa208c45146a18e0e206a31dc0591d9e0dbc83e448f849605dc05180d100b2415c3ac90c12436185a1a4c0a10592103c74982b725b10bc602c8e930c763b52125d10102ef028c068817705e2123c13e824b254205e41a489210ae640b420789bf08fe3fe408f424b8146123c13e82f102ee034402c86a7081e05141258fe11db205f48fd424b891e034405181770d4e051413e80950fe247e412584eb25da581433285f51049092e207848f05e202840bb80a301a201640d6811b1bc6092c2b68ed4891f0bc405180d10d42123a178c1770146034402c87e311e6248420782f121022e9476c42f181a2028c0bb87e311e62484207805916ea09f404a87f123f224ac17885732cfe3b3a178cb75012a1fc48fc87f310ca073c6f1810702f60bc4767492b80b20aa40e78de3020e060476a492180b2415c9528ebc91e705dc05180d100b23d1c79e8e6d1e5615cc38c8107301e59c420782950292430cab68f3510360abc24f93250b3a563a3f1c08d02ee028c068805909e21a8413e86a7028a1f8c85f92ed2c0a17bc33288252cfe3b62412c57900b20254b3f87f323621854384845d2f8a3b1a3f1c6a101a2028c0bb86a7028a103c13e8059012a1fc48fc94bf0ada59fc76a46a784fa0164b3f8ebc8d4305dc05180d100b23d1c7368f2b020e103c14a836f1e864bb433287e286df041c2b68181282e50740e641778146034402c83c306de123c13e81770d4242047f0857302fa201440d96148d43016406880a307860dbc247827d02ee103c01e92a1012a1fcc3f8884323f21a842b98fd702fa118402e81c71e5246e2350c0592c2a3f5c38c97bf2aca16747e38fce82ef415c7e2857309ce32744aa8177209d123e02c8f471e7a3c04795857321250dbe1e180a301a201642478579007a480c350827d0d4e103c0a2836f1fc241d40be95bf0fe61fc442191f908c20174378961511e6071a1b7c145081e02543f98843104a0dbc23096d300ba23ce33291b886df051404a87f123f20164b0a836e904b02543f891f900b2071c0be836e8d4f) (q (ReplayFast.packedGroup 6 0x1fc08d81010af21bc2080c67d014206b40809121004e1184be48b890cf24022080c0a1035a19f42fe957b004e1184c1896490202644c2e6827d25b6167486393a30c5e4cdc49a8c8312c905f63708b8a8237026433e8027023662ec94c8ac31e2604be37086791309046e01380990cfa01fc05081ad1e1a19ec23097c9171219e47894099813215e423096490de22c3c15b865112b1026604c802702364014b1b90028237026403f802704fa296c96d87eb2fde169401e80270b2e404c47881372f665ac4c184099804e3c3c4698f0880ff0284032c08d09e211e42fe8cd32449009e02c809900ca009c03f812f0322046caa3817d036215cc3a6954700b20d220d8c0591c86391c82e417d9fae3a4c8288fc482370644097807f0132009c032805904d2046c0d881c902fa08c440288d71036536c22e95ef1db908c602c88fc839301647eb92a51d2506c602c8f011cda072479e411b80b209a408d828308fe507c7498ecf100a229c15f4191ac5a01fa097c07f013225040c8807f0132009c032805904d2118c9c88e1f093e42d4af7812f02fa06c4118880509ce206c4aa94db051e411a118c4632bde4e4481c9085051e19e420b82b72ad506c623195ef2eda01646bf8d7d1e9655cc3708fa7056e2572097cf011fca1cbc7dc407f804e019404c8059014204bc03f87070362551c1a4823120d6413c2b9840f18b24b72118d80f046107260838573039108c60be80591d9e08c482b41b180ca009c097807f0e0e0164154802700fe019402c8269025e0f0cc0f848e80ff01fc04c84eb3046019403f8027025e0264c74805903623f3c154cf3511ae3b1a0d8c57900b213ac0d8817d0552479446b89190272206c75e983d1db90aa60be80591cda3cac118c1070066575c8d6836302761f8423392d4836301647808495100104be013821f00fe0264032802700b20644134812f1f9e3cd4835817d100a206c23094db036104be02c8269025e552c3f891f924ae45dc7eb817d2e66118482b964f280a45dc2ce84a5160a4f9481c4191804e5eda097c0591e02064479e407f8132019401382312a8e02840d6807f058a0e8c0978173055104be02c954727f604bc1a443a380b2046c7e790712d76413a097c107006604ba162c2c504610bce230964f0a690aa602c82a902360284164834907e62e04c078c58858b158c04c8065004e551c02c807f0692041c880870703920fca03fc04300fd08c604c8065004e016408d80a1035a08c4162868105e50b16245823180ca009c02c811b014206b4118848313a908c6032802700b2046c05081ad07460b1411843a380b2009c03280a1035a046c01e846130625924b27893508a50b162c282c511ea27741d194bd13c50e8e3be877713be5a9c4f042f3858a15dc4ed42c587463d2a013c099004e6382092c65b089a577a013c0991362009a068c2631461009e01380990afe15e42b180d10cfa17f403280a1024a0224aa38479192e63341bb8f7f0a8a53145d9865b078a18bc162936b151e0bca1e2cac30cfa53141588f7f2286548488f82a3258e61042e198b504b24b7474a4125804e02642bf867d0bfa0284092847509ea15142a38dc50cb6173456184f30c5e173c013857f0af201941e245cf8e7e22ba1e2d36b078913ce04c80270afe17f433e81250a8e196c56185cd0a92151427a84f308ea15e429880d12af601948538c3708a20f142e7873f0d9a1aac02491bc8b9f2b0c33e85fd01425484963865f0f1a190c0be9044878b05e495095b8824b009c04c857901a219f42fe8065219a0494863862f05a215fc2bc85fd0cfa55ec1e2826726d60f24412915085a320640bc412581324334013857f0cfa0494316890f11f20b44653914d11f50f1600c9895004a453c07488cf151e0f148a841258132009c2bf8ac301a219f4a9092c7121e24442f288f6804f026403280a1024a009c0fcd8e1030317f433e957b223216342db808908f21174ab38067095e13f43ad8727298a0b146558180804f026401398e08303197c3e3402781320494880858d00ca17f40448479008619f404e90a7298218bc3d387271766196ca5b802708a200aa092c125013263840fc80a100ca06b404c867d0b9e2b0c2168f7f13a62944529818124aa448430b81450bbe50122e7c0a100ca06b406885850c764a840bc89ae83f30264c7080a100ca06b406880990bfa19f4abd85cf0b1a1d0c0fc81750c5e0a84b6693e722a211e428a8ba90b9a171418895b507b22a3c1bc45cf814201940d680d1013219f42fe85850e7263d431d862f0542530447a847886db173c1b699150cfa60c4033854b115e23ceb5c94c486db17f433e957b064e0db4a3348af8cfa17f4c6690c9317a531216dc93d12de0b6c4a545cf8cfa60c4378854506ee3dfc2e790cc904b19f42fe85490a9e11e48b794c48c873f6432197051fa1208e1539520821b60c42308499021a131449194d4903319f42fe90c707a618ba3f1c67d0bfa60c4b2486f10b9a163439c90630c5e0f3415098412b3261cc2e2444f807a19f42fe98312c9211843788499100604349bc85cd0b1a0c441868739089e18ba383c0591fae3f3cc078e9286930d2475e46cd8d8216442e242f385e6429a353c5fd0cfa18bc3e587c506ae549a350d19d08f118ee0be818124aa29047e94535b062) (ReplayFast.packedGroup 6 0x5bf4bb68c9083671174be4804d258224942da95f5130612c2092c5f505164722054c001015206cc1548581025e049476282bf20d20f0c83b857120ee0594c9386e104b20d921e1d1cf1f9a0d260a08c5c857f02a4092816504b754ec0004125815206cc09782a900020494332825b014e19fc2c082bf1d91096e00080a71d820adc1a487f32362096a1a4c297012a1a1409b90dd235222d4ba34125824a06cc054812f00020aa42c083c3014e0d221e1c125036604bc15480a70002473ca1f82970cea02543f991b110860adc91582e70e12101c990425ba46a48aa092c12f036602a409280a71d81049605481b3025e0aa400080a108560494c9383c30fe646c40b4825a87870004275858123e2477404a8d351d9204dc37092bf175e12d4256898524790496246858123e247ac892875d0cc212fc0929161065211da1a4c3491d910afe2b882be8773005400043498ae20ee2154c1b3015204bc1a4812f05510ee638886e119f10e8e67496a719cd0d26762906f058b0964017917e8553029cb1b8ec2836702a400082a9058a04bc73285811e5e0d242b88f370cfe12142c0867f0cc20ac412c8f330cea10ac0d943499cca096479986750b0235b46b583491e6e0afe38886e1057d0d965f590f519ed0d262c0867f0eba33045f586611b9a46fc3e642c581520aa47978f33025e1ca215fca872d4e2a12154c0a91e66000400a8e6504b219d421582b7036502a6054872b01520aa401980510002096403787e10fbe21dc84f94c71e7656ec7a09839329d0aa651580a885071994976426d8dc219e42f641818e2248a2054c181025e0a0c01b800101523b4c13e93b70fde21e498682ed093e521476640a988fa00dc000827d056e4edc3f987eb106e427c46a93f50152002c748817b04da0d848734283a8060602134d83922e9096ebd091a88303234c735812fa40e000203fc10f0092059c8c1830d285263140728c7b00421a6c361825b08365be4c94402782ce554a000c059004e000403f81811e2204bc751809d046e3fc2097c001010204ba0c0c02700b200040c08ea3038f014413e83ea8303009c02c8001038d04be02c80270002401c03f802700b200040c08f11013a201c7f8407f804e0164000901900fe04bc751407f85060164013800104d2406403f900f08c64ff4b1d813704ee59dcc3786751ffa165c38c8c4a8507009c02c80012032234c8034269804e016400090191e2209a40538ea284d3009c02c80011e22071e0c0900700b2009c0008e1f08c63f1c03f900f00ba472cb2790eb21de11942cb93c7056e0504bcf891b2b590606013807f00b20004c90900e803f17f404480470cfa55ec22e9679090a315ca3481808003007c4d880008363591466b412f80a2096415b8675223a0b9441e883b107e20c484f9199214a01ba053c02f260a0964ad8401f800211749e2800108ba2d04033807f025e408c053820f15e2121cab384b7118a115422c8545003e48f2097c00108ba2d0403f80a7041e2bc4482973c814f5b64000c027000202240d881c70bfa19f423c812f1d360adc6ee8de104b208dc7f482a327f63c9c3918137189e165c8018a6d0006029a0e3c0270362447415b90050cea04bc74d825903670b9441e883b107e20c484f9199214a55e20d8c001011201fc013812f036217f433e957b08f2138c0d984a5329e071c118c8071d2d071e33e85fd05464fec7939521026e167438487f68367379474e82b7006608dc12c8feb014e3c9c627900a836304bc01381b3094a234cca78ea0825f000403f810d8c962b5a000c02700023c2413e810d1d3601441f5410d804e000478481b10cfa009c13e82b708c260c4378810d2bde15145619009025e4332086c67d0de2158cc1884bb00ba17f403f80272002377c6ed80592006163423e84e50ee608c404a941919be04343f987eb0fe2129c25085970fc620dc44281c721aa55fc7fa853b030e143c0f8870f06ca525a118d001026e052c2278ff48363009c00082b7200a19d4230964914c619445114001836201fc01380010d1664843958e9c800301fc0138f0b094a0004ca78e5e800306c401397ad0cfa17f4abd80a108c260c4378905b000257bc2a58ac31e26084e32f8679165d00063788563306212ec230805d007e0adc013807f1e1612946af8f0d093211f411888d527ea02a4000859722d643f423c802b02061c8c1068213042a509a118c02700fe3c2c272847d1abe1fe43fd87fd23e6221c454820309ba14f409b810302f62d4c33d41b1836264840d9c07f004e234c80641b1804e234c787411b807a573a080c08d0e464ea204cc7110ce6184203fd1012c5a009c03f805901323a8c8038f11005e04042bc84eb23ca1f8412c9578820301fc0138059202a0164013807f1e220264751984504fa184a04cd7b700ff58b408084eb00fe0264013857931c20644028825923a21f843f691e5260a4012080c0a1013201fc0138101035a046c33e92e5158606c401781b3202e07263708679152506ce23e867b26ba27742f289de836302840d68e9f1d4a19ec33c89dc8237009c0c8811b200628ac809411b805e046a0c8ce9b28063a82080c0a1036632541dc407fac5a040433e92ed004e01fc04c8e5f220e3c3408dc47d0cf62f8a080c0271e123c3c04c8a2b1cbd026690180990cfa))) (q (ReplayFast.packedGroup 6 0x6cc00c80590306061c09780010142316413e85c108fa41c4b6f83491f9d061e00c800100b2061c0d9c183329204ba0c1c12f038e060a0c3d1131e69060e0c1812f0032000402c9113046e3c7a0c1c00d0032000402c80a1013a3cf46bf8d7d02d2431416482b71e962ebc3708a28825f0064000911300b204bc7368ec703064f9475841838002444c00c8059025e3b1c7368037056e09f49db87eb213e060c1768ece83070064000911300b239b46a6800d02ae3a4c9fa82711daa5a3475e40a7811a02a2006c001014e65ac00640a980961174ab38fa92c9e265a053c019001a0146025980b30b5003600691130001003610b801900b20034053812f015241d476393050fe2435414b805120d61c2400093bb234e40c408192bd00923f3c886931b2f2102a602c8019280606ca053c2170772016400c800d01523b1c01790750e12029c12d40a980b2000400c94031db201449dd90431926421c23e80590032395c00081690306055c7f040a78cca0492006c0a9042e00340b280190002016490380a71d8d003610b800d05760b3400c8059210200049038186859b000400a80590032000497f8fe1006e3b64bd78169093e46a421d90870c1a21d215dd403042f00642ed41b39db24efc84040a989160036000858100b2006405080010366120c2c58587025e02a4006816520e23b1c14b847d18e9003600c8059001a5c0c0c3d3bf1db1003602c8019001a42047678e4520fa421414b847d27c2469c533861322ea17042d685a102120414385818709460aea0d9c0010b02162c2c38217025e016400c80a90142243c4728c5903666524794421780b2006400085810b16161c09780a9059a085c0d942cd80b2006400085810b16161c09780a9006e52f416681b305b64204843908d05da11f45718fac85b75c0c33a8fad21090b3600080190b16028487a86ed21fe0c8418f82cd05a9085e00c8059014e41d20d9c01900b23b1ca018ed881533cf479a8e6d1e8e3d0c7a584a5006606ca00cc0a90cfa5b6400091130031078e2b28394803302a400081e30031079622a8ac283c7638433e85fd0b166552052c2db014a24dc16e8942836b44bc32f4019815219f4000916301520064c704177a22e4702052c2db05be0b644a74019815219f42fe80010b0e162c052815102ce077c0bb90c70c5e455491086a1004a00640738721146105de00080a502ce02a42c585870cfa05dcb669143104505de00080a9014a059c0f0858b0b0e19f40bb862d2286329c37b41778152000405281510cfa059c58c85b30b72077c0f090a70b1617f4a908225042a08740bb8c37295211e20bbc35f009255ec050972101ce009405d9713089e0ce43b28176814b02a4000858b0b0e19f42fe80a51a2a078c0da90c70c5e2eec1e4922101c906d633e85fd1a2a55ec0da96cd30820b3c10b40d18d86124a052c0a90cfa17f40508001014a18bc2c580d103ca1004ae3919312fd034600080a9021e0e4405080a5015219f406843918152429c000810f03b219f42fe80a1014a18bc863858b0b0e012415091552b964244a03911708a211fc063922101d20e4418994b4872301240748223094e249a0dac67d009216e463d830d044a54848a1826727a21bda052c58b0b0e19f42fe957b014a079420081b52d9a610437d82179766196c2e6848c836b19f42fe84010b16161cabd80490b72631463d8225042e5484080951f11e606d2052c58b0b0e19f42fe81d907225b34c20848f076e0dc487380a52982173486685c5004a0064581448f8cfa17f44bf8bb30cb6173436685c52a421b24b5a83d9054d0e460ec90a7240e162c2c3867d0bfa55ec024905b0b7263141c88495076e123ca5a9521258e089410a88031b8a4a9c3b2844f12e22ba442e44958b0e0124c6281d920b619f42fe957b0b720e44853858b12fe2ecc32d844d2d6a123c24a91430dee129c1338926894f2a3457444958cfa548488f8225029a2ba457d448f8542610a246d26f1b96039223fc08d0dee44ccaf08b3488ef19f42fe865b014a5a6a22ac7310cfa17f43d186eb12fe2eccc99444faaf611e4b89940708a200ac8de912a883f17345d440a98002444c054432f95b6125c262909106460cbc643441b89ce050cbc941b38e22314a054c0a9036665ac00043f388de0602162c6932fc90aa62b88c50836706cc15482c51e820144054800100d21174b7e90892eda0964370867923a22f543f382630fae49e496042c5815206cc154800108ba5bf4bb682c52c7e3d220d9c2a9015200040d98ed308c64824b4a908883670aa4054800107e60004903845d1a865bf476d856b0dc206cc766804b2ace127c20d836b30b5106e748943f3052107a0d9c45d2dfa5db490385870366561c1318bec87e7481c73543ebaeda0f16370856b15090aa600080a9240e0aa41e2845d2dfa0fcc05382971dae15c420d8ead07d65a0a20dc7111a7e1174960859d31b60daca1f43f38002029c903962d1d950fae84b82be878b11f428482a8836711745a0858703650f0e22e96fc85530f0c15484ff0152000422e92072dfa39a47a280510dc21c441f583c51e350fae15f88b721a10f0e15480a900021174b7e92071f020f0a1e2c925258253b466b85bd17410f0e2b284e51cde19d43889961125d0afe1489708855302a4000845d2c5a) (q (ReplayFast.packedGroup 6 0x3a0252ec0011f2529660008f54831700040c54a4f80023e2a525c0011ed1291e0008ee8948300046d04a3980023662515c0011b2d28a60008f82944f00047a84a2580023d4a511c0011dbd280e0008f5a93c7000473849e180023d3a4efc0011ead27760008ee493b700047be49d5800239ea4e8c0011ced273e0008d24939700047b849b580023dba4d7c0011ce9265e0008e7292cb00047b6495980023d8a4a7c0011ddd25360008e5a929700047784943800235624a0c0011eb124fe0008f96927b0004773493780023bb2497c0011dd524ae0008f9a924f00047d1492380023daa490c0011f2924660008f7a920b00047b048fd80023d9247dc0011f1d23de0008f8c91eb000473c48f180023d9a473c0011cf923960008f8891c700047c848d780023e6246ac0011f39234e0008f9e919f000477148c980023dda462c0011ee922de0008f5e915f00047bc48a980023dca44fc0011f41222e0008e82910f00047c348498002364a41fc0011a4520ee0008da2906300046d748238002362a410c0011b3920660008d9e900300046ca47fd8002355a3fdc0011b651fe60008dac8fef00046c447e384e250f44bb47df88f619c4464431386264d423eec297238a18623e0c5f314d629f426b89a08be717cc53a84d1133d17ce26584c91351120650487c1142d10d600088470fba10d42f9848111151f364df8a1115120f341e38755146a293447388491bdd1e8e2b98fc08a0b19d42824059852a052402c886510c6228445d93268c8f53e43f891f90c8d1e36010801701c11c964058809106e1fc4392954e8e0b0a5c38246858e76140a2e0d2ab07dd141e2e0848a87df599c91741d1a3c2015c9fe803b03a2141c03e430386061a143c683ef0f4600fc31c85072b9d0fbe00087a3007e19ac31c82c905721f348c697b107de3e1a3e6c2b9107a650c17247a380021e8c90e8f728d0b0c0c3c686850f47015c31c923f319e0b1c12496488d0b00043378f93000218e434286811f2e0b2490e8f730f460a841518f7d2e1a3ba23d1c2b914051a1631c82c90572289a2e0d10f00ae478491f81d528f24aacb338a2c86070c0c33786848607000473d8ec10cde1e3418185c11d9a399cbd888bf108a54cc15887a28f4f07c4b7f4685800239ecca08063000239ec2e08e6706063b3487882b10d0a208442187a3a22659dcbc48e9c8d0b000473d85c11cce02b40bd8563222659dc8878e9d2d223ada2e0c3031d9a17044898eaa8b830c0c766878d0b821fcc8d890ad0b3a2e5c2d28ec08b832dec76088e321ba22d422e8e1486071e3418182b905ce20f43f6883122f23aac04e8e672b3e545476043038f3a3adc34282a10f1a0c0c74e8c791da2445473386390572280cba187a311821fb4418959f2176170476047a380020ae42fb8e7b25e657b476543038f3a3adc15081fd0c12105420b8ed10d021ce462d8303061a30623cec411081e3b4463c8e9c8f1b1e343ce82772c7609f46b78d71147209dcb1d84488f3b000413b963b04fa3ba23c6c2772c8209f4733472f8e5e11e23b2c73708591d6e35286910b662e323a6cba10dee611a397cd070e5215621cac609036e13fc3a5842d1efe4b141ca472b84a26052394c4f51d751c8e338841118c91c3e65b879c814315d438880a08e1719a4c3547078b4a5f7a382c095212e47622d8c45d0883012c220947281870bf401280c30d1250b21b6ce1f095e480c7e385b10d8e118cc79941106d91bee23991f488af51ac22b468baec22a5c20391532a921e32342d21d1d5519eea8887c88cb733ccbb4464b8ae643da1c6c0350536169c1c680968c8f15cc92c464388f6589a31dd5e50022515a309c5f728c91846083944a8c1b59c492194c68bb70c342e7c2b90cd646c44218837215a0b9485d859d171d170e045942e8b8307c4c6545ad88f65dd22d0d8fd1b0a22d229ac5f10cd6471a284c66b237513ce12c84f3000a3ae2279c2b90cde09641728eb9107e12c6005919a894f0ae4b11800304e112569b491788927018caf6953311ba618c56d996e840f09440189199019e081a247c4a529f9123633598fd27965ce223fc27d005e11ec27293cf276e004c9c6447d882e103c38e4441895e11120c1c441030511564e183d3152911462fa949e85d70a54175444f9d4234b469585fd28d10ee604690cd09f213ec05e867d0bfa55ec024905b25fa1a2468d862e87330b441cc410da20204321dbc67d02c90e5694e814c8723313c8634349852619e4b2e42db811e08ec5699196859b051c8cb42bf900e398215dc40f0e322fd215bd2fd1e4d096e2ba8673198108de3609706842f10cc99a40fdaa8e010caee82a301f9071e33e90c7228654820d9c2a10e45060e4359528801b003421d412f82da59ca050ccbf226e331202cc40f0e320ea200ccea91d8a10c413182bf2b2a19fc764400d913e51ea000c12f00d20034050804b0032000402c845d2ace3ea422384af0b6255dc262933b041e11749e08b411f56060a097c0a1009604bc00680190002016422e97bb2c5a559c9e084470c8e352c767849f095e3ac476e8705006a15c4a1f8e9309ce51d4286412f8002444c02c8019001a028409780691afe35f40c3c2590307012c22e95672782111c257826328ce24fc9a680a8825f028400c800100b2444cbdd8e6c8143) (ReplayFast.packedGroup 6 0x69422284831de906960d88a7112960284032858d0102029449b8673148e1c442b189250dc2038c2de859d0ffa250c257942514465d3c13f813d264a23ba050c0a5014224f40d29575126e0194523894b0e2206c453885750885069604080a1127a06c45388065148e15cc245867f12962494c3440a1834a253423080a5126e169421b80a0834b02940d240a1836229c4052893700ca291c59c825b0ee602820d8c0a5126e19d49048065148e029449b894b036224f42d2918f094a21f443d91b121aa0fcc04c41b192961b840328a470ae2029449b87110102249407185bd1dea06c45d0897b0906260a071d58f258206d4241898301c633f20dac98519ee343c37b95b281c71b0c5d040a585c6253c2fe867d0102038c05290c7054227740da8a2316320d8c0f18479121a24ec2f0896883c70204171894f014a431c1508065036a19f40718b190bfa18bc23a836d0d261cc40f186a122c610b21b6c2e3129e19f42fe862f0df2020486382a113ba01945238a2302861d241b687b50b160e621b6c2e331c2253a0dac08105c6253c05290c7054219f42fe862f12861ff4071808d282211e437b81b52bc2078c82d868883c70204171894f218e0a844ee867d0bfa18bc39886c50d72252c33c8411176a32bc2f18cac814b0b8c4a785fd01021ff44a185b30b724cf404085b90b661ff4171894f01c6019452385fd0cfa288c052952104ee0a8411289dd1632050c1b1836d08f24324497886712960eccb8d81790b16078a1d9c65f0f62122a1b6c961127625a432f85e50f5e25aa052c08105c6253c07185fd0cfa0124316836d219e11e411480a50f7e197a1b6c065148e288c27387090c5a020402489430ffa0b8c4a780e30bfa19f437c8c4f25fa06d497194b7092e0db4186916913ba2bd45c9436d86ca24f40328a4701d204dcc1897931299038e04082e3129e0ecc33e870906da01945238365127a129432e872701c519764a586790dc20e8a1d9c5fd0cfa548410e862e86db0d94171894f0bfa19f40328a4704ce2f24071894b0ae219e43708cd1130a33dc23c80d1186e18ba071c365127a0b8c4a78065148e0db49048461306257bc25d80e3125d0db61b2893d05c6253c2fe867d00ca291c0408943129a373457394c722ae21ec42f865d21aa24bc1208203222e2dfc09b8bbd26ee52dc8664365aa2a0202171c08105c6545449e42e38cde18e40328a47094a0d944a68259298e21d443f808705c6252c34082c9057264d45d68c71125e2f242bf8c7718e6136496642e380ca291c1b2894d298e21ec444887d0fae210c12c84a50cde020437097010bda040c083859d14e253a44ee8af505720b8a1b2c065148e129431c8081007e0d943408bdd12961b84230805d0766593c4bd95ad19750d96337863908c20b24b77406589fe01941b6417d8cfa543a032d62d127a01940be836512991f4e93b96a728810d964a99617129624dc33c86e1317619f4561898482fb01942bc8081240e11845e88a712f922ce4a108c5480cb02044978365129a481c230805d14e20194be491d7144606b44a5817f0dda05f21b2d62d127a254c4a5867904b2020402483650dc219f449b85a5122a436a1b2c25900d224bc040894b0cf215ac37083650b0e29c4083890f134e27ecb8991168ab71b846514081919e0204403893c89bb0d441ec436d8ab6253a008c0112ecd0206040894d119e095426e826306da1a04b6c44dd926e233c2d38081129a095422e8263052219d45e9836d0cfe253c26dd0ad040e22e21b6c45d2eda65b44a5408180ba1184b23836d0102340c511436d919e24bc1b694cf127a481cc1884bb01c6136a1b6c92f240e29c4230836d129e1374866808d2606288c0bf893489bb11841b6894f00ce00f402e9831092e4244a7f808286db24bc23096470b96233c337847b0fa502069038a71119e136ca55893d299e481c538836d0101136e23096470b96291c2ad91b5129e24f4be480391296094c2d5867911a1063605e856509ca14c427f84370ffa250c02484db13ba0634989847309f613e4b8b90913062253401986bd0e121c5438c894b126e1a049ec418d89b6277405e8049011a5b0c27285310ffa250c0c68a71164e0524a57894d30622b6c8b9969e831b02f40c693b089b70124298830d100660c44a694c710ea1ff4c9a894f100e233c1dc81a5ac2e24da071ca71094a13942b28b53144602f427f8437034a21ec44490d52caa13749b8894d020604dcc18803d1a2e038a0d2c4a509ca15945388b53144613fc21b94c7087610e44a6802d0072118402e88cf16aa210426d8893112247ccc9a9371129e05240d289dc89b7118402e84a509b61374081931b0106277457a824d0bbe58425aac4a50aca222486a84dd26e2040c09b93f301052d4e09e93450006556259cd57512952cd619a985c8fff0a843adc75b0ffe290c2dc93c88ecb18dc3b28c2e965f54d4bb44b1581165472587c5f51252139cb0c4b078cee0492582c0970c7718ec3f5400180025ed2581c00125112bf6000969895eb0004a23420980020822577c00124c92b8e0008d82925b0004496418980020622522c00114892b5e00096ac95a70004c124aa9800256ba54ac0011b4d29fe0008da894eb00046cd4a7180023b82536c0011b4929ae0008f5c94c7000473f4a618002)))) (q (q (ReplayFast.packedGroup 6 0x7e60fc821f0b1e45f210fd8b504b222cc75241f983f262d4557857327e107e64f88b9513f905ae6008bfd0eea2ffa07ec01f0112027423c80fd0d261a9450f84f902d607e411b85c50c5e087c8aa425b80c65d5a11bc617092e1a94349809d0d0219f48aa814d03c61da4131934b0ace08dc2418456846f2fdc42d8bee8423500402f81af0b3505ae00f816b0422005c5168333046e05ac152848b0c661ce42c642378cfa50020fcc08901fa287c04e8617204207e4340867d029a1f7c82b41f98112007c23c84f9143e02740fc821fad825df20fcc6a50d2645542e2862e81fb022423c80fd003e018cbb188dc83c7007c8ef93fd00ae48fc0e892ab02565e1a0d8cf7f0aea2f120d2c3031d9d067ebab801e81fb007cc70867d011211e4b3384fd014b458c040c82511b9007e00f8081011217f433e80a52a3a50448b188fd14b2551c4ed840f16320d8c1bb8a3a814b007c052910111c5007e04080a501fa551c889861711e20434473801f0c1a239200fc0fd014a02048898a6d003d03f604080890bfa19f4abd934d2822287c8b180fd0fee0adcaa3806516322b5c0cf8c33100e25620cfc67d22c617f40448a1f2af64d343fb82b7132e09448b18263177219e4900896481fb020433e91632822022427f80fd2a8e16dc1bb849d0cfa17f450f934d2af62c44355862f244e07942bf950c81fb0274040867d22c6504407e8a252a8e15cc48c8b1906ee103c1b18c8b191219e42bf88fa81fb0204a088081011217f423c84e301fa0524a58920d13c103f6aa38919100e26d2040c0a5010224acaa391131c4228a44918a03027603f447b99091242139c04094af14c258ec1518807119103f60408089269a1fe441885b0814b020405280fd106223dc3fc905c81fb02940cf81a5036e03f451295471d0a24620d2c531036e03f40fc419f814a444c3fb801f12b10296052819f2226440447e419f814a067caa381a503c606dc07e813b03610696aa381a503c744044ed41a5836e03f40d2817331c229642b183a6834b19f4aa381b701fa2c6429881ad034a06c68808a58834b05fc920419f8102440449040a58102067caa391131452248c0a480a5043e29820cfc19f0aca444c07e810d132e00ccaa389052ed661820cfc569033e0294aa381b70bfa022423c867d0a6203f40d6810d2d7e274420789e313a22c641b18b8517061ec432f419f836e551c07e892c814b1394a5740818102590204cc08901160032040d1130c72087c31c82c905460a9404088b7136a26bc20782b914422bcc12c89e68103094c15c863905920a8c13189e6808f02043358967008e02040fe8099226202942ce85af21f623d2052d5f90103599c0cf8001226202044e885a113c502060cf8081008e000449680a52eca289a052c0470c1a0002040c19f0cd6020402380a51449067eb3680812262272cb0b89ae8103011c89880810cd659b404c89af21f6167413f82b9215622fc422825905c9020602380012262020424689d0808f000427f91310c1218e404481a5033e011c9808997036222dcc6e8905052a096438c96790c0a0b2415c8c13258e2ec20d8d131034a067c02393012c1e265a0cfd11312b2067c88981a502b225642198001011259b448286fb31fa42fc45a976711e106960d881a483bb094c4d741b1a262444c4cb81b1036b585c4ac41b1a2260004898899709ce559cb3c849f0b3a06c445b966d120a050c78e41b18522136a0d2d1130b2d067e75f88b6831b2cf486d40a5ae8a2462000d1010606023c0ee81070cd6029445492cd0fce210cb368000814b023c0fe81dd013218e490e821f04c627044d7409988ba18e404c89cb043e26bc050d0db04b25d3204cc60908622aa431c8253043e098c4fb4065a22622da006c00d129e029449b8099127a019453897bb129a020613f84f280cb02845118099127a020422e92c1009a57d4006894f014a24dc333859d093e0194523857329265a5c45040a18102003404c893d1f521ff402695f508ba4b042da86db301613d403280a5126e291c4a1808d28265b7c48e86f713ba47d4538894d0e325e7c0838aba8133029449b800d129e17c40328a4701021694252918f10fa21ec8d890d501321c1cbd8894b0e121c6413b89dd014224bc186962914e215cca498a2309ee24740ad931b30324c4a050c0a5126e0194523800d129e5b8c8c7400d831a24f4006867f014a24dc05084630cea25e458640a1836229c4050800d129a02040c6893d0afe24bc2b18065148e1ff4cb0819f06d6288a0cfd4931136496a0c6c065148e028400684a50afe24bc2728563036229c405289370102463c43d8b5321aa288c10181370319003600681a5127a029449b8065148e252c38880a10ac606c453885a50dc257a409b813d175e288c665823719ad00360d2893d12960284052893700ca020424181b517f200345ee911b21e5003605080a5036a0694032893d04ce56cc52384a5036216342b1893712961c445388483010225340198107298e57fc006887b09c6139c09b888914464c4c8fa84e10a9e067c98d86dd073e447a0dac065148e069449e84a50142029449b894b0e22120c0da8ce903c61b042d28ce083c725f45d08ce8836b029449b867312950696052893700ca291c4a587110142158c040804d0ce6249437080e30b7a) (q (ReplayFast.packedGroup 6 0x15ac10f44018ac606440b98e9f01563a8c20087531d4a604474e84e5092e397c15b809d1d363a5c252803931c65562200c563043f02ac75181731d3e11ec4cb808b00c654cc46e82b102f6100445588c7043e172c22d8adb08f217bc3378644880315042a184e3097659d210fc9972a660ac40558ea302e63a7c23d85f70c91064675081911d3a265c1b481731d3e13940558ea30be211ecc2c8e9a83233a840c8821f08ba02ac0b9821f0802265c74d80632806397ca8281b0880302ac75181731d3e120c2c2870b1d49087e0b98e9f01563a8c4cb808b090e1614b288ea483233a840c891011cbd0646a0184b31d3505ce0b98e5f043e3a749768665132e2c542f7857909d6064409b84011d3600dc2838ea105165f64be2450782e6397c10f8e9d25da15e42758997162a1874b72440182e6397c10f99691d3906460b98e5f043e3a74b0292ed0cca265c58a92bf2f7a127c384861d1d422ad445c887908ba4c3474d4173a21e265c407858f02f659dc0b985971d320d8c09b80ab1d463a749969445101502ae05596670801033627b81a328d902ae72f80cd0156064224ec03725d5033620093d701563a8433a827f080217d469689971a563a74a6b91c71d2e3a6424e959f1d364c6ca09943b151e445c2da80cc893b02ac750827f0bea1fcc8d894591ffe030474d4401880202ac24e84f5acee010cb85449d9cbe02ac75084011d2e00d428244018b2e02ac75089970116100474c849d1d365d7427a8e5f28a205ac75286750cfe3a641b180ab1d420a241568c2282d71c4c339816a89eb013474c836301563a841449673026e19d45878e9d12a63a942168b5b0822323224ec59708023a641b180ab1d420a242fa8997093a397cb39813723fe3a9433f92e512ea3a742b18db12da912760558ea10b2e0d8c144899728a200dc1388725012e0ac43f98837089f59a44bb44018b2e02ac750966d1cbe0a2c2008e9d199a113c74e84e72cda397c22e804d1d3a02ac750828b1a5a265c6958447088a16d424f932b19323a7c2b2941888ef1dcc38886730dc21b9477a4401932e59b472f808b1a5a34ac200803708ed123627585792f8910062008ea501563a844cb966d1cbe0a2c2fa8d2d1a5612343f991b12fc63a6c22e8882891b02ac750966d25de397a23bd3ab1d3510060558ea12cda397cbe493b70fe646c420090ab0b4a1232200c0ab0cea3a82118c563091505ae14591c5156902ae4cb867d0bfa63bc2c7817b0156165c0b5809d1cbe09f41188e9905422cdc8bd9521093a63d474d8e9d0e123a7c75285671b6908c604e8e5f0b2e138c1b194510242202484e87f11132552c74d93870b76127c31787090a36144474e416b932e63bc27185fd0cfa022c74b816b0e1208c415b848b1d36158cb7380390d7a3a72118c0ab132e17f433e858f0802022c0b586f706f23a5c13c859731de397c1188e99054e0d8ca28851d15f105ae74b81f3132e09e405598ef0bfa19f431785070b4205ac2cd8e9c846302ac2cb87090e863a7466693e90fe2638486a85631b2102ae4cb85fd0cfa163c2009411046218bc31885af1d2e16c427a84772d365174a6280ab21d516be33e85fd046218c413b899729de16bc74e45b1acce0a9a2d7c09d0542397c74c814b2a2a113eb758e9a8463265cc7784f909f618246968d2b089e4bf41188e9a8b43265cc77867d1d2e09e40f9859b25ca3a722cdce9704a6167427f94c1056e397c666803510524fa20b5c67d132e63bc5d485911d4a17f40458d2d1a564e8496f940b0d763a5c131867916d6094c7d7816a8b1f23744cb4507932e022c6968d2b162213d64038e9a893b265cc77867d1a5a34ac86394a3189e3a941318e9704a619e413c8b9c843f087c74d8369132d087e13e8997093a5baa0d4c76b0352087a26dca8914d2120c54b449789b63a843408a1d092d136e26d8e9f08f617c427a8e9b1186085a27ac63909e90a7e025829e89eb265c04580a889c3018c19f44db932e127413e80950fe646c4856859d32423a6c22e92c12edd127609b92bb0599125e244848d88ba3a6a236d68721ae0fc222bce9d2ea63b42221d0e1212e4eda1f9ca2b28062a521f7d58331dd0ece1b18b0e825f04bcbc043a7aa760e7e0b785870d062cfc54894cd084613bc1cc867b03d50e660b7876d03de2f9c5e0954c86db486447342e383a20ade1b4801e824f51e40558a2d2802049c121802a83c7100c7d741d1803e182404481d10d1e18049a682e30c2e027437b84790dfe0adc31799570cfa05340f1826326960e643a9836d0cb654ca1b6cbcb187a1b9460242b7856e0742171c601054a1cb431a82b7813a5b320e8d10101f906c6bc390f081fb007c07e85fd2a8e07441d395ed013a3f9c15b809d2696098c29889ef0362122c4fd867908d906c63408483029a10b40d841d1aa8e007c07e85fd0c2e08dc0e882e3036e02742fe83a706da139404e839f08f63a9cb658eb4874f17f400f963b0c3e141a1cfc01f0b823af21b6c36d0733413c403902686db01a413182590cde2d5c601868102990b8e04e85fd056f408490e905683a317f42ff81d1003e0274031953311ba5514aed845b01fe13143498fe71c3a098c9a58c79064233cc0a6915522be163c241911e83a3007c0e883ee85473dfc5284237aa221dc410fc4030161) (ReplayFast.packedGroup 6 0x3b0c2fa828911ba19d449491c3116a02ac6d8818f1d15033605b8ec70cca0edc0668ec101aa055475a40d5816e3b1c33f80cd1d8223d4057867d1a7234d414a80ab2a7a0b9cbd240cd816e3b1c47a80cd090619fc7648059011634e469a80d5015654f4bd28faf025e10840b5c399153504be47a80d50156223c05b8ec70cfe3b241db867d1d6a04bc732945102d5035605b8ec711ea033405784830cfe3b241db80591d86022c69c8d35036e15bc20b80d51cca0ffcb368eb5085a0584745975d252d0ffe0668483016e3b1c33e8ea904c610c45f440d5882e06dc0458297149a28442168b2b10a20f2419c8faf06ae03520aad62100b23b0c05b8ec70cfe3b242b383b711ea5834943815501563994bbf8e8a85cf10840b392a706125fc40f780e50f1a099c87895b32d410a5605b8ec70cfe3b2414a83b6819b02dc763959d11e9016605b8ec700b24a64764405991ea02dc76380591d6a08c4760824f1d8a03340558295af8e0b9a118c08b2a3a30a4976419984fe17d477b934e819b23d46d580b71d8e02bc02c8eb51a7234d40cc953d2dda5a4a02cc24f1d8a02dc76388f506f60334332867f052a08c4760805903321604a9e929324fe13dc09b83b31d15016605b8ec7019a19fc12782311d823b24762866511ea02acbe385751cca01644078cf0846302dc76380cd0cfe3b24208837b049e23d4045951d0b8e15e427595d319321934216855d2a4a30ec94d8e8a819b0334745824f1d8a0a2447a92ed1d8236c444c823102a903361278ec50bea02dc76388f5019a3b2495d9879026e0d848ff438d8b3a0d068d78ea8849f02dc76388f5014b19f405298e0816f23d41c68303016e093c7328341101e3a2c1ff8ec50572218415e8ec887ff0e3418180b711ea093c7328341101e3a2c0a184e70e3263f445d90d50a1e57b42b980aa8683093c73288f5016e0e341818ec308f60ffc76285f10cd60a54c7e91c3116a02acbbf8e8b0682050c97843ff9d86093c732809d1d520ffc281848b098e162c24b4503816e23d41278e65013a3aa41468ec306f60e34181863901161a041318ec9297a094c38a85670ea62e8c6038c1717e10ffe281824f8cde02dc12796090155093e1278ec5016e0e3418188f518f23b24af68ec3250e159c3a9870e849f0e341818535016f3ad41c683030c7223d404580b705c6093c1ff8ec30a22120c3408ec9297a159cc2a451187fe39941c683030916144463c80ab098e19bc2a1451191ea122c2b18ec30c72022c76494bd0ce2141e3a984da87ff39941c6830307fe122c8b1857f0a0e02aa1ffc24f071a0c0c47a84830d023b24af680ab0ae61b8420b9688849f23d42448681049e63ac761424f9d9223d42438563071a0c0c27295332bb64c1c15890e4816f02dc31c979711e902de762838d060623d405b824f1d8616042bf80ab098e3b2440797c71cc9093e2418eb5049e3a2c1ff8503acce39921ffc5310a2202ac335838d0a860c0a05bc38d06063b1475a88f5016e3b0c1278e8b0682063c055856907fe399414b9687121659621ffd6671d150d0646e88f4849f23d4bc18119071a0c0c272847b0be259dc7328297287e4c5c3f580970006001c9ba40b79d8a18e447a824f1d1602dc173d6771cc9093ec3c81a318760ffc058997b058d02de47a8dab1a7234d405b80ab033265ecb76816703d502de1c683030282139c14b866b1a6e34cc47a95690e0a1fcc38691b1108642b4a9988dd056205ecb1c834105ce333c4aa859f049e102c05b87d8871b0e348808e64892f1f7c764438d91ea0e34745888f092d0e362818eb50b1e3b1433588f5071a3b0caf6974501550e362c78ec50be20e340559569286a1faa1c6c5310c7223d4045859b071a3aa42d0c0492d39166e2c3848b0b1e18e434145038b1e18e41d3858f1d8a17c405584971d1655a43f58503286a3b0a281c0ab0b1e3b1424b8e8b02721c143848502871b00d42c78ec50be209f431c838d1d6a6014745859b015604e4582459b8b0a0e7c245438d806a163c76288f506f6166c44794510719166e2c78ec50be209f405584971aba025c31d8e8a8b1f23d40458d391a6a163c75a859b0156125c7458139271e1ffc754459b9d6a1d0c69c8d3524fa31e40b78ec923461f7c23984ef09da4e54754458f857217dc47a858f2bda161c2458c79111e3b0c3328ec91d164ca4979458f857202ac24b8e8b098e41949dc449784fa23d4b7d80ab1a72125c762858f0fe60254049951b028a00b475490591d6a4c6c186819d104e0e948d085932629163e24b8ec50cd602ac42182b905ce5ce420b8eb5300a3b22199c33300be50022a1c1472dad1506c3c8701187514762b5833e8a2317c476188f50ac6162c2c38ec906061d4c33484e509c1131e2b180ab11ea3a2c26383030af216147618ec908f61d4cbac88ab118e018ca9988dd145a0ac407f908f0bee5f2a263c4c70c7223d404580632a6623742a6854908b65ff4aa244c79d16144473280ab098e3b0a288c51d0a223b0a28ece8b22020c0c2bf8ec92cee3ad415c88608a233a2c055967728923ad2263c1390ac611ec0bf88051036229ca1884c72e32042a283cd8f1d91125e69c8d3505e11006c1582772b3e5f143f7847310f24c64317421f803e2532055c19102e63a7c0558ea30802122c3408ea50ea6))) (q (ReplayFast.packedGroup 6 0x452c4a8849f2aa20ab2165d219149d0b2695f84911f85066eb4682cb25ce57b4164819b07fa62ec9a68927145209f4501876b06c60fe42c743fd85925a34af683fd0b1228a21fec57d2bda5a3416592e70592066cc7083fc8b1315f4c7043fd850e249c501841106c6258c4a483f918222eec8a3953a83370b24b4682cb25ce57b40e2819b07fa16bc2c48a288b5f19f44794589924e280c208891f06c6074c4b143fd85925a3416592e70afa13acaf698bb124e28a413e8a0306c604fc2c7859b31da2cb2165c84f06e60ff40e242c9ad1a57b431c82c90b124d342d782cb109e46440c981c48b5f13ac2c484792d1a15f4af6814d0ce209f415c85af181e3034ae897bd18261f4c2cd878b0f26319a2d7c84909d6476c30f86230c4a123438d94e312310b2e97395ed0c720b241658a6b06c604fc15c816916150b2eaf6863905921624165459b89d6074ca9d81c507f22f822c7c4eb0afa163c6108c1d0f361e4c61195d1184d163e27584790c4a48ca165c28709d611e431c82b908220b2c391861f18110b2e27584790afa48ccae882cb0c4a5abc3c14589ad1a57b42c482b90fa61b844ae4589811a29ac0a6813f057205a448d455d8606638449042398da208e22a1c35316fe0dfa29dce6b1cde19dc85545358d721d1228ac88b11ce1d4c53045118a2a4134b3a45038aca556a27bc0732a95131e022849781165a7223ad6e7281511b646a808b1ca6394466c8ed708ea444ca998f450562125c236836920fe41cca9d81690cca43a49de8277305a1d6c8204497a11211d48898f4511aa0da4a01907288eb235446e817b202e336476b8369020e41cc23a8f452202599c83f94911fbd11d646a8cd91dae00cc9db807380e61fba236c8d500c6555c7ef91131e8a05041b4925720e504d62399557031e0084058813507f66142233c413008e2982225c60908950fbe0db83ef14c5112e22586810cfe5e5c531444b889619942338a63001a222c853841723ee2982233c1b707dd112e0db83ef0827007c53143ef890e018c46e9307319e03fc69840f1894a02da060c413016e03c474689e3094a15cc1f78e910182397404e81d11d0e052401c843b2ab221f4271883731de2eaa1f7c0f11d1a104c65480b681e30fbc060c0f1082602dcaa587f123f2030474a841713c615dc91888dc8827278c0db806308ba2374c6798eb2f090fbe8808e5c81830fbc74880c11d1a1a042c28737090a10041ffc45d016d0fbe0608e8d01e20a5c33a80950fe646c4a2c90ab2d9e02da060c3ef01823a421f7c27d2d0e1fcc42188c707de3a4c337921d1d0e0db423388151b1e47dcb9c93331d2a101c74487510d0215fcad043efad0e1fcc421808f13c663bc271836d1d0e094c8d78dfb0b3a3a541f798b7218d0db6b828955281202da060d705016e15cc14b86752d0e1fcc8d880c11d2642ac4f1808b1a52349c2ce85a71d0e0134ac7849f2ae2138c225847881830a5cb8280b701e2244c42a80c11d0d0b9e1b482e711ce5b7c1b689d505ce239c2c083ff16f2298410f943f11160b2415c938f138e3ec44d743ff85ce239c2c083fe86db0db4173c9b105cd0ffe22e991485cf0b9c046853101510e966aa8d4d052b15ac14a42e786d20b9a1a0c08b2ba2149a173c34113aa161c4f182e713a213a42c4888b082215ac3708679071a298423d87530f3e23b44428d650a750e3633e8ac319ed0d0610f82e713a20d0453085650786222c38a928708221b8433c87a111410d0610f82e713a2190c4f142e793620b9c1b281a506d20d021b2c58711990d064d882b706ca14c4a1f8341301626ba1a0c2b706ca4e3c53042e793620da453096d90d02222c3a9853108ea52f415b83650dc215ac17383030b0e630493b8cfe85cf222c370943f02ce5db45b142958ea6033633284da816f34d469c88f5016e3b1c02c80d5003263bc14a80cd015654f4bd280af0842059c95383092fe2621c07240cd81aa0dec00c82e31cca0a5476080b71d8e17f406680591d86051c13e846d0e125484317859d05420d0214ac0d506f600641718e65016e3b1c47a98ef0bfa033469c8d350e8618bca05838c80330354b3b80d5019a02dc76388f51a7234d400c80ab2a760556a9e97a5015e04be2108167254e0b9c2c581ee80333b14732828b00b23b0c0978e8b01aa033405b8ec711ea022c69c8d35036e05fc09c801902ea55a43f891f92f463b2439d85852b2e14ac5a284730ada4aa456a81af15b6562200cce651d820164761812f1d1605fc2b48139036e13a405b8ec71c62177445e8ccf093e040c05a86f3003104be06a967701aa02dc76388f51a7234d409780ab2a7a5e940c780af26c104be7628e650516035402c8ec3016e3b1c0978ec11c625a1c24f87f323624e9c00c412f9d8a399414580d5019a02dc76388f5011634e469a980509e25bec7648603082e19dc6ec83a516b20aac7128873185d035675a80cd016e3b1c47a80d512a654ec76480ab0826018cc67842d06e609ec3708679195e30bc6458ac3055a0d8c0b08e8a81ab02dc76388f51d6a3b0406a8ec531de0334245848900b234e469a806311ba2b6cac8812f0b1a055434487312b0654842dc8c370d9249d415341559d6a02ac02c8ec31ad23a2a097c8f52a660ac446e80b71d8e48240c78ec910c23a2a06ac8f500b2) (q (ReplayFast.packedGroup 6 0x9f4acf917500921fcc3f787f1093e219443c91f910b2167431792fb0e121c9cc018eb7296e1e741d69285039d0ade2c2873708010a360408ac331de022c05585fd0cfa0064c7080630b1a2dac64a8a2d2dce13bc28c837101823734595885d223e04e47374081815617f447390a731c215b4146858d11165bec33c8080851b087c33e981113aa5c14b6c80b684e7438c7364209811611e20ffc019026e04f495d8e5c83f3570476b41ddaaae124a0e8d41104d506661b981a107f602c2044c037012e09c43f987eb056220dc84e844e8103239c0d696bf216d00668898019013a02048808eab011e087c15b80b705c602acc7196671d0e09ec18a4019a22602ac88096772cce010c8f480c121be09dc044801908ce066405596772202599c02190df04ee02242b980c10032119c87b8ebd0572482c0e8401981564404b3b96670086437c13b8089018247a400c841303331d641f7831508ba3b1200cc0ab018215cc00c90f70332053200cc0ab01824a64325861702fe5244578801883a30da400c4089815603048f480891d9a27540d28eb7081e5d742fa836303a24a6476584e9101a22fc1b49459016d074675b8ecd085a1d2c7688713191d05b61b191fe810302040fe84f48103444c0b6808f043e0b8c14681fd31c6020415e96672ef90206047821f03a20694c7080810b19074605582b7016e0b8c047821f062a599c060416d811e022410f82e306f660440b0975d02da02ac216840f253603020b6d81105c60dec06a95b72a7605b433e862b23460cbc12d419fa98e3cda0cdc25902bf5d34a6340ef8082035452292d700b30164066c46131d5016627f805901164d34066846908ba1a7422040cd81aa02ac045934d2a6623740bd80cd0a9a096a066c0d5220e165c273848b0d02647412c80cd026e0b345d78f091e2615c437086bd17da1c240778b3a819b096406a95931e26035488384e70a6215c406686cf2ab63c246ed80ec80b3018c045934d01aa4aac15b809d03a2067c0af953311ba098c1bd84bf1c3a36ec2a685530aae2cbc19483212876122c23c86810c3a187c9ef86ed06fe1b2c0fc40418336007c00680d5049e01640ff8a450fee256422f82cd0081016602c951503ba08220ffc24f003e00340a384612bde010447b8d8f11f50106c1884bf2c921a742308b4100ba01049c88fc71c3e07fc53c84652252020c12980d3122d093e00f99210019066e00f800d277e066c0348a128413545422e93c28337007c06a818b84b200344ac966b29f103560cd818b32d6160406a955d049d0356cb595ed0336200451c80d50316007c00681b70a625b7c51280ed805e5b6c3f791990fd642740a08259259a4744acd8109020a002402a937307da43e4076419babda062c00f800d324203520c5d6df2bda062c4a095ed32d6289465480d4831765ac06a95ed036e14c4889800d0282066c13993050fd6427410493050fde21e4a638a3923320a5c33a8259259a43a4959959b23a2042408283e50316015487c4273abda65ac139920711e909ceaf69113001a066c14b80d504d30504b75419babda65ac52780d5222600340a084a5149e444c8bb800c83274a64445416f88ba19d412c91d10016013c56884590b9617a42f5859d0dc24b0445740d5abda064c0cd921904d209cc0cd95ed059603544298a6281ab0b2c134819b02de0f9c13e95ed060e03549748a60860f0b2c429819a859748240b74269805e09cc0cd816f07ce09f427587610b06476caf6825904d24c1433a88b10fde4664038806f0206002ca8982cb07e624644e596df02d201245eb8a2523465cdc248891f2cf50b2e90c819a84d309f4af68269059509ce0cd92d302dd066e0b795ed060e003413e95ed02de0c1c00683a70b06066c44393e51152157412c802f148220848ee93e122ea1fcc3f7859d0b5220dc8cc92cd00de040c08481050016128ca7496df13b6296413883630bf609ca1d3d5ed02de29741d3920912410e9eaf6816f060e003418185f103360a5c3359109110d0c1e00f96c114ba19fc0238920833757b40b7990513aa09f40cd8a5d08ba19d487498f3057224820cdcb7902df57b40b7893f0b02066c183855d00d20e9c443867904b215f4454826312ce248433e85fd130115f613e893f0b76563cb0e8c61056224844bf867d0bfa2cdc3b18e22874f09f433c84f325664f84a6f89210822167445489db0542431a183c19b2bda05bc52e996b2806221a0cdd5ed032505beaf6816f0327444c006416f83260a2c1d3819b011e15f427581b711f2242415682ab06f605bcaa881fd234649dc1de83cf0792244448088ff12060d1418383e30f3221b2076c0ed03150e9eb3284eb08f20e9c3018193033615f4af6845d0b122f441fe816923460b24384858e8b1313ac1d3857d0b11163e58387fa8b1315644c59162874f066c27584790b12181c3489233074e1d1a2c4c6f72465124604788f7085631648ca90d287fb00dc0178018832757b40cd83fd04fa13ac23c889f152a023c2be86790922488c64b86030b1219340e28559032625041bc82c902de166c3ac82ad18bd0b2627591db05911626275857d244657b413e808f0b1214a429395512a0e1d5c3ac82ad251a25022c4ca95093e49448ba8a4e89231a0c8b143fdabda066c13e889f011e486452787d30dc2) (ReplayFast.packedGroup 6 0x50fc139420b98f2222c0458edd1aaa35440d281350542082c31393a90202124a105cc7905420b9c05b847b003239bc2728433057209f42fb8561268504d61508c7905ce02dc00c820b218e18d40d28601046e04d418a8e6f1dba00dc1f74315834a13942b38273287e438c18a4273803209ca105cc7905ce02dc00c820b0cfa06942008e6d21c639ba200cc79041619f406a82e7016e069411b808b297a186c104820f0b7216cc15084010826063c344997b01620cc416344138ace1394a1f8413062b0c5413e816715fd104e3a981671391100601b8d551dba1a241f7c27d326a50fc9c442379116438c530420b8b3a0a8431995210c02069411b820b043d08de031848b026a02b46dd81d503b60f6a105c2e7016e2984c9a9518830b061415e820a830b08dc0c28039034a00d4147840107de025c3f9882b041631e405581fd271e3b547d58e31235e140424f859d249602da200c185007206940fe826304161a044738a6104a619bc2728944846f006401c921d1cd9082e0c2820b03fa00642008e631cde399c20980d502e607fc2ba82632976105c0fc8237088209e45cc44418032003424198ea846f035400c8e6f02e6105c0fc80391cda19b45768bc7079608dc31b441380321004737800d007239b433681851cce39a427287530ace17dc2704401a43a10021d3c0ab074e07e2200c035030a07f4147803914c2069476e8fab07de025c3f987ef108621e42008dfb0155100617393d3016d0fbe0a384010155061610581fd003206140558039243a39b475e8fab006a0a3c1f78edd1bf620f43f680972b3e485c58980b687df006401c8e6d051e1a042c29805090a485c70183fe853302ac30f83a703f25bec90b423780322634737418581aa0b9c05b843305320d942718039030a239c2d68a60830b07f414c836504c600e42c398c1093e13bc3a182e7016e035400c8c79046e0f9c93b81851cda39a4a5d8e6f168e1d4c603878b17ed06160fe81848533082c0fe801913a2398c0c2c03904c60fbc0c2420b8072112c34084410532082c06a81730afe051470183f18e9e02da105c41314c2112c2208299006a239c22780ab028a380c05b8459034a648c3f987f121aa1f441f8849f31f2082a22cc6810b0a1d3a227c44b08820a6417380b70b56123c0d2858b0e6e2df4bd7444b8072104c4458441053207f4530826304a6112c05580d50fbe239a225c88b082206dc0a281f913c9082e41b882b03e6082a220c019001a104e4038369016d100601c83f3826e50fc0c79557016265ec010968f0259061663c83e701160354a5e828f03fa0b9c05b953b0b0e061476a8edd1f5615ac5cc4185851e00dc21982530b564db45cd8ba311a221e430d863f0c82061423c43ef851e0b9c05b803907da0fcc1f781a487e750fc70143ef807231e4151861f11ba0654045847901aa13b4262825a87db063c058997b2d1e537218ac0191cda29842b18587034a0afeafb82be83f300e4151861f062a0fbc05581f914c23b54045856f08f20fb4241844b09e216320fcc039062a0fbc00c81f91cd21d4c04c94bd14ae5a2c4e441f9862a00e41f780ab04ee0f9c1f981a50aea5a1c3f891f903f21d4cbd180c1011a52f426d43f385460c5401c861f07de02ac13b80950fe247e4b7d80c12f4607e21f7c3e71dba00648fb8e6e862b0a8c30f8039003203540b9940f07de222c76e8b15062a0b2c08f43ef8546035430f862b00720fbc2758b150fa65ef423c8a612d160ae44ab43ef854603540b9861f281e112c2418039034a15d406a83ed949a5a2c4df42a38546122a1f3c6790cde3b721d3c4171efe0b2c76e437381aa05cc09b832f034a051c0ff432f962a1894bde42a3865e03540b98039003215e40d282a31cde19e4370841703fe0e9c1b941ff8032003406a81ff02e50dce657968b16b90a8e01c832f0af2069406a8173028e0a8c20b867906e50e9e87f926086e7550c93042a3865e03540b9803905450cbe01c8019065e222c737846d06e602ac173848b2a7602dc0318563034a555c27282be86e700e419782a39dba19bc18a82cb05450cbe01c832f0156105c1b98a611daa022c2b68679297a0e9c1f34373865e02ac20b80390ce20dcc04594bd074e15dc1f3d26119490e9e87f842d07923eb21b9c5150d150cbe01c8373065e29821b9c08b091654eca5e806311ba555c0ed849308f23874190862519650cbe33882e7016e239c3b7858721c6069218ac1b7085a0b2e150921d1d650a368ba80b6810315d402dc14700b6143a01cc67d00724a645618081014a00e62fe867d003200e417380b7051a0264006847918f2122ca9d953d00c62b0c7378e671f5e02b433c86e1094a34440ed8ce701a2344a15fc037287e556a146c2e7016e19f463c8ac30102022c245953b2a7a018c2b18faf11ba555c0ed8a8d1da2327474a40818392222a01cc0ab01020a34165828d01020da405b98ef015619f42fe957b0032347c734856d00721614c64924729de08b403192c7018252ec0bf8b6d15b6510cac88be5154a4b7c26886bb17d900e62b680191a3e138c33e85fd2af6399c2528b531cba13ec27c82bf1cc60524a5680391cc2416c97e92b8857f0064c7a82a1057d0b2e1b480b731de0c1c2718df31d9615b416543078cfa0ada165c5fd0cfa4f94b8282b71d56))))) (q (q (q (ReplayFast.packedGroup 6 0x14c40a386752f8e0e5404a87f121aa087c1a3820b0916284472083bb150e61e4bb6870d01822a143e694f30992154453d420b843e120c105421f827603540b98147012a1fc486a81a3009a4a640c981f9016e0e540d58a0b13720eecc3c804b018253d4222420b834603540b9804d253204ec33a8147012a1fcc42182570fe243543fa97c71aa6353c0d59725072a064c31c8531142a270c22a83bb079a1c5c3869879146e030418284e729e6128421a41f9916204ea0c9c1a3009a04ec06a817313aa5f1c0c941a3809a03540b989530fa607e4b02888b03464bb20fcc04d0af204ec58a8c29090a117445880b6809b04ec06a8173009a07e45308675116202dcb159217018202543f987f12362435466d81a50ae65e6ca7941f981aa05cc09d81f9242e03049268855016e1674987924b034a127cac041f9827619ac2f8804d03f21fcc8d886150e12082c0d280d502e6051c00280190f45082e2bc97c283f303540b9813b16f65a1c05b8b130349077696080b6809b03540b9813b03ba0694b4387f32362013485698fd0b3a1694ade8b97016d013606a8173034a5a1c3f988652362600c09d80050032500c75e8675016e0aec314840f0e320eb4bbb8eb1049a0bfc2ce804d25a1077609d81dd28824afc38481370e0a025453087f3162a19d48d8971c83bb127c8ba8185896602da09dc0d502e6001400c8e6b14c604ec76692ed0af213ac33283191d22485c0c280b723ca45dc40d849f257e05d43ac840f2e665394b874185800a061453141a38aee61a209dc00514c604ec05b818588ba63aa09dc0d502e615cc00280191cd6298c64e92d71d2104d62c6848a8263052c2b2886881031c0c1bc40398c020822009c71505260202002c131026a001409d82a10072004c0c2821f15a60af41d34013826a04c40558005027600e40d282a104ee068c009820b1da9004e41c87f3106e210c3f590bb00260eac30b81d18cde5ce20d1c135026202ac002813b0072069415080191cda39a473185f709ca11ec0a481dc830b04d409880ab000a04ec01c81a5054200641b981851cda398c337840f03f215cc340857f169205e40d18c3b157a36f20c2c131015604ec01c8135052a069209dc00504ee04d409880ab030a00647308eab0072051c7588839074e1fcc3f588372176004c1d58ead2e0a0ffcaf74005800a061409880ab00723ac409a8eab0032398413e8d8f1d6619bc3408a14800b04c405581350072069414c8019027609cc0ff800d2a2a02dc00281d11069001609880ab003204d401c81a52a2a02dc00681ff000a21ec0e8d0d52932074472e4005826a04c40558039034a0064a8a80b7094a003415c85f7087610e4002859d04ea42ec1b0827b30f2398c060926929222b9c9229668853304d401c81a5026202ac14ad5152e0a02da139c131015604ec09a8039034a00647368a6104fa0db427381d1018104ee09a8131015600e40d28019027639b476a827d041713941b6413b827604d409880ab0072069400c843304160eac3f5883901321684006420b826a04c40558039034a0064b828e6883bb337409dd515016d04d609880ab007204d41f381dd0276105c7bf888b1aa2355476e82cb01161d6a09dc131015600e409a83e703ba00641058e6f052a09cc3708299085a398c151861f03f25bec09d80c085471e5461842998032347c69080990ffd09ce00c820b026a347c690809900720f9c0ee827704e50a5600c81310072082c73682b9026a347c690809907ce0774151823704e709ec3ad8e62846f30bc60783f523125da2105c131015600e409a83e7041602dc0ee827d006e567c8fb87f30fde3b7442187d710f237ec21e859d0bc6175c11b82a314de1d9211bc13100720f9c14c85e7142d077609880ab030a00640ee420b826202ac01c813507ce061400c939703bb398475995ab1d6104d6340858507e2061400c820b1cc200642c286810416347c39b97b903ba502c09a420b8d020ada0eec7370b0a1a04bdc940b0a560064bb941358e6e1614293849f0a5604dc34097b90032330c00693e3041104c601c82e7016e04d410f80370262274406a88e7030a26bc41f89cf086629840ee888b2fd606940b490c483bb1dcc09a8a61043e04c44e883e72e1904d663c808b01aa00e4a5e8019026a0694a9d81dd1cda39bc14a8e6883bb00e409a81a505ce54ec03190f10562223c63c808b01aa52f405b8131006e07741058ebd052a0532105c039026a069444782e72a76018c05b80ad0b0e51441498895093e0d0456d825a83bb04c406a97710c2d04d609a82e7016e13fc01c84330262035400c81dd1cda39a472e847b13ae129430941dd81aa205427f8c7905ce02dc0988d1903ba3b5c3cb8e8e83bb00dc28141358262063c0a881992d8904c606a8185003204d473488e71d5a34fc6a082e718f2022c150846d016e1ffc765830d094a15c446d8e8f031e555c098939f161254fa09ac0d518f204d43a1836508e613b427780390ed20774c5c82a12702361c1d292fc83bb04d41b2803909c631e417380b7086606147598cd51d6104d663c82e7016e061409a8eb31d56159c27280191cc20afc4d7413580720b9c05b8c79034a04d439f80d522a6082c11b82730c3a082403181dc84e70f9c0d282e7016e018c2459557015a1b940ea81db05ae) (q (ReplayFast.packedGroup 6 0x8417e80b88183059c0d1827d0032001431e40b98222633c87897a52e7502d60d18185287e09f4003804d000a02ac06080b51da617d441c87f3236202e40bb80b6817306140d19731107102d605580c106f606140268815034650fc13e808b000a00642b4817f03d60aac41c8e3100b61fcc3f587f1199e1c243598837213a47e405a800f05ea02e4c1f97a303960d841b3840707ae0f6c18480db2c9a0b4ca40826f1a8a1c742fc96e883d702ac06081a3030a001c024830d0ad220e43f587f1213a47e46dc4185830a00140d58ecc834b5cb43f94185800e068c0c295670349061600281a304fa001c0c29225111e3764a2a980501565a9c1de83b51db6105c3708c30830b00140d1827d011600647488185055a5d748db8758830b0014748804d1da6351c6a181a30116001c0ba80a70a5a3b6c0c280ab242e558cbd180b7103626ec3f693e91d5d0616003800502ea351c6a181850b0e54ecbd28529073236dc0888adb157d061600281ab1db217dc15c804d1da6068c13e8007003248747578049030a3a4427481eb0156485c0bf944928fe1d6440d80a72f463b6a0f5c08b0b0e54ec0b4839f2f5e1a0c156975d0eb21eec1c589b2835717d40d1827d000a04ec05b83fd0885069600280b707fa2b720d1c019000e00147359567016e065eab0920a830b604c91241778a72492a0b9d3650405052627285028277001cab340e3886601343f987eb23625d9cc7e8616814f1614acb4007800e061423580e3014e02da071c019001a001c0028e6b009a39a40718e6d0be204ec21994571cba223c055849f0b4a10e443e91b1111a4384bfb86d9300a39ba09dc019093e001473580a7016e21d42d28438814f12cc003c007027602dc00c8172800f04ec05b80e3034a013400380a7287d001e07181a5027602dc24f804d000a001c769935511461fd49f4980b1d5d001e14b80e3034a04ec05b849f000e025c3f890d526aa01340cb40078292038c0d2813b016e01340038177032f0da447341778be2127c23d94648293038c09d80b706d2298209dc0e3034a127c0268005003204ec76c8ed51cda00dc14b8e3103220524a7d80968293298400c8e6d07e6069209dc0e3034a001400c813b1cd6298c0bb804d000a04ec76980e3034a00647358037093e042a09dc1490be2013400c813b1cd211ec07181a5009a00647348433093e519209dc1490cd6127c72780e3034a013401b82970276587c04b8ead0c2e1fcc02485da8293038c0d2804d000a00640a48e6911ce05de0a3943f07da06420a4c47b01c6069427284330032052400682970b4a412a0a4c47b01c60694272866b0be2127c7278433003205dc7308049032e02ac0a4813d1cc6397498d830d01ea09fc15c8451268616740f8975e832f006468f8d21011604dc07181a50866127c1f68e5d13ae1a1c44c8b011cde162c21181eb03de065c0648d4882ef04dc07181a5086e00140a3943f03225374aab818f318e018402f80b11b6e0fec34d83388277139423d85f1086600dc10b976708e21fd443a80970c1e10fa071c1ff0966038c055813b03fe087c13e849f034619d412b8e31035614dc24f813b04fa038c055821f03fe068c33a82571c6234f469d8093012a5a0c0168ccd30063aac98d94130b6a05da0d5c0e3015604ec13e849f034607fc2d38eab08ba06aa0bbd43b03ee05da12bc0ab04fa068c0268d3f1a823b2c2b989552e5211bc27188152fb6535c1048b651d59087e09d827d093e0a3407180ab093e04ec13e804d11ce38c4105d62d13a907fe09d827d093e0a32071c0e32a7a02bc09d827d093e013400281ff016e082c34d8dbf2f4a04bc44a81371a32063c6db420baa76018c87880ad0ca206549bd41ff86d2038e09d80e313aa06140eec0052806298a071c13b000a298c02688e704fa127c2729209111619dc0c08931113a21e42ce800514c6222c388804d11ce159427f927715fa463c37080e3016d06ae2ce85a503b9068e02680051da638c4766413b803204ec05b817386d2003209dc019000a39ac09d8ca91ccd04ee4a98019000a39ac24f85a5087221f48d8853a809b006402680991a42347c0d18e6709d606ac5ac813b003201340d182831ccd04ee09d80d502e6006402681a31cce510438492bf026e09fc0068b150bde185445d88bf10c621140ff8e63081e47f494083a91b1a39720ffc019009a068c6e18e66835700640268e6d057204ec13f81ab0cd6003406a81730346399c58a85ef1a3e348418c80491cba5d1473181751f7e0c34bde85930b3208bc384824d0a6618520fcc68f308d06ae00c804d2fe639b20d1c019009a03540b9857303fe13fc09d85310cea068c737857f150626fc0d58a870e2e1c64731820b149a10540fc8a8506a21eac51a8a89060a212c1f4420b878e09fc50841f98032013436e80d502e613fc0ff81a31cde15fc2b99299027619d454181ab080e1f2400c804d001a23742ab825a835726fc00680d50a621ecc3dd87a5150a293461d8a890dc61b7c2078179077e0f4451f8a350d62212c18241a3827619d406a81730e221b84ba7928311dd013609d828b0099064e0a396ea809b068c026813b01aa05cc94c81ab03263b4433a84170dc207e422b90ff28e107e6b44848a832703540b981a3009a4a640fc80b70356064c04586390276) (ReplayFast.packedGroup 6 0x4d5405c41ab82de6484527416f81c605bc52581ab036b481c00241ab81c605bc525806900324e6c02587f30fae117422396fd0b3a227c12c826c82df06ac002801909fe06d498287ef23321fcc3eb882b005e0f0c0b741b5800a00bc98287f30fde20ac3eb919902de4a6457841ab81c613fc70f8fc7093e12bc25b859d03561dcc3888571240e1fdc411827d26b224c445d88f121aa144c16694250d0611da0d5c0e30356481c4b241ab9f8e167423180e309fe481c3fb882304fa06acc79892310aa244c56982cd216222da0d5ce1f240e09f43fb849f11e213942b290b5299e0dac166941881c75c1413e81ab149e17d4be380e32d0e1fc486a91f90fd642743f991b10ae6051c33a8fff0c2a4ad4554859f0e1a2464024830d0b9e23dc33f81b5093e38c4a4988e50cc628920dac8f70cfe0c340248801147215cc9d38a2529e636e4a7888e511d215fc3ae875519f506ae13e857300960a7c2ce81ab235e231449c85b52bea29fc54a96870fe243543f98843093e12bc9958e312926235c4a09711284a1d640e888d283571674b4387f323621fbc8cc81ab1c3e127c4aa846f1ffd06ae92f80048347138c27284e708f202344ef41a1836a292a0c8c45d2dfa545c49f4187811e01a470c4001803e24840008a5c830b500c0064177853600bca8d90bd09621fba0b8c5a7105a0a1209dd11f12e23eba093d3e51151046e09c8145144d03ee120811a81e31ae437540e391f65f1c52740db8606248205cc95901aa2392026c019000e0134006801f000202de8808a5c816b1f8492e40a9828e191a039c28f139501360038c610009006600c800d000e09f400293ad0019006600c93410032001c023801f000a293c8898a4b298e183443f8759010e59bc92e825111890066889801f000e011c00281710eb241445254007800e003400f80191242001488989230ae6041c039804d1246041c4698a29012b103c0164073a226248c00f88d3026e2bbc0b884e714521c642079138809b001c0068005003e234cb3788c900621412016c259259a494c1754019800e004e880800c801f58b447b4007800e234c00c8923001e28a400288310ff2004c0c388f6800f00640038922803300644958005020e00b44698073260900b62b68107259a1f843f387e50fda22348fc888929f22484c088927082e5e9c33c84de8033003c5148005005a1f843f68018805b035492f892280330354491930529f2234cc748920801f001414980190ac6003c49196f52c15006614980050032248c207960b028a1fc48fc921280330014017800f01aa24ac2c58587124e24842728c42801f03544958005003223dc0098a29052645d4176849f124205a40079507124e280c2b5813f137d006606a892b001e0fac493401382ce00bc9de88c92806234c15093db22cd003e00388d30d021d3c47b82b732422482003c0d5000a4c143f78879000e023486d80a911ed001e98287ef10f2280c06a892b005e436c47b95672c5a127ca3b8920800b00140098a630cea0014009800713aa00b44e88a63003209140064007802600b44e88019001a00145318297009a239c003940d13c65144274836302761c9409183fd001e42a414e402d800a004c53185f50032003414b8007005a064404a888b0cee02d44ea85872f3a1c2430a88bf0fea04ecacf80b6816b00140098a63012a222c2fa8019001a0a5c02688e7269e22ec86a813b01e22c0204ac005005a064400980072a9a275404a8a63274e04ec4d780fb016d0256009800514c617d400c800d052e50fc09d80b707fa025404b402d816a02dc009802d041502d6009801903ba0032055c297093902563f991b121c100b60098019000a298c2fa800d052e20e43f991b10276438405b4013830a068c05a8d1d018202ac0a3827d009a0014071815b0026025405887f102f647e40d58ed30eb215a491b4013805a0c7c19082c70032001405a80e302b60ab40c281a31a3a0304055814704fa001c0268095141a1fc48fc80b91da61d6427285690026103c5088edb039e135c24040b9830a068c05a8d1d018202ac13e8019000a038c0ad82ad072a19fc33a8a14805b06140d180b51a3a0304055814704fa00140938017005a012402580ad21e2025c05b87f3017232046a196011a5d02e607180b502b6049c00b80ad0252347406098cf084e036c00c8005055a06140d180ab028e2ccc3ac80b91d79049e00c8005016a038c0ad82ad1a3a030405581a304fa01340bb81a1024e018402f92e1067221444ca81bd1399049e04580ad21e24b8416081268343347405a80bd011603d40d08023034b633c12341a1816a018c4c44177816a3474060808b000e0becad1972081c702d405e800702ee609c07482f701c505de0c281a3016a347406080ab028e09f4002801902ed038e05a80071a3a038c0d0819d030a068c06080ab028e02f413e808b000a0064970806121e255040bbc0490c79038e05e80ad01625b1400b805f05f20fecc1385c281830fb4c63818f02a236dcbd240b59a3a068c0c2943f04fa01340028019016a0ab40608ed31d221d641b184a710ce3b6476d867f1632281a060c0072ace068c0c2943f04fa001405b83fd034a025a05cc1a3030a09f4002813b016e0ff40718096816b061402681a3287e001c05a81670182012418680e901ca))) (q (ReplayFast.packedGroup 6 0x62a01ad6f529f10096000867d0bfa55ec90384613062592437889590b9a158c01280350afe15142a588fb219a197c20b867912dd00d600086f10ac6481c4ac9831007a28ac00f800d034609f402d87090c5e18cc2dc822505424cf40bc8802804b000400f800d028e19f42fe89cb00e600d4b4182530fe61fc442190d51bf623ecc7981a32be61434384849f0c5e171434986c92b32131200cc015049e000200ac0130002007c0068819110e0064002801511fa041c01288a909ee04dc09c83b914b100564438019000219f42fe80150b1624fccaa81c8802b000400f800d000a096400a867d0bfa09f48ba959f27c2127c3f7859d233218bc96681e509aa135c5f688ad089a532200cc001003e003401b867d0bfa1184903983100ba1bc409380190b1a12649db87ef10f221642ce90c70c5e1ed4626821b179d006623080010cfa1bc4c1885fd0afe152c49f99550425004e009845d002b429c0004013800600044908047000d000e0008639000600540098019008f010485a401580060054009c01306050096bbd9624802b0054001863900020064020803d05e660c402e964908c2247401280fb007a000400f85d10d4a2fe484884c501061bccb914015a40e004c00240038006004e000801f18c20032001c6392f6e0012000c0152c5a00040018a5d008e001400a80db052e3f1c70f84630026238c903983100ba2c34a6788fd22464734046821d14b205fc49940478026011c0288014808f000c02388fd03220052023c0030026238c0008a5d103220ec00a856d020e1174ab384af096e64dc91d85cd267a296409c817f05160eba009c01508ba00040098005005e000c06a88fd020e013440c883b002a012c22298f3095e12dc49f942514b204e404887f123f25752009c00301aa23f40008a5d103220ec00a806908c6387c7e380db31e612bc25b859d127e509433b8a590a6e55a2000c015000600340098001010a011c04994cf0009024e0018013001a00540008085008e22a4129845d253d021600680030026000440c8015010a0dac34c408580060034009911311fa005400083e1000a041c47188190132012c52c81ad02fe1a6422e9713133a096488b8b6880ff0314ad68528808f000c06a88fd14ba0264006966d292a276c52c83772eba103c2af836316061d2c64740158006011c03f801514ba23f48898184802b01fc0238085002a292c8808184810b01fc02380050342001406a858702d2021446b8093113e2ebc1e2409382d2444c00693bd118a012453f8a950b0e035413e959f22ea4f843f7849f0b3a4664bd7919f0a52029cc879503259a1ccc96f87591282135426581f72e9604fc2298b42810b444c00696f1000901fe0238003110e293c4ac8a751472200405c80d50b0e444c0b4800d002a001433a829704b24c1487492b30fd61fbc1f28407213a466496691d1020604240058009247207a4a89886b02f6272c0ab8a25235650cc09f89190832596cab783c480cb11840024047800601fc00680652806221c53a8a2b0cea011c00281b7010a05d404980a11b864bb4bde84ad096a1c2459f94250fba04e451240a18006221c01e88e50ada40bc050843114be2a2c2418a80814305d40db830d2d6e200c51281391379024e001888702ea00f4554830d32ce2394b5b8803205e417c0d689d8810b01fc0068065280619d40238005007a2464ca1862880ff011c00281b70006440408680da80cb011c002803d0006297452791010006297400693e5006e231413e809322ea1fcc3f787f1093e210c43c91f910b21674032824d2d7a003404987f123f21fcc432800314ba1d649688145081e0bfc26083ad06c21c246ec9441128258f446b4065893e000c52e8dfb113e1614053990f0eb22504314963d2e6619bc46b817b23d6234a023c00324be1f843f68047149e019452d800c80cb000c05b4047a4be1f8443b87ed260a436c0069101110d000e03f800d222601940018005008e02144ac86750ae6497c3f091f3231a4c9c48c966d155242aa042c04700ca000c002807f001a444c05081a0808f0194001800500fe00348898a4b0336293a001c06500fe003488984a927fa599c09b80471496293c4a084e7293252b444c8003213a2b8a023c07f001a58ec13b93fd026e599c25480652226011c0828173010a375438c926d12ea28a2082c9591232192c51240858b4a57a484c8619010a22e42738879231e2892042c619117222ec43c90d5231e143c2b9895880cb01fc0068085020a01fc0069113024a001403289051c2619d49a09667026e0ecc2cb40658cea59b40b88064824b001408385730032041403f800d222619d412c86af2876445c09283950cfe27ea092c07f2cee0032082c07f001a444c5258105000a096492e87e523f259c4b3b8758820b01fc4b6800c81c709440af407f81c605bc0d5807f020a0014c9089cb04a22aa40bb4105a40e25644b988b680ff038c0b781ab051601fc176895880ff035402480e302de06ac14584ff037a059c186880300fe001400c83fd298602e451c88010aca4c142fa87f30fde46c48cc934f11f619fc2c586751ffe4b3467690e9024a168c2cf8105021212f438682b2837b481c071816f03560a2c00283fd037a129405c88a5123106f60de814b22ea24620dec0970fde1fc443c90d5298e) (q (ReplayFast.packedGroup 6 0xe001807e8003030400042d39c360002108c211000106c60d8800084b7096c00042d180061c0a040c003010106660cc8000859b150400041a983520002165c32f00010b0ea00800080b30164000412f825e00020aac15500010b066dd8000857f000c28842bb898e000215bc00326990ace1a080008547000c394429f80061d3214ec7e300010a6e24980008533000cbae429580061a82149c0032ba50a46001951c851b30e4000428bae760002144c003061d0a1e0019712850b000ca5e4283af2a000213ac497000109ce161800084df000c5a2426d9b8e0002135d6070001095ebd2800084ab5374000424f945a0002116c22d0001088e00182228497000c9d4424780062f82122c00315d5090642880008463000c50f422580064d7a110c003305d087eaab80008437000cb794217b1de0002109c0032ba1082ecbd800081eb03d40004209acae0002101d8c7000107fec67800083ef36ac00041eba60e00020f4d44f0001079666c800083c7387400041dda6fa00020e8c0031b9d07266e88000837b000c32b416182c200020d6cdb1000106ae19f8000834f000c8de41a580061bda0d1c0032a810686a9e8000833b000c9d140af815e00020cdd1b30001065e0018220816702cc000406180c200020cac00308f1031600180c480af015c000402b800600aa058c0b1000102b60568000832343c4000418f831e00020c5c1a7000106163f994a70fdd05deaed800082e7000c3dc851f174105c65bb8cbc82df059cad2404d998e01320b6c42d1efe047a0a8c151000105ae14789e482d3169c1488b9a82bf000400181a482af0004117931503ea50020a8cc1524e650020a2c333000104fe0008061047a43c2093cb9b173e177c5ce41258ada1594785411b86420cb42174117800600045b081e3016104464d489a3099a2682086c337066206ba03cc09729b201e2084c27d1e11041600187fe81f7659400040278222009a075cd1d0001036ea998000819b0004aa2859530c6082205cc14305120eca05bc323286d018e00085f100c61d4c334851c814f000c3b886fd25f1029658b878f014a1e4c3c58cae814b1e3c65887991a1d02864ad8cb48133263c4d181c31335024e00092e117b50236017809729f244b2045c0170042056caa9408995f60e6c1d0838f18f901762b284e500b902162b5850680bf000402f819d015900e600084fb0071020e1b4800080e72374000405d805e33ba02dcb4f0b4a16ac81b4051934e266c16f8992809b2a9c2698aa48097203c000404784d60002020d2d700010096b158000803f14c427f8019002600040018069162a15e4275984d2f8a18749d4862522ea127c001857909d61cbc8ed80d5097e130c3e993dd155e0c7408b4019800e006400080d52202007c24f802502ea5ef438480cd000a00cc06a8d051e2231b478740259e0e5bdc3ac401f80022c542f780d52882370c95f87091ffa3c1c3ac8137006e0a2c2844019800603542cb837b06c65d747099101312d001e003800d002708c4000400d801a004c00c94032025006600080031bd637a4c7785fd0cfa638423a88071fd9005609f8001050e0222009c0010b0e54ec90498e10cca11b400790f10562004c13e8617002a4ac400240138006000400790f1056202b40ca920908da54f47d7953b0b0e63840578013000a0056000920b100e393418b903c8027004cb0b8e4c8027083cb76816a801f018c000400d8002003488081971e81003633e953b22023c32003c007201600348898f38801b000471d800d20f60a5c2d293e1000a0c5c7069034801b0004a9e8c7931de429c83f92b712fe09f4158867908c243a40024007800203542cb80071e164a64808800d014a4032006c5f50cee5c9c7f5966d2ce63fdc09b816c800f035400394032019001e04780d50b2e09f4003800527c21674168800101aa19f42fe8007000a09f49f0859d0c5e1c248639175093e00dc52d87f30fd620dc84e93bd1fd601241508ff72ca61f8c17f9684800f000433e80d5091620948f04003811600060018013000e003c00380130002007c2fe867d2df655ec00681b70b0e05a4b168a2b0172005439b90c520a61a9c153875f2292108c26e8fa4802b000447d86e10ad619e41c6400d8026254c00080130bfa5bec33e800715864bb4b1681ad11f6448433c86e11721001e00080070cfa004ca9d8015000e004c00280010bfa5bec33e801f001a00dc1838ae531c2158c00c89050692259200cc001003e0034083811b1efe225a00ac001000e19f4009953b000e000400985fd2df619f400f800d08c25f245618ae5085a005448289650822156a00ac001003e003408d8f7f280a092c65140078026000cbdb80068027000c000801f001a004c00a892111ee001c0208037123a481c49582cd0291005600980010bfa19f400a8019004a001402381b701aa02e40d185650096272c12a804d144a000400f800d0282095401796db2be61fbc38491990c5e18cc868859d04ee4eca026c9cb000219f42fe801f001a02340a890cd09f201cc9dd968300161fcc3f790bd105646642ce94a501d5012e0128005008e06dc05c8565000217f406a81a3145619f412c804b144a05441dc404b8002007c006802f02825b6caf987eb0fde1c2484e91990c6601bc15080092c622462023c001003e) (ReplayFast.packedGroup 6 0xc340ba83df07ba1074040419f9af262cc67a823f0522067c3018fbe833f09dc11f819f04b2035488e8cf51e8e19bc15c925f0fce210c17484170d0a3d220cfc2910106015c1a4803f03fe4bb432781f905da0d1a0c5d53b01120e7a0bcd53f02530b4416040f986ba5f0207bc19f1e7d03c610e826281bf0c8c07c80f3044a01f4106828881bb065416b864f0d05036627585790ee61f4c3418213145d035e09f82c281a70c940578057007a044c056807d19ea0ab41a6833702520e72044c2fb01b5013602f80af0671006616f8a48802701940f540038082035400181792542004c00c804d00ca2c72026c057130e02b200cc003003201340448369020e3bec79291ef019320748cc925e8113000c00c804d020e03540bc92a10ae63c942078220809b2fec04180d525423c2c78385971e12441c273841b2ab61c2438a8dc90ac63c4c78782b70d0254dc3e540198106035400181792542004c00c8aa1020e3c2c2cb8f09220e139c252955b163e133c26c8b2120aa2ca200cc003010603540bc92a10026013458d80c92f82062c5678089003206fc2bf8b22811305e49508f0b1e0e165c78484a508362c7c06c8088819303540bc92a106b2096456f404d9de60db200cc42d1efe2c6a001c01301aa13ac00185790522476c0268019020e0324069975b01ae4f8c67a82ad1555035e6b38d5b081e2ada064c0030032041c1488579002651040d280df01ba189406498a501ad037600980030032041c2bc80dc81bf0dd45fd81c481af035406b40dd81aa33d4156829901af2aac6108c1f01ee5f04269835d1849032627591db052203549f58625053210b47bf8c1d191215dc5a6401989d615e48ed8291010613fc06a85311e0e357c7848019000e4f8c9f58f1128820acc7898671057209ec3128411046d013627580030af2476c148808309fe035429892bf009a041c6af8f0927c60062026d2bf0522013406e80c901ae003c01582090b320b2206ec2912eb6004c1bb92bf0af2020c27584ff01aa14c455c8aa1156e0b2c0e1933100323c22026d2bf0af22fcc2758559009a09143d2848a809b0a4427585790ab21bf410b87371a0d004e009836b09d615e414880830006013427f83610a62068c97a80f106e65104bde80df001e037425a81a7005233d4156801906fe041c17687590fd22aca1b9c36b0006020c97a80130af2013427f83610a620dcc29282cb0e6e33d41568019020e2ac455681c3153d0b2e275857923b60a4414982cb27c60bdc1c38d6686e715e414883730c4a2abcc52802886e733d41568aae81e303c4ab794408347004c1b58083000613fc29892f5034633d415695eb0031068e18e802906d5004e1b58013000503de0c580f72a1500a6275857923b60a4404193e30566510483080c10c4a4f72009c0d503ee5f04190800f00260b0a001c4eb00ae0d242bc81f703fe476c01e83730226000c01481a286e74bb41a482910c9e015c0ff803d248a01f2026c0d506e603541b583771ab60e341c5804d06a6109c62283f903890e2e06a842d0af613ac06f834b0f7e0e2a1c6c0d5085a0d5c3d7838b988a47b2026c0d506d63bcc1b683770522020c216857b1c224fac12c804d07162a8c5ec84d917bd0e2e06e84b505da4bd467a82ad25a2584c5cd43778522020c06a842d0af613ac99892bf17e612d43dd87a90f6e5b4c8f6855907ee113421382ed06a6174a189c31300920dda189c0e501c231ec363831306ef0ab4ac289b286e7015c01e81ff241e109c1a9807c86d70dac77d83631e490db61aa97c0844303544c78221136d0dae06a83691f663c1a1b4c57301aa4a840bc89bf0afe05b21b3c06506090d96190831f058d0d2602b8190868f49140a84197801e065a165c2cb05250c1602b803d015a0644002c3411026001215fc00f015a0afc06d426581aa161cc70830505fd01a6034826484bf01a412f426380d2098a002d36300090d06ae4800480fb01f40024115822a0012089c1130009097612e8004821f043c002403b8076001201ec03d000900fe01f800480af015c002412f864a04ba0b6c1b702d90cfe1eb980682771dcc09d4337863e150a080c62d02010b262bc82c88667050c587428b81d64cf2129c209051505a6129816882e71b0c0b9420184f20802198c5a51f6d02ee05e80ba85470a8c14240898e1202220ccc199053107260e485d481831884060432f81aa2092068c51b01a101f602b807c8633003c22d4317810638ca11dcef91e1204f411d4315811e45dc685430f86a610ba183c049104d0bd624580db00e6003c2a6965f05e90bce00782f285f7193c17d430585d601ca17fc48b31c20acc12d814526f1078e19081e285f7036c039800f0ca20bce22d8adb032909b617982fb04da065217dc2f305eb01ccc72819485e7036c039800f0caa193c22d854d091508be0248151045e0c3415642ed8b2616fa151c2a3035106f62a3854f037a02c20f3c18f03cd06ae3a981aa85d72b6c12d42e782f601ca0f2c1e500090a36021966705190b5e10b82c284430904907406b8ae653e42ee87ef02f6466403580ac837702041ec4185836e08840dd8a4d030a268a110c9d31322061612090b282af05140c882c303fe491419a832102ae032c11040c18b2632e203fc02f051e01fa05dc0210176093a03fc18527d1)))) (q (q (ReplayFast.packedGroup 6 0x606120842e82930904187412f807a0832042c07b215e0214032410f807a01f2042c07b04ca06dc03d953b008a0334040818080f7079403d81b7222603349f29921010a0366007821e810b096406a8c79022e006408786e10cf2036436a8ac324ee1bb487a90ed06420c7c0a49039010a40d2087cc79207639240878c612109043e63c80d500320684057821731c2429c10492a7001e30dc0d540d998f2035453289fd001e098c09f821306b20b5c077829b14fa63841048c370be501ee02281b700f603340da407b8102067403d803701b238fc00c917527c2127c2ce800f00e6036c0ff817b021e077412b813f048608bc0c3410f81aa41ec71f80011faa13a400c8083064204bcc1d91d3049a09440a4903681b338fc00c808300ae0d2418181ff043e0ac48408fd5015e095c13880d880f701ec1128057043e02041348331022a00fc0874225894a06dc04081de80f71294040807a841317f4863817d0542455414a410f80ae07fc00c810f00fa04fc07581dc8407182402241dfa2ea03320cec609036e06d40ce81bf808a03320d5c1ff015a0754937419dade206d20c0d59f0fde46643f988430cca05c612c812482934a9cb9a412585ca4744158804f032103be56d8072819b001c066801e81b304bc3ac40cd819a003c06c86390411033603980d90c7203342c382eb05fd033663c800f043e07fc06d807301b218e421980cd05360c640ca95fb06ca49142f786ed01de531c252887504b22f7cb68985e81df3ce477d8f3f0cde13a42b581aa81b3020c06c80ef00e60224a9d96171e7631e410b98e115863cfc08b8adb03b2076c33c86e1223e05c4566870901a2132c1d140ef81b23cf42c3800f00e6096c1048adb05fd036606c800f03fe036c403825300923c7a06cc00f043e07fc03980eb011213fc019808301b231e42fe821731c22b0c271856303b61af4aad87090c5e53ac09d94c105422ba206cc4ff0066006404180d90292585c77f814302aa1d6206cd6171e81011e01985710d79007e01980072c2e3c3c00f867d042e17f46b08f0d0032011c06c9393083e067206cd6171e1e085c27684ef1ac24bf4bd64047842e138c2fe80191e1604940a486bd100e1c24782817d29d6416c2dc82a105164a8200fc0071e1a3c444838f0b2c2e3c3c6b08019243a13cc782827b020a3c1a003c01f000e01cc00780d50586096c2ab96171e1e0af407782f51e26046c06c8f0a800f007c29880fd000e531c43d90d510fa1f5c25280d50b2e139c019929904b23c4c37085710cf206042f686bd1e1e1674384817c803f4efc0df8047003d06fe2988041000d069e1c8821681fb0094001401f81aa09f48ba801f0a62129400384f3201d0066107848b041e0064a9d86a30d2a0ca4193831d06560be417b85790b0a0dc48af842f037e015c07e81a7049e00fc278989331360b5c29182af067d06fe10780192a7616141938579063a0cac217869522be0bdc17e81bf1bee04ec291851f046506fe10780192a761614193831d06565f0421781070426014207ec0570076069a054c09d0089006610180a9003204dc0418dbf041e1a8c34a831d044a122c0df80fd047e03542c581df3226457c3e0423f863a0cacbe0899f020e37748bb8d5e837f0be451e82f714660df41c48a4914ee07843de81be844b01140548019026e020c1128d7722ee38b2112c0831b7e083c0548a730cee19ac1018019026e089401991771ade35f46c08149253235ca112c0831b7e083c0548a730cee19ac1018019026e35ac71383171c6a00bc08592991c5502a6054820380ae00f40d340a9810600646df820f063a0cac17b82fd0152012407386d32f8102a60418dbf063a0cac17b82fd04065f040738017008602b40bd8225094a35ac0548ddc844b35bc70086111bc9080e18e832904be006406a911302ce644c1018d6f1c020944a2584cb13e5080e06a831d0652097c04184a51ad638ac6fe8e0b0aca2e9c12889f50b1638d200cc0831b7e1a8c194831d0d520bdc11f80d52226080cc6280e509fa005c024803d02060b5c056825f03ae089400c84a51c7a35bc3ea8e008033083c539801913e108fe0418dbf063a0cac17b82fd046508de31281948467039407497c1007908966b5944b1bf90886120842503b9084e09f8068841b043c03e420983220b0c12480ad028a096ca7382f283f349141154115807e04520cfc0d52a7601240448274822b04540cf41c987ee09aa0dfc31d064e10ba0acc3630e320ccc119916481ff49141a04045a20213d488981bf04da4454b3980450106003c056819102b202ec127802b044603fc07983192bb2195413392e3032906fe15d8083008a0724b39800f015a055c14181be83d7019424441c58066556a0dfc0830632154cc4281948347044c0cfc25d00f9020613b964104fa020c2158cf5047e020413f98b31af23cec0cf911d01aa05547a08f47326a21d4a63803f04e9067e040827f1e7615cc0db8d79010610ac67a823f04ee04f477f80411e82017c2728049061a4c6c0ad80bd02be00cc1b694e10d79057e02b811302bd04f62739491027a05eca578057015905fe5e68c9f06a601a2040ccf50102062c88e408183ca09fc6bc8cf5047e003c04083071dfd020613f819f1e82041c0408f4902fe0324bd3408199ea08fc13b873b300a) (q (ReplayFast.packedGroup 6 0x440415582ad01de18e498d830d0f1a06c49768b3f2f7903be006910101f60ab415580f903ca007c13b946f001a440407d82ad0556006404180f9200e3784186965b14864ddc25a923b052202ea04cc0fb03ca03bc04c89990e42058204cc0ef131e03ec07c809906f60e4c4cd842d1c124b9204cc0ef013203ec08896a7135264e40f282591326098c10e89a50bbe269c0448b3e8223020c07c81e5001a1cec3ac818d1fe903be4c780f913565ef408c89990742053c2c2852b0a5e003c27880ef015a02dcab78110829f03e40f28117135a053c0b4899a829f1bbc27f833b0ef6237a08cd7bd135602644c780fb01f213fc0a7811906f60e6c216899a829f5ef407c858512a614ac007835109de07fc056951118161f2208cc117119626b44d487750dde1ab40a6871f078223844cd8871068a54b204cc0fb04ee079407c84ff0232053c1bd8099134615e408b89ad02d2266c20b840b02e226ac0b588cb13521ab4279958a82d7046404c89a30af2045c4d6816b02e303e407d8119029e02644d183cf0a3e03920b5c9ab0dde079407c814f02d2266c20a841706f613fc46f899882d305240b0c2591325026607c8119029e263c07d85630386122c04c81851c1206045f997c3016d046607d80f90b0a4b944a98099001e38242958bf309e206c207dc1e5010603e4006809f01f604644ca8cc904fa0334001814f0b0a268c2b699730c2d053e2168f7f1335046607d81e501f2027c006813b04fa046450289b302c6020c0a7842d14120e4c3ac88b11fe9053e07c858525ca284400780ad09b2285c0ce852b0a5e2fcc27880b72add04660f280f9013e04ec13e81190b0a28441a8814e8233079407c809f001a04ec13e8163010610b414988cb1412045c50b8a1b0f02402426b81aa81f7079407d8119061205844f2813f061a097a0b0c25903c904660f280f9013e058409d80fb02d204640fe825104c605aa0b4c58525ca1cec50883df0eda053e26c8a168233058407d89b302c6281427f837b067a0c044268811029e04640b483df0e8205c48af8a1709b228442908c9a82e303e40b889e506b6285c26c8a110af202dc0394171849a1b941af416981f206041ab8a1709b2134426b8a11141e28342bc95fb00e5058e08381e482c303ec4ca413b820e007a07dc00d010103e60cf808501060034440800d008a54ec332986703ca003421880f91e2e098c0c582af02d103e60f280f3a60a1fcc3f78843233205c2078cbe721ea01f203fc243131100a607997c0801b003403f836f001e099433e820f005206c2050c2b101b501fe006848301f50036c08848b014201fc006837b05c61d0c0f285792a763c4c083800f01b60afc03981ff1c4a02dcc29818104660142053c23f0691028603f953b001a0dec17187430ee607ac00f857701e2232c09d80a70142213cc4c40a7827603c40f5953b001a0dec171807f003e041c3b98579014e43d4028814501f104ee07887732a7604e61ab818081e354ec006837b05c601fc0f5801f0aee041c3b9874301e22cac1b6813915962b1c3c48ac882731dcc2bc8117135a26a43ba89aa81e31dcc0068743014a447c2bc82d3014f1dcc0068743158604ea03fc07f03d61dcc006874325da045c05394eb02fa2b0c078810584b20862053c07f028a4bb43b9953b001a1d0c104811b048901fe0f580a7020a604413e8019010600343a1825902c238dc83c8217192a05f4a058fd10b3a40cc09c810700fd0586006874327c2537c2ce8a6f02fa411a082c0a704fa4b94a9d8083001a1d0c804901d2f3205f2053c0a7302209f40068743010654ec804848d08da10cc6fc85f705720064acf937f0fe61fac7f9883728ae0a8453785b9158a165c31993df06c23cb40b18132814f18e400c800d0e86029c2c297b90d0a565c0ba93e3095a09bc9c9869f0b225b7411e956e814f09f42fb82b9001a058408280a731d211b20b0c01901060034796849f05e245d471b41058032020c0068dd31fa204149bf8fba814f029c01785f72799029e31c953b0032015c05681ff05864bb40a281af066a0bc2006c22500320584116800d014e3dfc0db842d0dda1224032821314a629442f289ec845b00340db832306420826007824f09e20b5a053d101003208942c282090f8a1f3c05394eb045a0a9a104c2252202020c1048234847b0c8c262831884131614bdc8019045a502c0ca82090c0208f211ad501054e1aec11a4209af72502cab78526801b0894104800d2a764bb4c088117085a2d7c23641618af20a44275944123b64f8a006c22502fa0824a9d816125da020c801800d1e190586a9d816125da092600781b084130824a9d848b0b0a10b42988225048904ee09d911f080a100c0584245822e003c88f8191158608fe1b286ec8413122c2c2953b0032020c27f814d201237e4880820905e200542cb423d863e0d5c9c5401f8106007c7844225891615e428b8195049618941124233847a01a2117c06100ae54fc939834d00d10896a9d848b218e18c439e852303320514007824f05860cd46b1400d811e0894006800700ca121a112c579001b0214112800d2029089613e82b9270607920a9c1531bd9083604e828c84133c4c2c28f0a83bf199425281eb0357033413e81de8343096487491d10562013c059419d8f665a9a0c3c0f301f1) (ReplayFast.packedGroup 6 0x46c0c083550422022c161407780061dcc2c68a4c805b000c0068081034a008c13b877321be027c1718017012a1f0c1bd8191273a0e12011c003001a020c03d91130046009e13c827d1e2d008e06c80030ee60034889802d01aa09dc040872d0046064405681ff0582009c03b86270496122c27e81db093607441ea4077801a09dc0408023032207fc863804380920d1a013c3d103aa122cc70862703f1008e3b9800d222600b413b80570046005c010945b004e084a016c00300f609dc041874b050206948999143038e08aca9f80d6801b000c021800d0ee609045dd802d00f6020c88980a500ee1824b0d80b1017e0ec412a80dd0daa1b5c7148d6d1b8205045a540dd8006108488982410032020c0ee813f0416075c15580e515ee01243638c7a817f000c8898bbb0852396460883550002047418940b1a2260f1c156407780061dcc1208bbb014a01ec0418077078e074c67980b109160edcbb440778ee609045dd80a5003202fc0eb835501ea02b4105927f00420ce41e483b1025a01da05fc00300f6035404180e503ce099c971848b02ca187c0ca40a5848207840ed8e070f1a02b2021c043005a03543b98117183600b406a8773022e010c05280bf21ea03741cb89ff05be295206ec773017e035408b83970f221ddc52b40bf8d1e1a4c3b9800301aa003c3768191043e0c8427e80dc814b1dcc3724063808a0ab2021c7732d4e000c3b9802d01aa00340218e41228a0ef407c80630692000c31582c5052a193c14f4063800600b43b9800d008639048a283bd01f2020c0ae862b00f60594162866501aa1c2414a85ef0c2a22fc3fa93051e5e3be479884e70112018c79a40438ee603540b48a8c805b000c0068773028600b40ae80bf01f6010c8a281a50e921ae45464043817e1dcc07d80a5008603c460d80ff072e43d40be82df0f2227fa07fc11f183503c63b98057069203c4056911f02ea03fa08fc4830ee643d45338a690ef609645df40a582ba1dcc05240bf800605743b9858d022e02960b58160805b000c0a1800d0ee600b405f858d026605ac052811f1499029600187730b1a02940788a2e82d7000c8a2848a826715c400185770ad6402a08fc00301061dcc6808f7f0822031e7fb84a5035502fe020811f00ae0d2401e80ad02d602fc099805703fe0d2400c82ad054e0b1c92282b7066a01f497e80c682d7015c056817102670614156411f8006020c3b9811f02da001c680402d82860034099802502d605cc016818b033a105c812419d8006020c003801f220e165c800952f05b60aa20c5c0830cee05f420b8007200905f63b98a550eee03ec52b402d801a050c0b981330ee600b40b08c1b0dda0a84190835d24ee05f4056854905ad05f60108017164905ce00180830ee60f4c1e781730dd24574072878d0642099c06882d70a6905ce0018773026605f41e783d302d607dc54d8a8d0c5605cc0d280e522b65f041ac882f055505f600183cf07a607dc00c86d7005a1bd40d48745015e1d9c36186c106720aac0728359105d05ae3b980fb0ee603c402b80ad069207dc00c816b02ea05f40c2c32f31c105f601e817d0556068c0f44175945e447c2a4864f032905ae3b980f1007a05ac51780ff223d03c601e80f081ff015c0ff8349090603fa0b5c057015a00f4041877307a60f3c0b581750a9208dc001829f032905f6001868d0d2e1d120bac77316a218ac341416b80061ae43748c7a826705ac00187730b1a020c54d81610d721ba4465915d07a60ef419180e50f1a093c09984b882e3015c01e802b04860b0a0b5c773022d029602b834903fe02920b4c95f2b8e02c20b1c58d02c3058452b8a550ef229320b0c161153a1e4c54441618ef61e1c543415d854a01120a1c773001a052421683c903020d5c1aa8143020a043a0a1c0fb000606041aa83571656020c2c68a99059d029600187730b1a0a144af83710ca61a3c37280a4823b000c6758f2f1df2050c791400d823a003450d411d8ee6044608b80fb854606f43b3848b048e194c2aa80b0805b0a8c0de98e0801b1d44016800d142a120c505400d8eee1df43c2800c81f3063ca46821e813309f400f4095879610b2016ca1114361dfc3c38779001b285c50496af1431000e0f2802d000602540c6400381f2079404a9101005a026409b800d02221d64207811d000603ec966881f242904760f2802d012a026409b84f6812b058c07c402d813205d407c81e5023a020c006809522023ccc7bf8107010600b4791409581f20794083811d010600342c2814f22020254791414f81060594245411d81f2079404c813701060034047811119925bd4c6f411182ea026207cc09902ba03e42cb81e50222003404190052202007c08491dd0fde46643f5909d013204dc12c867503423e140bd800902ea522c08e411181f204442cb81e50066026409b800d001e053c880801f01221fcc3f58837213a05d414e8758829f079407c800d28060466022801e8223057404c40fb83ca00340c68f4081df04a41ee409981f20794006809901ea5f041ac80ef010209644f240ef8132079407c80f52f820d3c18f832506da440400680ef0556290c02480fb02224afc05d80e88223006425a923b032a5bec28d81ba81f7079407c80f503c65f02077d101001a0ab204cc09903ca041c07d80f9001a))) (q (q (ReplayFast.packedGroup 6 0x13c8d28096802b063c255400b800e444c0068003000e01ec00c808301aa3cbc79b8d6d1e6231e42c5814f001e087c77c856500163cd433a80b902aa3c8a005c07302f6036c15884e508f617c4005890b29a5002e23d88a7118214f472a84bb0b960c62003c00706f600540058017003d002e13e80150106009c8ee87ef0fe620dc4158ddb1bbe00bc003837b005a3fa412893bb2896081c0058343040a1adc423923907c60f94ac6402d80060034013808304fa005480091dd0fde46646ed8ddf000e0dec12c92cd23a2040c1a180552636165c0c1959a804f0054013800d04fa567c3f791990fe61f5c017800706f65f5412c9383259a19bc0a9917500de0f941a18053083221bc11c9750804f0034001801504fa567c3f78879000e436cb1293e10b3a531c808900d1fd64bec8074015801a006400a80650059005600c8083002a37841b340158006005401b992115ba403200ac007008600ec04d4007802a009c01f80410062001c00f8a5b0fde21e401994c700b100ce00a8027007e01040188007003e158c0198047001e296c3f9883704fa012c5b390bb0f4e165a025c00314b61fcc41b91791fd500ce001804a800f000c2b18045013a001c019804b808e403a019c0030066011c7f582510b560802003c04b000e01642bf84951fd9016600680032ffe4042025c00d203a15fc80a404789ca011a018c003001a010401f85630106009c8009009200e15fc80184e5009600c4802871931fa22ec86a96672ed6143a018c04b010601048038015004e02747f4978d033200c4128917903e620cc067820506fa0162025c00d0006020c800803f201215fc8018041200e005423f801e8083000c006803f0ac6020c00a802700964004804857f20061394030801f0212441404690050fd61fbc3f8909d110a466486a804080c30034041804b2012005433f802703320114054821701063fa41288407001e098c05689eb07025fb4095885c80970054522804b003e296c3f78879298e000c00f8a5b0fde466413e81ab27c2127c00785a527ca4b34057807303fe40347f5810324de62a416b404b804e005401f85630332012c8818003008a02747f5825106c6016613189ea8097011410b84e3008f00cc0e2839b0d79001e001800d0066158c808858d000e012c252976b11b2165a01fc03f0112122a01fc015007e29140138003001a4074041900920221294a63887d10f646c486a98fd0a16406c23682cd00b100fe01f80148083000c04190010296376c6ef821709c618e413e8409081a09647c280710012014c02a8857063623ac40b8047200603b40204047801a052c285805d0aca132c1c195310a7e048c0c440418082165a01fc48b0006020c01386810cfe00fc80690011c2e403a01fc0271c2600fc7098083200a401cc7e88bf0fea477408c403faf9a06fa00ac407004e00fc023808f00ae07fc0568349055a005416192450486015c01e810f043626240628987070d00562038027007e011c04780150296015c056817b03fe00640418e1300c240146f0815900d101860018407004e00fc023808f055a00540a583490562384caa587f3106e461401e80af00ae07fc02f898900c207c4a408df0802b000c2038027007e011c047805703fe006404183031bce4004807801500d3165c02680618006017c02b80af007a262406981a3243e07ea023c045008700646b08366807f01940068019005b12243408df90609009e006814d004e00b4cab81ea805b17d40418ff5002e02ac7834027802e000c04180c71fe9008e06880e88037006c0594021865a0c7c034401b85620204170401785c60112006c773001a09dc011808129d6009c053800d002e0084013801b0691009e3b9800d0222008c00b8021005a00340118017004209dc0139641008e105c3b9811102c205f493040278ee600340888023002e0084013802d829204e4082402780061dcc00681110046005c0b180218006020c03d8081004e09ec17140178046003413b8017010253ac117819103fe010a00dc023001a09dc3b9808129d604441b281811835005e006827700461dcc04094eb0b720444010801b002e089c0c880ad05860d94016811b19e6074c10f80ee805b1dcc8af802c80431dcc00680810222008c13b94eb027e1b9c161805704260d4c60d401b8046003413b808129d605143b9801b0586008493888cb007e09041a58075085250a40c0403f8ee60444016c0231835006e001800d04ee02043b985b30b72018419a832103ea0644015915f0452030c016807b0ee600340408111004609dca75911501060c3400d811d0cb609f44a38b30805b16e43b9832122be082c19a81110046006408d82b5223e313c30d81948047003413b802d0102022c0308335015e04fc01181f501320542011c77301160c848ae802302360034088807704ee00b488a803f151a2a6c24192c9003d02660d2801900924bf4560824a811703ac001800d010206943b98277005a02548ad80830182008c00c92fd0202022c1188248812b431c11782c28117000c00c98e1034e163203bc27d001900b601681e4808f09f413c8f04805b00b4011800d0132000c016800d0892020c01380810e1201dc17a861d032a138c02340778006003404087730046028c001800d005a11242ba841700461dcc03b8241085a) (ReplayFast.packedGroup 6 0x964007808f0cc2005c1438025004209cc57095c501961bca012c00300320124baa86f301ce0c2c04940178006023c0e49755002e4c6c379402380060004003800b27ca021400ecfef174a40da00bc003011e09f4213832106a60d5c1a58127293a0aaa00ac001000e0964005917709ee019c26a817e8027000c00080070016021480c8ba52101002e001800d0106000400c8259000e41dc7179069174a401406a858b002a29344fa813f0441001e02280070106000c0008f3b1e6603347a08569020e531c039887b02f647e40e640078006020c0228f33019a3cec07e813d1dfd0016000826304b227b2000c1e5000a004c000840f002e002c001813f036e001c04182630426008488a8325069a0d64a4e801d057a025405d8196803b000c133875901022f0cc8f860a801700040db8013000a103c003800a802f00040db8013000a103c003802518c6002e001808300c60b8c15e82a70176003c0248223015a09d401582170bfa0854c5480230c5d001e332868132ae0114003827d01e5001e0418f2302760632002c0030026020c0009677000a001c131825900161994340843113ee644402d94f9028e1fcc3f7884323320494001805b322234242528314801700140038263000206dc203802518c6002c0138016801700140038263080e0b5460182590026020c00e800b0bb228c44fc86cd188d0076003800504c659dc00e8007000a09641318001082a0dec00986090e7217244ff87ad0d6a5acc50087db0dde238423e402786120f3442e81b9038241140148050804b0b6416e89fa803b02041558c62800f015c05681ff007a0d240028013000206dc003802502b6007403e80270189007602b80ad03fe0d2409f9245003a0982003c34900320c24003802d021e04fc130402d80ae02b40ff83490436009ec29824325320b0a012c003004a015c05681ff007a0d240029677002600640418001036e101c63d8113000e614c15e82ab3255001e01e805713122cd40034025807a1a341888025017a056c02f815f01c1009618880130e6a1a3c02b80ad007a0014b3b8001036e101c16083d70556037c15e824e802f27a416f8a36801727f416f8a92800b00040db96770016001409d8013001e06440ff80ad002e4c6c12c89930426491400ed299016d005e041800f015a00140c88001061a012400981b7080e03d40c3802906ca19fc94c824f02b64e9c40183190caa19640ca80d10f8d00160098001036e0012003c05703fe001a005c013000206dc005800580ca0012003c04d000d00160018057015a07fc1a480490032020c00283410d3649149d392990219002e2038013002e59dc041801d004a002a00bc00f002d009601a8000803b000400e80812dea567a00bc30d0e722dcc0ad8016803b004c39c840705422dcc35f86812bc5004e001800d0002020c7bf967701d6004c00c801d1e6e3cfc79080e306cd0076001800d0002020c0758013003a40cc147906d03ca041c128806a803b0034001970527ca40ea009c02500023dfc009830d080e0074c5882d1006100760018027004a004c0008f7f003206dc016801d0c4e313c09a401d85420c3402480192a7e00748638156805b0a8418680490032101c10b802c804f000c01280011efe004c150830d00920064041840704ce009c0d3803101a200b6125802d2a7e055a018d8b1054200c2013c0030106099c01280011efe004c150830d080e009cc58803182520de402b802124e1009e001800100260094041826725c606540db858d004d00b6150830d16e60f541258178804b000c00980011efe020c0db8407004a056c9d3858d16e603440ca80278c3a122a009c00d000600047bf80492cee020c009802526364e9c2368081093e1a6c0138e3122ea41b2013c00d010202f40418f371e92017c2fa94b902bd004e0168027002500b60168177004e0192016c0eb00321134182802780023dfcb3b80830102096405a8003001a1fb443b80f7000600340db802f00f1005e09498b08023000c797818d1e75002e0018f2f20d2002614b8675014243a2003c05700fe0b0a000c007001600240088003010601ec0da8003001a41b406a846d0aca38dc0008fd1028200bc4df810b093e01cc0ec80e5131e232c26b89c48023000c0068083000e01ec0048e3720da002c00c813702ce0004c16814d00221facc9198df2066015c0978115015a04fc0cd401180060034041807b1fa20534c1681ad20d9002600381b5000e002c203800904b2004200ac00320de159483440118b1607bc081802f18f201c404093a48013000c2038007010601ec0058c790b16005c0bd801501aa04dc0b3931104fa1fac84e802700123f343ac9069265a0e0c02e40098006001c06a808300f631e4203858b002a002c00b817b026e059c13e93110fe646c43f5909d004e00447e4904909d250cc090838300124764016906a8023000c00380d5010601ec63c84070b160054005801702f604dc0b3827d004e00bc272801102623ef2008c003000e0354041807b18f2101c2c580150016005c0bd813702ce09f498887eb004e1fc486a87ef233200bc6678009002200b4036904e805b001c0058c79026e4c443f7919902ce09f4047867f055a285416f91d0804f000c833906f1f96056430b4017802a00bc047816f03da02b413e811d0206)) (q (ReplayFast.packedGroup 4 0x21ec43f91f9010e008cb19817b009e02b2001c00f001a15cc08381b7002e0054340925f0fca47e4b3880210046006c09b800302f61ce498980392d8a00646c38ad900090036007800d019a007c63c8016801b009404e800d0d0231e4900828c801b444c006402585c609ec04294c710ea06b488140118106004200cc0190365000e0018083047500060008a4c801b020c0069008804700040e640218002073a00ec0831e61006e0418f22802f020c0068f36802b020c6b640138106000c0668f2e801f0284001800d001e02140098f3f05c602741bd842d0009004e00780850d02004c00f92010419004e12c8001000649743f3884305c20ba413b9641002619bc79298f51e79004e000827b05c1003e006808300063cbc83682e3013a31e406d825920564004158925d24a61caa005c00104fa47743f9884301b60ac412c82e0800f000407580070016004c33780812565002e001800d000e002c042800f210609f40c9901a801f000c000800700164f94042800f30660bbc00e8081311a45d2007c0010006001c0058259001e0214017808f01221fcc3f8884323f2006c0bd8081256600542b181cb03be403200ac001000e00bc00580910fe6210c12c8085280a167427b802301020b84158800f003645dc24f8103002a000400180490cfe) (ReplayFast.packedGroup 2 0x3ca002c0068007000609640048005019a007c06a858b003a15944fa800106a6084a006c0030c12002402280cd002d002e06480070ae6041c1738022800f001400186090016004c0838010800b080c001c0070016003c006800320a20b8a001c00d001e041c2b98003298e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42229 : (runProg 6 (evenMask 217) (s42229,get4 s42229 0) p42229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s42229 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,Z7447,(R u1 Z3 1)⟩,⟨Z898,(R (R Z4798 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1596 91),Z5414,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),Z6378,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z190 u72 72),Z3661,Z7840,(R Z190 u72 72)⟩,⟨(R u21 Z1100 21),(R (R Z4883 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1983 u35 35) u40 40),Z5596,(R (R Z1983 u35 35) u40 40),(R (R Z1983 u35 35) u40 40)⟩,⟨(R u104 Z2899 104),Z6746,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4002 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1328 u10 10),Z5097,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2339,Z5852,Z2339,Z2339⟩,⟨(R u121 Z3144 121),Z6930,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z733,Z4614,Z733,Z733⟩,⟨Z1503,Z5228,Z1503,Z1503⟩,⟨(R u104 Z2470 104),Z6098,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3271,Z7125,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3473,Z7516,(R u65 Z25 65)⟩,⟨Z925,(R (R Z4815 u8 8) u72 72),Z925,Z925⟩,⟨Z1644,Z5447,Z1644,Z1644⟩,⟨Z2784,Z6530,Z2784,Z2784⟩⟩,⟨⟨Z300,Z3747,Z300,Z300⟩,⟨Z1139,Z4909,Z1139,Z1139⟩,⟨(R u44 Z2118 44),(R Z5713 u36 36),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2940 121),Z6790,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4146,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1380 91),Z5130,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,Z5956,Z2368,Z2368⟩,⟨Z3182,Z6958,Z3182,Z3182⟩⟩,⟨⟨Z764,(R (R Z4743 u8 8) u72 72),Z764,Z764⟩,⟨Z1519,Z5325,Z1519,Z1519⟩,⟨Z2547,Z6147,Z2547,Z2547⟩,⟨Z3290,Z7171,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,Z7560,(R u65 Z65 65)⟩,⟨(R u91 Z971 91),(R (R Z4845 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1752,Z5474,Z1752,Z1752⟩,⟨Z2823,Z6665,Z2823,Z2823⟩⟩,⟨⟨(R u65 Z443 65),Z3820,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1193,Z5026,Z1193,Z1193⟩,⟨(R u99 Z2211 99),(R Z5770 u36 36),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2977 121),Z6842,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z680,Z4286,Z680,Z680⟩,⟨(R u27 Z1399 27),Z5162,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2406,Z6012,Z2406,Z2406⟩,⟨Z3203,Z7028,Z3203,Z3203⟩⟩,⟨⟨Z789,(R (R Z4762 u8 8) u72 72),Z789,Z789⟩,⟨Z1537,Z5364,Z1537,Z1537⟩,⟨(R Z2589 u116 116),Z6256,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3309,Z7348,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,Z7730,(R u65 Z126 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u104 (R u99 Z1851 99) 104),Z5507,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R Z2857 u103 103),Z6717,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u74 Z506 74),Z3879,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5077,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5803,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z6886,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z706,Z4422,Z706,Z706⟩,⟨Z1447,Z5190,Z1447,Z1447⟩,⟨(R Z2434 u103 103),Z6044,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3247,Z7071,Z3247,Z3247⟩⟩,⟨⟨Z819,(R (R Z4782 u8 8) u72 72),Z819,Z819⟩,⟨Z1553,Z5388,Z1553,Z1553⟩,⟨(R u52 Z2660 52),Z6312,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3352,Z7395,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3446,Z7452,(R u1 Z9 1)⟩,⟨Z907,(R (R Z4802 u8 8) u72 72),Z907,Z907⟩,⟨(R u24 Z1608 24),Z5420,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2753,Z6398,Z2753,Z2753⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3668,Z7847,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1104 21),(R (R Z4888 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5656,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2925 57),Z6768,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4022 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u74 Z1345 74),Z5101,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2348,Z5863,Z2348,Z2348⟩,⟨Z3158,Z6936,Z3158,Z3158⟩⟩,⟨⟨Z745,Z4722,Z745,Z745⟩,⟨Z1507,(R Z5273 u36 36),Z1507,Z1507⟩,⟨Z2477,Z6110,Z2477,Z2477⟩,⟨Z3275,Z7132,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,Z7521,(R u65 Z31 65)⟩,⟨Z930,(R (R Z4823 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1654 u88 88),Z5453,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2792,Z6548,Z2792,Z2792⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3754,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4952,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2142 u10 10),Z5736,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u121 Z2944 121),Z6796,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z647,Z4162,Z647,Z647⟩,⟨(R u91 Z1384 91),Z5135,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2377 u102 102),Z5968,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3188,Z6989,Z3188,Z3188⟩⟩,⟨⟨Z770,(R (R Z4748 u8 8) u72 72),Z770,Z770⟩,⟨Z1524,Z5333,Z1524,Z1524⟩,⟨(R u52 Z2555 52),Z6160,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3294,Z7297,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3564,Z7691,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z980 91),(R (R Z4850 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1762 u97 97),Z5484,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2832,Z6672,Z2832,Z2832⟩⟩,⟨⟨(R u74 Z489 74),Z3825,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5039,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2226 44),(R Z5775 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2981 121),Z6847,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z687,Z4322,Z687,Z687⟩,⟨(R u27 Z1403 27),Z5174,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2412,Z6021,Z2412,Z2412⟩,⟨Z3207,Z7035,Z3207,Z3207⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4767 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1541,Z5370,Z1541,Z1541⟩,⟨(R Z2593 u116 116),Z6274,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3313,Z7356,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7756,Z141⟩,⟨(R u21 Z1044 21),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1880 37),(R Z5545 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2861,Z6726,Z2861,Z2861⟩⟩,⟨⟨(R u74 Z510 74),Z3883,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5082,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u37 Z2291 37),Z5812,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3101 u108 108),Z6895,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z710 74),Z4498,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1470,(R Z5198 u36 36),Z1470,Z1470⟩,⟨Z2439,Z6060,Z2439,Z2439⟩,⟨Z3258,Z7079,Z3258,Z3258⟩⟩,⟨⟨Z826,(R (R Z4786 u8 8) u72 72),Z826,Z826⟩,⟨(R u27 Z1560 27),Z5397,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6330,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3359,Z7401,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,Z7478,(R u1 Z16 1)⟩,⟨Z913,(R (R Z4806 u8 8) u72 72),Z913,Z913⟩,⟨(R u24 Z1621 24),Z5428,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2774 u38 38),Z6512,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3725,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1108 24),(R (R Z4896 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2093 121),(R Z5663 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),Z6776,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4038 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1352 74),Z5111,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2354 u38 38),Z5870,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3172,Z6944,Z3172,Z3172⟩⟩,⟨⟨Z753,(R (R Z4734 u8 8) u72 72),Z753,Z753⟩,⟨Z1511,Z5307,Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z6125,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3279,Z7158,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,Z7529,(R u1 Z38 1)⟩,⟨Z934,(R (R Z4827 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1658 u88 88),Z5461,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R Z2802 u102 102),Z6561,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3763,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1148,Z4959,Z1148,Z1148⟩,⟨Z2160,Z5748,Z2160,Z2160⟩,⟨(R u57 Z2950 57),Z6804,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z668,Z4182,Z668,Z668⟩,⟨(R u91 Z1389 91),Z5145,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,Z5986,Z2382,Z2382⟩,⟨Z3195,Z6996,Z3195,Z3195⟩⟩,⟨⟨Z774,(R (R Z4752 u8 8) u72 72),Z774,Z774⟩,⟨Z1528,Z5338,Z1528,Z1528⟩,⟨Z2573,Z6165,Z2573,Z2573⟩,⟨Z3300,Z7305,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z7696,(R u1 Z89 1)⟩,⟨(R u24 Z1001 24),(R (R Z4855 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u99 Z1801 99),Z5491,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2839,Z6686,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z497 74),Z3854,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u24 Z1205 24),(R Z5063 u36 36),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u44 Z2233 44),(R Z5783 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6873,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4358,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1424 91),Z5179,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2420,Z6026,Z2420,Z2420⟩,⟨Z3211,Z7057,Z3211,Z3211⟩⟩,⟨⟨Z804,(R (R Z4772 u8 8) u72 72),Z804,Z804⟩,⟨Z1545,(R Z5377 u36 36),Z1545,Z1545⟩,⟨(R Z2642 u116 116),Z6289,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3317,Z7361,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3619,Z7761,(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4871 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5555,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u24 Z2868 24),Z6732,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u91 Z541 91),Z3891,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5086,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2311 101),Z5832,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),Z6900,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4542,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1494 u85 85),Z5208,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2447 44),Z6080,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3263,Z7085,Z3263,Z3263⟩⟩,⟨⟨Z830,(R (R Z4790 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1570 27),Z5402,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2703 37),Z6340,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3376,Z7409,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,Z7486,(R u65 Z20 65)⟩,⟨Z920,(R (R Z4811 u8 8) u72 72),Z920,Z920⟩,⟨Z1629,Z5439,Z1629,Z1629⟩,⟨(R Z2779 u38 38),Z6522,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z294 u72 72),Z3742,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1112,(R (R Z4901 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u121 Z2106 121),Z5677,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),Z6782,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,⟨(R u27 Z1369 27),Z5125,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2359,Z5890,Z2359,Z2359⟩,⟨Z3178,Z6953,Z3178,Z3178⟩⟩,⟨⟨Z759,(R (R Z4738 u8 8) u72 72),Z759,Z759⟩,⟨Z1515,Z5320,Z1515,Z1515⟩,⟨(R u121 Z2532 121),Z6131,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3283,Z7164,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,Z7555,(R u1 Z45 1)⟩,⟨(R u27 Z954 27),(R (R Z4836 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5469 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2806,Z6654,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3813,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4995,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z2164 u108 108),(R Z5757 u36 36),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2973 121),Z6834,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z673,Z4258,Z673,Z673⟩,⟨(R u91 Z1393 91),(R Z5153 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,Z5992,Z2401,Z2401⟩,⟨Z3199,Z7022,Z3199,Z3199⟩⟩,⟨⟨Z780,(R (R (R Z4758 u8 8) u36 36) u72 72),Z780,Z780⟩,⟨Z1533,Z5359,Z1533,Z1533⟩,⟨Z2585,Z6236,Z2585,Z2585⟩,⟨Z3304,Z7318,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7722,(R u65 Z116 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z5503,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2850,Z6706,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z501 74),Z3873,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u24 Z1212 24),Z5072,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2242 44),Z5789,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6881,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4382 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1428 91),Z5184,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2429 u103 103),Z6032,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3234,Z7065,Z3234,Z3234⟩⟩,⟨⟨Z810,(R (R Z4776 u8 8) u72 72),Z810,Z810⟩,⟨Z1549,Z5383,Z1549,Z1549⟩,⟨(R u52 Z2652 52),Z6305,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3327,Z7387,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z181,Z3635,Z7768,Z181⟩,⟨(R u24 (R u21 Z1096 21) 24),(R (R Z4875 u8 8) u72 72),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z5584,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,⟨(R u52 (R u24 Z2877 24) 52),Z6738,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3990 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5090,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),Z5848,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),Z6922,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z721,(R Z4574 u36 36),Z721,Z721⟩,⟨(R Z1499 u85 85),Z5215,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u104 Z2463 104),Z6092,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3267,Z7094,Z3267,Z3267⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4794 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1586 91),Z5408,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6348,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3384,Z7439,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,Z7448,(R u1 Z5 1)⟩,⟨Z901,(R (R Z4799 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1597 91),Z5415,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2738 101),Z6390,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z191,Z3663,Z7841,Z191⟩,⟨(R u21 Z1101 21),(R (R Z4885 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u104 Z2054 104),Z5601,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6747,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z565,(R (R Z4006 u8 8) u72 72),Z565,Z565⟩,⟨Z1329,Z5098,Z1329,Z1329⟩,⟨Z2341,Z5853,Z2341,Z2341⟩,⟨(R u121 Z3149 121),Z6931,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z739,Z4662,Z739,Z739⟩,⟨Z1504,Z5247,Z1504,Z1504⟩,⟨Z2471,Z6105,Z2471,Z2471⟩,⟨Z3272,Z7126,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3475,Z7517,(R u65 Z26 65)⟩,⟨Z926,(R (R (R Z4816 u8 8) u36 36) u72 72),Z926,Z926⟩,⟨Z1648,Z5450,Z1648,Z1648⟩,⟨Z2786,Z6531,Z2786,Z2786⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3749,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1140,Z4943,Z1140,Z1140⟩,⟨(R u44 Z2119 44),(R Z5714 u36 36),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2941 121),Z6791,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4150 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1381 91),Z5131,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,Z5958,Z2371,Z2371⟩,⟨Z3183,Z6982,Z3183,Z3183⟩⟩,⟨⟨Z765,(R (R Z4744 u8 8) u72 72),Z765,Z765⟩,⟨Z1520,Z5326,Z1520,Z1520⟩,⟨(R u52 Z2552 52),Z6148,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3291,Z7172,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3550,Z7564,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z973 91),(R (R Z4846 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1759 u97 97) u102 102),Z5478,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2829,Z6666,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z450 65),Z3822,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1194,Z5029,Z1194,Z1194⟩,⟨(R u99 Z2214 99),(R Z5771 u36 36),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2978 121),Z6843,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z681,Z4298,Z681,Z681⟩,⟨(R u27 Z1400 27),Z5165,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2407,Z6018,Z2407,Z2407⟩,⟨Z3204,Z7029,Z3204,Z3204⟩⟩,⟨⟨Z793,(R (R Z4764 u8 8) u72 72),Z793,Z793⟩,⟨Z1538,Z5365,Z1538,Z1538⟩,⟨(R Z2590 u116 116),Z6269,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3310,Z7350,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3602,Z7731,(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R (R Z4864 u8 8) u36 36) u72 72),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u104 Z1857 104),Z5508,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2858 u103 103),Z6720,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u74 Z507 74),Z3880,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u24 Z1223 24),(R Z5078 u36 36),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2276,Z5805,Z2276,Z2276⟩,⟨(R u52 (R u44 Z3072 44) 52),Z6887,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨Z707,Z4470,Z707,Z707⟩,⟨(R u21 Z1455 21),Z5191,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2435,Z6046,Z2435,Z2435⟩,⟨Z3251,Z7072,Z3251,Z3251⟩⟩,⟨⟨Z822,(R (R Z4783 u8 8) u72 72),Z822,Z822⟩,⟨(R u27 Z1554 27),Z5389,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2662 52),Z6325,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3353,Z7396,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3447,Z7474,(R u1 Z10 1)⟩,⟨Z908,(R (R (R Z4803 u8 8) u36 36) u72 72),Z908,Z908⟩,⟨(R u24 Z1614 24),(R Z5421 u36 36),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2764,Z6494,Z2764,Z2764⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3670,Z7848,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1105 21),(R (R Z4890 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5659,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2929 57),Z6769,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4023 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u74 Z1347 74),Z5103,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2350 u38 38),Z5864,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3160,Z6940,Z3160,Z3160⟩⟩,⟨⟨Z749,Z4726,Z749,Z749⟩,⟨Z1508,(R Z5274 u36 36),Z1508,Z1508⟩,⟨(R u104 Z2481 104),Z6112,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3276,Z7134,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3495,Z7525,(R (R u65 Z34 65) u97 97)⟩,⟨Z931,(R (R Z4824 u8 8) u72 72),Z931,Z931⟩,⟨Z1655,(R Z5454 u36 36),Z1655,Z1655⟩,⟨Z2794,Z6550,Z2794,Z2794⟩⟩,⟨⟨Z343,Z3755,Z343,Z343⟩,⟨(R (R Z1144 u85 85) u88 88),Z4954,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2148,Z5737,Z2148,Z2148⟩,⟨(R u121 Z2945 121),Z6800,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z648,Z4170,Z648,Z648⟩,⟨(R u91 Z1385 91),Z5136,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2379 u102 102),Z5970,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3192,Z6990,Z3192,Z3192⟩⟩,⟨⟨Z771,(R (R Z4749 u8 8) u72 72),Z771,Z771⟩,⟨Z1525,Z5334,Z1525,Z1525⟩,⟨(R u52 Z2557 52),Z6161,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3295,Z7301,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3566,Z7692,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z982 91),(R (R Z4851 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1763 u97 97) u102 102),Z5485,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2833,Z6678,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z491 74),Z3833,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5040,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2227 44),(R Z5776 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2982 121),Z6869,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z691,Z4326,Z691,Z691⟩,⟨(R u91 Z1421 91),Z5175,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,Z6022,Z2414,Z2414⟩,⟨Z3208,Z7036,Z3208,Z3208⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4768 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1542,Z5372,Z1542,Z1542⟩,⟨Z2594,Z6276,Z2594,Z2594⟩,⟨Z3314,Z7357,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3614,Z7757,(R Z162 u8 8)⟩,⟨(R u21 Z1046 21),(R (R Z4868 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1882 37),(R Z5546 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u24 Z2863 24),Z6728,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u74 Z511 74),Z3886,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5083,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u101 Z2304 101),Z5814,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3102 u108 108) u116 116),Z6896,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z711,Z4502,Z711,Z711⟩,⟨Z1476,Z5199,Z1476,Z1476⟩,⟨(R u44 Z2441 44),Z6062,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3259,Z7080,Z3259,Z3259⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4787 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1564 27),Z5399,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6332,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3372,Z7405,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3458,Z7480,(R u1 Z17 1)⟩,⟨Z914,(R (R Z4807 u8 8) u72 72),Z914,Z914⟩,⟨Z1622,Z5429,Z1622,Z1622⟩,⟨(R Z2776 u38 38),Z6513,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3726,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1109 24),(R (R Z4898 u8 8) u72 72),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u121 Z2096 121),(R Z5670 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),Z6777,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4042 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u74 Z1353 74),Z5112,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2355 u38 38),Z5871,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3173,Z6945,Z3173,Z3173⟩⟩,⟨⟨Z754,(R (R Z4735 u8 8) u72 72),Z754,Z754⟩,⟨Z1512,Z5315,Z1512,Z1512⟩,⟨(R u121 Z2519 121),Z6126,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3280,Z7160,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z7530,(R u1 Z39 1)⟩,⟨Z935,(R (R Z4829 u8 8) u72 72),Z935,Z935⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5462,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2803 u102 102),Z6562,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z352 u103 103),Z3799,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4960,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u74 Z2161 74),Z5749,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2952 57),Z6805,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z669,Z4194,Z669,Z669⟩,⟨(R u91 Z1390 91),Z5146,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,Z5989,Z2388,Z2388⟩,⟨Z3196,Z6998,Z3196,Z3196⟩⟩,⟨⟨Z775,(R (R Z4753 u8 8) u72 72),Z775,Z775⟩,⟨Z1529,Z5339,Z1529,Z1529⟩,⟨Z2574,Z6166,Z2574,Z2574⟩,⟨Z3301,Z7306,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,Z7718,(R u1 Z90 1)⟩,⟨(R u52 (R u24 Z1002 24) 52),(R (R Z4856 u8 8) u72 72),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u99 Z1811 99),Z5493,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2841,Z6688,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z498 74),Z3861,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u24 Z1206 24),Z5065,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2235 44),(R Z5784 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6875,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z699,Z4362,Z699,Z699⟩,⟨(R u91 Z1425 91),Z5180,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2421,Z6027,Z2421,Z2421⟩,⟨Z3219,Z7058,Z3219,Z3219⟩⟩,⟨⟨Z806,(R (R Z4773 u8 8) u72 72),Z806,Z806⟩,⟨Z1546,(R Z5378 u36 36),Z1546,Z1546⟩,⟨(R u52 Z2648 52),Z6292,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3321,Z7383,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3620,Z7762,(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4872 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1901 101),Z5568,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2870 52),Z6733,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3978 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5087,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2313 101),Z5837,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),Z6917,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4546,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1495 u85 85),(R Z5212 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2448 44),Z6082,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3264,Z7089,Z3264,Z3264⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4791 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1580 91),Z5403,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2706 37),Z6341,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3378,Z7410,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z7487,(R u65 Z21 65)⟩,⟨Z921,(R (R Z4812 u8 8) u72 72),Z921,Z921⟩,⟨Z1635,Z5441,Z1635,Z1635⟩,⟨Z2780,Z6524,Z2780,Z2780⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3743,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1114,(R (R Z4902 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u121 Z2109 121),Z5691,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2937 121),Z6783,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z621,Z4134,Z621,Z621⟩,⟨(R u27 Z1377 27),Z5127,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2361,Z5910,Z2361,Z2361⟩,⟨Z3179,Z6954,Z3179,Z3179⟩⟩,⟨⟨Z760,(R (R Z4740 u8 8) u72 72),Z760,Z760⟩,⟨Z1516,Z5321,Z1516,Z1516⟩,⟨(R Z2537 u97 97),Z6132,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3284,Z7165,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,Z7556,(R u65 Z62 65)⟩,⟨(R u91 Z964 91),(R (R Z4838 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5470 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2811,Z6656,Z2811,Z2811⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3814,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u24 Z1154 24),(R Z5019 u36 36),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2170,(R Z5758 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2974 121),Z6836,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z674,Z4266,Z674,Z674⟩,⟨(R u27 Z1395 27),(R Z5154 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2403,Z6006,Z2403,Z2403⟩,⟨Z3200,Z7024,Z3200,Z3200⟩⟩,⟨⟨Z781,(R (R Z4759 u8 8) u72 72),Z781,Z781⟩,⟨Z1534,Z5361,Z1534,Z1534⟩,⟨Z2586,Z6237,Z2586,Z2586⟩,⟨Z3305,Z7319,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7724,(R u65 Z117 65)⟩,⟨Z1018,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1018,Z1018⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z5504,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R Z2853 u103 103),Z6713,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u74 Z502 74),Z3874,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u24 Z1214 24),Z5073,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5793,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6882,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4406,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1429 91),Z5185,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2430 u103 103),Z6038,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3239,Z7066,Z3239,Z3239⟩⟩,⟨⟨Z813,(R (R Z4777 u8 8) u72 72),Z813,Z813⟩,⟨Z1550,Z5385,Z1550,Z1550⟩,⟨(R u52 Z2654 52),Z6309,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3339,Z7389,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3637,Z7834,Z187⟩,⟨(R u24 (R u21 Z1097 21) 24),(R (R Z4876 u8 8) u72 72),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u37 Z1972 37),Z5586,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2887,Z6742,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3994 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5091,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),Z5849,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),Z6926,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z724,(R Z4578 u36 36),Z724,Z724⟩,⟨Z1500,Z5218,Z1500,Z1500⟩,⟨Z2464,Z6093,Z2464,Z2464⟩,⟨Z3268,Z7118,Z3268,Z3268⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4795 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1590 91),Z5409,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6357,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3385,Z7441,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,Z7450,(R u1 Z6 1)⟩,⟨Z904,(R (R Z4800 u8 8) u72 72),Z904,Z904⟩,⟨(R u91 Z1598 91),Z5416,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2740 101),Z6393,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z192 u72 72),Z3665,Z7842,(R Z192 u72 72)⟩,⟨(R u21 Z1102 21),(R (R Z4886 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5606,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u57 Z2915 57),Z6764,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1330 u10 10),Z5099,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨(R u121 Z3150 121),Z6932,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z742,Z4710,Z742,Z742⟩,⟨Z1505,Z5251,Z1505,Z1505⟩,⟨(R u104 Z2475 104),Z6106,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3273,Z7127,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,Z7519,(R u65 Z28 65)⟩,⟨Z927,(R (R Z4819 u8 8) u72 72),Z927,Z927⟩,⟨Z1651,Z5451,Z1651,Z1651⟩,⟨Z2788,Z6532,Z2788,Z2788⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3750,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1141,Z4945,Z1141,Z1141⟩,⟨(R u44 Z2128 44),Z5734,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2942 121),Z6792,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4154,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1382 91),Z5133,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,Z5960,Z2374,Z2374⟩,⟨Z3184,Z6986,Z3184,Z3184⟩⟩,⟨⟨Z766,(R (R Z4745 u8 8) u72 72),Z766,Z766⟩,⟨Z1521,(R Z5330 u36 36),Z1521,Z1521⟩,⟨(R u52 Z2553 52),Z6150,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3292,Z7293,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,Z7565,(R u65 Z67 65)⟩,⟨(R u91 Z977 91),(R (R Z4847 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1760 u97 97) u102 102),Z5480,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2830,Z6667,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z486 74),Z3823,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5033,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),(R Z5772 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2979 121),Z6845,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z685,Z4299,Z685,Z685⟩,⟨(R u27 Z1401 27),Z5171,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2409,Z6019,Z2409,Z2409⟩,⟨Z3205,Z7030,Z3205,Z3205⟩⟩,⟨⟨Z796,(R (R Z4765 u8 8) u72 72),Z796,Z796⟩,⟨Z1539,Z5366,Z1539,Z1539⟩,⟨(R Z2591 u116 116),Z6272,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3311,Z7351,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3603,Z7732,(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u37 Z1878 37),Z5538,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2859,Z6721,Z2859,Z2859⟩⟩,⟨⟨(R u74 Z508 74),Z3881,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5079,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u37 Z2278 37),Z5807,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3099 u108 108) u116 116),Z6890,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4474 u36 36),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u21 Z1456 21),Z5192,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u44 Z2436 44),Z6048,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3252,Z7076,Z3252,Z3252⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4784 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),Z5390,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2665 52),Z6326,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3355,Z7397,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3449,Z7476,(R u1 Z11 1)⟩,⟨Z910,(R (R Z4804 u8 8) u72 72),Z910,Z910⟩,⟨(R u24 Z1617 24),Z5424,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2768,Z6509,Z2768,Z2768⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3680,Z7852,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1106 24),(R (R Z4891 u8 8) u72 72),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5660,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2930 121),Z6773,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4026 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u74 Z1350 74),Z5104,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2351 u38 38),Z5866,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3166,Z6941,Z3166,Z3166⟩⟩,⟨⟨Z751,Z4730,Z751,Z751⟩,⟨Z1509,Z5279,Z1509,Z1509⟩,⟨(R Z2484 u108 108),Z6113,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3277,Z7135,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7526,Z35⟩,⟨Z932,(R (R Z4825 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1656 u88 88),Z5456,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2797,Z6558,Z2797,Z2797⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3756,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4955,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u74 Z2150 74),Z5739,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2947 57),Z6801,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z665,Z4174,Z665,Z665⟩,⟨(R u91 Z1387 91),Z5137,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2380 u102 102),Z5972,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3193,Z6991,Z3193,Z3193⟩⟩,⟨⟨Z772,(R (R Z4750 u8 8) u72 72),Z772,Z772⟩,⟨Z1526,Z5336,Z1526,Z1526⟩,⟨Z2558,Z6162,Z2558,Z2558⟩,⟨Z3296,Z7302,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z7694,(R u65 Z71 65)⟩,⟨Z989,(R (R Z4852 u8 8) u72 72),Z989,Z989⟩,⟨(R u99 Z1799 99),Z5487,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2834,Z6680,Z2834,Z2834⟩⟩,⟨⟨(R u74 Z495 74),Z3835,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1199 u88 88),Z5051,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2229 44),(R Z5779 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6871,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4330 u36 36),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u91 Z1422 91),Z5176,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,Z6024,Z2415,Z2415⟩,⟨Z3209,Z7053,Z3209,Z3209⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4769 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1543,(R Z5375 u36 36),Z1543,Z1543⟩,⟨(R u99 Z2632 99),Z6282,(R u99 Z2632 99),(R u99 Z2632 99)⟩,⟨Z3315,Z7359,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3615,Z7758,(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4869 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1883 37),(R Z5547 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u52 Z2864 52),Z6729,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3887,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1254,Z5084,Z1254,Z1254⟩,⟨(R u101 Z2307 101),Z5819,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3103 u108 108) u116 116),Z6898,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z712,Z4506,Z712,Z712⟩,⟨Z1477,Z5201,Z1477,Z1477⟩,⟨(R u44 Z2442 44),Z6064,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3260,Z7081,Z3260,Z3260⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4788 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1565 27),Z5400,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6337,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3373,Z7406,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3462,Z7481,(R (R u1 Z18 1) u5 5)⟩,⟨Z916,(R (R Z4809 u8 8) u72 72),Z916,Z916⟩,⟨(R u24 Z1623 24),Z5431,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2777 u38 38),Z6514,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3727,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1110 24),(R (R Z4899 u8 8) u72 72),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2100 121),Z5674,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),Z6778,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z608,(R (R Z4046 u8 8) u72 72),Z608,Z608⟩,⟨Z1355,Z5115,Z1355,Z1355⟩,⟨Z2356,Z5872,Z2356,Z2356⟩,⟨Z3174,Z6948,Z3174,Z3174⟩⟩,⟨⟨Z755,(R (R Z4736 u8 8) u72 72),Z755,Z755⟩,⟨Z1513,(R Z5317 u36 36),Z1513,Z1513⟩,⟨(R u121 Z2525 121),Z6129,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3281,Z7161,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,Z7552,(R u1 Z41 1)⟩,⟨Z936,(R (R Z4831 u8 8) u72 72),Z936,Z936⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5463,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2804 u102 102),Z6566,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4963,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u74 Z2162 74),Z5750,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2953 57),Z6829,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z670,(R Z4214 u36 36),Z670,Z670⟩,⟨(R u91 Z1391 91),Z5147,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,Z5990,Z2389,Z2389⟩,⟨Z3197,Z6999,Z3197,Z3197⟩⟩,⟨⟨Z776,(R (R Z4754 u8 8) u72 72),Z776,Z776⟩,⟨Z1530,Z5348,Z1530,Z1530⟩,⟨Z2577,Z6233,Z2577,Z2577⟩,⟨Z3302,Z7310,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z7720,(R u1 Z91 1)⟩,⟨(R u52 Z1005 52),(R (R Z4857 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z5498,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2845,Z6701,Z2845,Z2845⟩⟩,⟨⟨(R u74 Z499 74),Z3866,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u24 Z1208 24),Z5066,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u44 Z2236 44),(R Z5785 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6876,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z700,Z4366,Z700,Z700⟩,⟨(R u91 Z1426 91),Z5181,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2424,Z6028,Z2424,Z2424⟩,⟨Z3232,Z7062,Z3232,Z3232⟩⟩,⟨⟨Z807,(R (R (R Z4774 u8 8) u36 36) u72 72),Z807,Z807⟩,⟨Z1547,(R Z5379 u36 36),Z1547,Z1547⟩,⟨(R u52 Z2649 52),Z6294,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3322,Z7385,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z175,Z3632,Z7766,Z175⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4873 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1902 101),Z5569,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u52 (R u24 Z2872 24) 52),Z6734,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3982 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5088,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2316 101),Z5841,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),Z6918,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4550,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1496,Z5213,Z1496,Z1496⟩,⟨Z2451,Z6084,Z2451,Z2451⟩,⟨Z3265,Z7092,Z3265,Z3265⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4792 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),Z5404,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6345,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3380,Z7434,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,Z7488,(R u65 Z22 65)⟩,⟨Z922,(R (R Z4813 u8 8) u72 72),Z922,Z922⟩,⟨Z1636,Z5443,Z1636,Z1636⟩,⟨Z2781,Z6525,Z2781,Z2781⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3745,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1115,(R (R Z4903 u8 8) u72 72),Z1115,Z1115⟩,⟨(R Z2112 u97 97),Z5705,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2938 121),Z6787,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4138,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1378 91),(R Z5128 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2365,Z5946,Z2365,Z2365⟩,⟨Z3180,Z6956,Z3180,Z3180⟩⟩,⟨⟨Z761,(R (R (R Z4741 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨Z1517,Z5323,Z1517,Z1517⟩,⟨Z2541,Z6145,Z2541,Z2541⟩,⟨Z3288,Z7166,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3546,Z7558,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z967 91),(R (R Z4840 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5472 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2815,Z6662,Z2815,Z2815⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3816,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u24 Z1158 24),Z5021,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2171 44),(R Z5765 u36 36),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2975 121),Z6837,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z675,Z4270,Z675,Z675⟩,⟨(R u27 Z1397 27),(R Z5155 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,Z6008,Z2404,Z2404⟩,⟨Z3201,Z7025,Z3201,Z3201⟩⟩,⟨⟨Z783,(R (R Z4760 u8 8) u72 72),Z783,Z783⟩,⟨Z1535,Z5362,Z1535,Z1535⟩,⟨Z2587,Z6249,Z2587,Z2587⟩,⟨Z3306,Z7343,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3593,Z7725,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1029,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1029,Z1029⟩,⟨(R u104 (R u99 Z1845 99) 104),Z5505,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R Z2855 u103 103),Z6715,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u74 Z503 74),Z3875,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u24 Z1216 24),Z5074,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5796,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3052,Z6883,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z704 74),Z4410,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1430 91),Z5187,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2432 u103 103),Z6040,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3245,Z7067,Z3245,Z3245⟩⟩,⟨⟨Z815,(R (R Z4780 u8 8) u72 72),Z815,Z815⟩,⟨Z1551,Z5386,Z1551,Z1551⟩,⟨(R u52 Z2656 52),Z6310,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3341,Z7390,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3639,Z7835,(R Z188 u72 72)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R (R Z4880 u8 8) u72 72),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u37 Z1973 37),Z5587,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u104 Z2888 104),Z6743,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3995 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5092 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2325,Z5850,Z2325,Z2325⟩,⟨(R u121 Z3142 121),Z6927,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z726,Z4606,Z726,Z726⟩,⟨Z1501,Z5219,Z1501,Z1501⟩,⟨Z2465,Z6094,Z2465,Z2465⟩,⟨Z3269,Z7122,Z3269,Z3269⟩⟩,⟨⟨Z883,(R (R Z4796 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1591 91),Z5412,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2729 101),Z6362,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3386,Z7442,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3445,Z7451,(R u1 Z7 1)⟩,⟨Z906,(R (R Z4801 u8 8) u72 72),Z906,Z906⟩,⟨Z1606,Z5417,Z1606,Z1606⟩,⟨(R Z2748 u85 85),Z6394,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z193 u72 72),Z3666,Z7846,(R Z193 u72 72)⟩,⟨(R u21 Z1103 21),(R (R Z4887 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5636,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2918 57),Z6765,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4014 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1331 u10 10),Z5100,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨Z3155,Z6935,Z3155,Z3155⟩⟩,⟨⟨Z744,Z4714,Z744,Z744⟩,⟨Z1506,(R Z5258 u36 36),Z1506,Z1506⟩,⟨(R u104 Z2476 104),Z6109,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3274,Z7131,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z7520,(R u65 Z29 65)⟩,⟨Z929,(R (R Z4822 u8 8) u72 72),Z929,Z929⟩,⟨(R Z1653 u88 88),Z5452,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2790,Z6546,Z2790,Z2790⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3752,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4949,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2129 44),Z5735,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2943 121),Z6795,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z645,Z4158,Z645,Z645⟩,⟨(R u91 Z1383 91),Z5134,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2376 u102 102),Z5966,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3186,Z6987,Z3186,Z3186⟩⟩,⟨⟨Z768,(R (R Z4747 u8 8) u72 72),Z768,Z768⟩,⟨Z1522,Z5331,Z1522,Z1522⟩,⟨(R u52 Z2554 52),Z6158,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3293,Z7296,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,Z7566,(R u65 Z68 65)⟩,⟨(R u91 Z979 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1761 u97 97) u102 102),Z5481,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2831,Z6668,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z488 74),Z3824,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5038,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2224 44),(R Z5774 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2980 121),Z6846,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z686,Z4314,Z686,Z686⟩,⟨(R u27 Z1402 27),Z5172,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2411,Z6020,Z2411,Z2411⟩,⟨Z3206,Z7034,Z3206,Z3206⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4766 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1540,Z5369,Z1540,Z1540⟩,⟨Z2592,Z6273,Z2592,Z2592⟩,⟨Z3312,Z7352,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3604,Z7754,(R u99 (R u65 Z130 65) 99)⟩,⟨(R (R Z1041 u88 88) u116 116),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u37 Z1879 37),Z5539,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2860 52),Z6725,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u74 Z509 74),Z3882,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5081,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u37 Z2285 37),Z5811,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3100 u116 116),Z6891,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z709 74),Z4478,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u21 Z1467 21),Z5193,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2438,Z6058,Z2438,Z2438⟩,⟨Z3257,Z7077,Z3257,Z3257⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4785 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1559 27),Z5394,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6328,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3357,Z7400,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3454,Z7477,(R u1 Z15 1)⟩,⟨Z911,(R (R Z4805 u8 8) u72 72),Z911,Z911⟩,⟨(R u24 Z1620 24),Z5427,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2771,Z6510,Z2771,Z2771⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R u24 Z1107 24),(R (R Z4895 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u57 Z2067 57),Z5661,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),Z6774,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4034 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1351,Z5108,Z1351,Z1351⟩,⟨(R Z2353 u38 38),Z5869,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3168,Z6943,Z3168,Z3168⟩⟩,⟨⟨Z752,(R (R Z4733 u8 8) u72 72),Z752,Z752⟩,⟨Z1510,Z5282,Z1510,Z1510⟩,⟨Z2488,Z6114,Z2488,Z2488⟩,⟨Z3278,Z7136,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7528,(R u1 Z36 1)⟩,⟨Z933,(R (R Z4826 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1657 u88 88),Z5460,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2800 u102 102),Z6560,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3757,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1147 u88 88),Z4957,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u74 Z2152 74),Z5747,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2949 57),Z6803,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z666,Z4178,Z666,Z666⟩,⟨(R u91 Z1388 91),Z5144,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2381 u102 102),Z5974,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3194,Z6995,Z3194,Z3194⟩⟩,⟨⟨Z773,(R (R Z4751 u8 8) u72 72),Z773,Z773⟩,⟨Z1527,Z5337,Z1527,Z1527⟩,⟨Z2560,Z6164,Z2560,Z2560⟩,⟨Z3297,Z7304,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z88,Z3570,Z7695,Z88⟩,⟨(R u52 (R u24 Z996 24) 52),(R (R Z4853 u8 8) u72 72),(R u52 (R u24 Z996 24) 52),(R u52 (R u24 Z996 24) 52)⟩,⟨(R u99 Z1800 99),Z5490,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2836,Z6681,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z496 74),Z3837,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u24 Z1202 24),Z5061,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2230 44),(R Z5780 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6872,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4354,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1423 91),Z5177,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,Z6025,Z2418,Z2418⟩,⟨Z3210,Z7054,Z3210,Z3210⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4770 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1544,(R Z5376 u36 36),Z1544,Z1544⟩,⟨(R u99 Z2639 99),Z6285,(R u99 Z2639 99),(R u99 Z2639 99)⟩,⟨Z3316,Z7360,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3616,Z7760,(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4870 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1885 37),(R Z5548 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 (R u24 Z2866 24) 52),Z6730,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3888,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5085,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),Z5820,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),Z6899,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z713,Z4538,Z713,Z713⟩,⟨Z1483,Z5202,Z1483,Z1483⟩,⟨Z2445,Z6078,Z2445,Z2445⟩,⟨Z3262,Z7084,Z3262,Z3262⟩⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1566 27),Z5401,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2700,Z6338,Z2700,Z2700⟩,⟨Z3375,Z7408,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z7482,(R u65 Z19 65)⟩,⟨Z918,(R (R Z4810 u8 8) u72 72),Z918,Z918⟩,⟨(R u24 Z1626 24),Z5432,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R Z2778 u38 38),Z6516,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3729,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u24 Z1111 24),(R (R Z4900 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u121 Z2102 121),Z5675,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),Z6779,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4126,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1367 27),Z5116,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2358,Z5882,Z2358,Z2358⟩,⟨Z3175,Z6949,Z3175,Z3175⟩⟩,⟨⟨Z758,(R (R Z4737 u8 8) u72 72),Z758,Z758⟩,⟨Z1514,Z5318,Z1514,Z1514⟩,⟨(R u121 Z2529 121),Z6130,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3282,Z7162,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z7554,(R u1 Z42 1)⟩,⟨(R u27 Z941 27),(R (R Z4834 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,(R Z5465 u36 36),Z1712,Z1712⟩,⟨(R Z2805 u102 102),Z6568,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z417 1),Z3811,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4991,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u74 Z2163 74),Z5751,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2955 57),Z6833,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z671,Z4254,Z671,Z671⟩,⟨(R u91 Z1392 91),(R Z5152 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2392,Z5991,Z2392,Z2392⟩,⟨Z3198,Z7000,Z3198,Z3198⟩⟩,⟨⟨Z777,(R (R Z4757 u8 8) u72 72),Z777,Z777⟩,⟨Z1531,Z5354,Z1531,Z1531⟩,⟨Z2584,Z6234,Z2584,Z2584⟩,⟨Z3303,Z7317,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,Z7721,(R u65 Z115 65)⟩,⟨(R u52 (R u24 Z1007 24) 52),(R (R Z4858 u8 8) u72 72),(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z5500,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨Z2847,Z6704,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z500 74),Z3868,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u24 Z1210 24),Z5067,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 Z2239 44),(R Z5786 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6877,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z701,Z4378,Z701,Z701⟩,⟨(R u91 Z1427 91),Z5183,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z6030,Z2427,Z2427⟩,⟨Z3233,Z7063,Z3233,Z3233⟩⟩,⟨⟨Z809,(R (R Z4775 u8 8) u72 72),Z809,Z809⟩,⟨Z1548,Z5382,Z1548,Z1548⟩,⟨(R u52 Z2651 52),Z6296,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3326,Z7386,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z176,Z3633,Z7767,Z176⟩,⟨Z1095,(R (R Z4874 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1903 101),Z5581,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u24 Z2874 24),Z6737,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3986 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5089,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2317 101),Z5847,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),Z6921,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z717,(R Z4562 u36 36),Z717,Z717⟩,⟨(R Z1498 u85 85),Z5214,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2454 44),Z6090,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3266,Z7093,Z3266,Z3266⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4793 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z5405,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6346,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3382,Z7438,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3472,Z7512,(R u65 Z24 65)⟩,⟨Z924,(R (R Z4814 u8 8) u72 72),Z924,Z924⟩,⟨Z1642,Z5445,Z1642,Z1642⟩,⟨Z2783,Z6529,Z2783,Z2783⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3746,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1138,Z4906,Z1138,Z1138⟩,⟨Z2117,(R Z5710 u36 36),Z2117,Z2117⟩,⟨(R u121 Z2939 121),Z6788,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4142,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1379 91),Z5129,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,Z5954,Z2367,Z2367⟩,⟨Z3181,Z6957,Z3181,Z3181⟩⟩,⟨⟨Z763,(R (R Z4742 u8 8) u72 72),Z763,Z763⟩,⟨Z1518,Z5324,Z1518,Z1518⟩,⟨(R u52 Z2542 52),Z6146,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3289,Z7170,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7559,(R u65 Z64 65)⟩,⟨(R u91 Z970 91),(R (R Z4842 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1737 u38 38),Z5473,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2817,Z6664,Z2817,Z2817⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3817,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 Z1164 21),Z5022,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u99 Z2207 99),(R Z5768 u36 36),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2976 121),Z6838,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z679,(R Z4274 u36 36),Z679,Z679⟩,⟨(R u27 Z1398 27),Z5159,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2405,Z6010,Z2405,Z2405⟩,⟨Z3202,Z7026,Z3202,Z3202⟩⟩,⟨⟨Z787,(R (R Z4761 u8 8) u72 72),Z787,Z787⟩,⟨Z1536,(R Z5363 u36 36),Z1536,Z1536⟩,⟨(R Z2588 u116 116),Z6252,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3308,Z7347,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,Z7726,(R u65 Z125 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u99 Z1848 99),Z5506,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2856 u103 103),Z6716,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u74 Z504 74),Z3876,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u24 Z1219 24),Z5076,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5799,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z6885,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨Z705,Z4414,Z705,Z705⟩,⟨Z1446,Z5189,Z1446,Z1446⟩,⟨(R Z2433 u103 103),Z6042,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3246,Z7068,Z3246,Z3246⟩⟩,⟨⟨Z816,(R (R Z4781 u8 8) u72 72),Z816,Z816⟩,⟨Z1552,Z5387,Z1552,Z1552⟩,⟨(R u52 Z2658 52),Z6311,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3351,Z7391,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3641,Z7836,(R Z189 u72 72)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R (R Z4882 u8 8) u72 72),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u37 Z1974 37),Z5591,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u104 Z2893 104),Z6745,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3998 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,Z5095,Z1307,Z1307⟩,⟨Z2329,Z5851,Z2329,Z2329⟩,⟨(R u121 Z3143 121),Z6929,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z728,Z4610,Z728,Z728⟩,⟨Z1502,Z5221,Z1502,Z1502⟩,⟨(R u104 Z2469 104),Z6096,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3270,Z7123,Z3270,Z3270⟩⟩,⟨⟨Z896,(R (R Z4797 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1592 91),Z5413,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),Z6377,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3388,Z7443,Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42229 ok42229)
