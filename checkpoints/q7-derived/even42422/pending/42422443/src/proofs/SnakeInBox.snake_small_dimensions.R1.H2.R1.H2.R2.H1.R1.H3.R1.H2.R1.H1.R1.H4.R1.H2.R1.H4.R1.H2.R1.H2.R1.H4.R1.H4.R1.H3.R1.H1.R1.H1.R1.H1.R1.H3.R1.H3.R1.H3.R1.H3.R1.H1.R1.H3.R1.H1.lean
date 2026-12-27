import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (node (lf 15839109260) (lf 6641602571436743295004) (lf 15839109260) (lf 15839109260)) (node (lf 14832804037) (lf 1112497969947000858) (lf 14832804037) (lf 14832804037)) (node (lf 9372026984762365821102) (lf 108861986488346) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9961593097067773902854) (lf 123158389784600) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825541145) (lf 900825489194090526) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976408625308) (lf 129754385449040) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153058410315284712) (lf 990882084149395492) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043492070650799079562) (lf 1135014320024813612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 7896161321232462676012) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 1071933684510490636) (lf 134706081079493) (lf 134706081079493)) (node (lf 9445881521099734106302) (lf 14764703824) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414894044227608610) (lf 16107962435) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1695949) (lf 139653010751614) (lf 1695949) (lf 1695949)) (node (lf 1925227) (lf 120955809267726) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 8117459212916736180292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 130854635823246) (lf 1080959578549895196) (lf 130854635823246) (lf 130854635823246)) (node (lf 1108007568553853078) (lf 16577511494) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056437) (lf 882790193923850266) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 7084324435803647606824) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612375) (lf 8190993956846249820172) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980598971) (lf 8191246171619522560036) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361549) (lf 131954483036212) (lf 10537361549) (lf 10537361549)) (node (lf 140750441922744) (lf 123158725509166) (lf 140750441922744) (lf 140750441922744)) (node (lf 108203214755541699262988326) (lf 8117459182130410602508) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969569) (lf 130857722298476) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1026919682362613922) (lf 139654084452478) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15906480325) (lf 131956429455444) (lf 15906480325) (lf 15906480325)) (node (lf 68726792429613) (lf 990869989521588238) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375413) (lf 8707863109667572662340) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 1466515) (lf 1026930676673052700) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 135804450734128) (lf 14832853147) (lf 14832853147)) (node (lf 8121131061) (lf 8781541976481743814682) (lf 8121131061) (lf 8121131061))) (node (node (lf 116560313417880) (lf 131954482855966) (lf 116560313417880) (lf 116560313417880)) (node (lf 35738221977629) (lf 1144024267790204968) (lf 35738221977629) (lf 35738221977629)) (node (lf 6913040483) (lf 8781343810401557757964) (lf 6913040483) (lf 6913040483)) (node (lf 114852675792889672658419772) (lf 13288128560) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572064459407374) (lf 1035935129564659776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940565910645915652) (lf 1135030263882940474) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500755045) (lf 9445723834631716569100) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171700928) (lf 1062958370958917680) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8486285992611741450374) (lf 6862963498122637312024) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731087) (lf 1117024664285020260) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590573) (lf 8781541969884674048014) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277117) (lf 8707863110767084290118) (lf 3277117) (lf 3277117)))) (node (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 1564851) (lf 1144037461124431900) (lf 1564851) (lf 1564851)) (node (lf 139103322218715) (lf 1071964475467087940) (lf 139103322218715) (lf 139103322218715)) (node (lf 16443416757) (lf 8781695098869074690074) (lf 16443416757) (lf 16443416757))) (node (node (lf 204823) (lf 878297596391964716) (lf 204823) (lf 204823)) (node (lf 8523358271) (lf 9297969755648862617644) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304280612) (lf 107761535320076) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 2089087) (lf 17180917820) (lf 2089087) (lf 2089087))) (node (node (lf 4362313753) (lf 123159530987604) (lf 4362313753) (lf 4362313753)) (node (lf 8486466157489772093634) (lf 1117015865776078912) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803301) (lf 8781343811501069385742) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162383) (lf 891820483057057852) (lf 3162383) (lf 3162383))) (node (node (lf 1044936279962468516) (lf 1080981568514342936) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698586323) (lf 135799081926668) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538449985582) (lf 8781695092272004923406) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3162443) (lf 1153049056546455632) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 26941189316623) (lf 7822194192156302082076) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 999889283538378788) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 127553684439066) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13892837519) (lf 1116999920173121560) (lf 13892837519) (lf 13892837519)) (node (lf 12953526453) (lf 1080969474288910366) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 140746079264848) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410315186360) (lf 882795691481989156) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286173) (lf 963877534318641198) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 1008923975818592300) (lf 4362592305) (lf 4362592305)) (node (lf 9003074085041039229124) (lf 1044912086343712780) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023841401) (lf 15972810832) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 95119098552483) (lf 139653010710654) (lf 95119098552483) (lf 95119098552483)) (node (lf 1679499) (lf 1144039663100477540) (lf 1679499) (lf 1679499)) (node (lf 7449960547) (lf 130851414065166) (lf 7449960547) (lf 7449960547)) (node (lf 3424553) (lf 8781541999571487998020) (lf 3424553) (lf 3424553)))) (node (node (node (lf 873787397950750854) (lf 3244397) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 35737416622121) (lf 900822190524940316) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885273) (lf 2023504) (lf 8120885273) (lf 8120885273)) (node (lf 2056439) (lf 1062934181703024666) (lf 2056439) (lf 2056439))) (node (node (lf 12147990675) (lf 1035935127148740636) (lf 12147990675) (lf 12147990675)) (node (lf 137451504287898) (lf 1008901985317273640) (lf 137451504287898) (lf 137451504287898)) (node (lf 9371954918371161194702) (lf 9445372553860781031436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846250171) (lf 999889283538616356) (lf 16846250171) (lf 16846250171))) (node (node (lf 120956816408716) (lf 109964250529850) (lf 120956816408716) (lf 120956816408716)) (node (lf 1597507) (lf 1008908583192444980) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 8781541968785162420236) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358772929) (lf 129749620326448) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3154452519) (lf 5829873772398985314328) (lf 3154452519) (lf 3154452519)) (node (lf 15906480269) (lf 1117015867252473942) (lf 15906480269) (lf 15906480269)) (node (lf 13429788191944845590572) (lf 7305793436785970806798) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522869) (lf 990900775847329862) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950966136882) (lf 1135017067730141212) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569883) (lf 107756703416371) (lf 14698569883) (lf 14698569883)) (node (lf 7852564565) (lf 1044919782925271066) (lf 7852564565) (lf 7852564565))) (node (node (lf 5838725143) (lf 878300894658461736) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311901) (lf 131956429094952) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772475619) (lf 738667308729532428) (lf 15772475619) (lf 15772475619)) (node (lf 141304224768221) (lf 15570108464) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218076303) (lf 1144021520621748288) (lf 122606218076303) (lf 122606218076303)) (node (lf 1026932878649893058) (lf 123158725656640) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1621353597059760168) (lf 9445732841830971326476) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 9482761497348356702400) (lf 127550328799280) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 57728186064937) (lf 1008900884731887640) (lf 57728186064937) (lf 57728186064937)) (node (lf 16040845519) (lf 1144050660901109880) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007368016167084) (lf 1044913185855504398) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440961) (lf 9445777909713082318918) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171595) (lf 3277185) (lf 1171595) (lf 1171595)) (node (lf 1564823) (lf 9371972895929856196636) (lf 1564823) (lf 1564823)) (node (lf 123709890928845) (lf 1112510067527876678) (lf 123709890928845) (lf 123709890928845)) (node (lf 974951) (lf 107763145932836) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 878307491996762156) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 1008911881190506540) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132963) (lf 122055186694156) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457138711704186634747966) (lf 122058944790596) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 158333969612824) (lf 1117009268907638868) (lf 158333969612824) (lf 158333969612824)) (node (lf 8486466157489704943750) (lf 1080990367291850816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 7231862345302922264590) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326223) (lf 1071964470836232252) (lf 3326223) (lf 3326223))) (node (node (lf 59926672416805) (lf 6420178592157042720796) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 12013649934) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090799) (lf 738675005310926874) (lf 132507192090799) (lf 132507192090799)) (node (lf 3244369) (lf 8707863122861712195676) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548871) (lf 3457381) (lf 548871) (lf 548871)) (node (lf 11142112670088899641358) (lf 1080958479038251036) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 52232641470535) (lf 491571) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507124990184) (lf 882790193923751962) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1204243) (lf 756690508633669660) (lf 1204243) (lf 1204243)) (node (lf 12953526441) (lf 1117002669354844190) (lf 12953526441) (lf 12953526441)) (node (lf 12913288357382309134366) (lf 5682236762817187397644) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 8389615675) (lf 1071946878650122276) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025421) (lf 1116999921649516590) (lf 33537051025421) (lf 33537051025421)) (node (lf 70922862567473) (lf 1117015864433901612) (lf 70922862567473) (lf 70922862567473)) (node (lf 9003074083391570215076) (lf 882782498147827724) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1729453183866994808) (lf 129757136912476) (lf 1729453183866994808) (lf 1729453183866994808))) (node (node (lf 125905692565667) (lf 1135032463510175844) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695883) (lf 136355549610104) (lf 1695883) (lf 1695883)) (node (lf 15906726115) (lf 78070694674446) (lf 15906726115) (lf 15906726115)) (node (lf 3440943) (lf 1044942872669454404) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (node (lf 1369129474381430824) (lf 1080966175619760156) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 189124053745688) (lf 14899142750) (lf 189124053745688) (lf 189124053745688)) (node (lf 2056403) (lf 8117450182627737239578) (lf 2056403) (lf 2056403))) (node (node (lf 14295474329) (lf 1116999920441557020) (lf 14295474329) (lf 14295474329)) (node (lf 68723839311931) (lf 7896071247040891846696) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918370892693662) (lf 693631312455745548) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889607277) (lf 8707854084876131860516) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 4228112411) (lf 1135009370007896122) (lf 4228112411) (lf 4228112411)) (node (lf 1630403) (lf 1144024268595511348) (lf 1630403) (lf 1630403)) (node (lf 131407143526567) (lf 1044912086343876620) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224686305) (lf 999906875724562480) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11745435815) (lf 7822131139562495524888) (lf 11745435815) (lf 11745435815)) (node (lf 6376005711) (lf 1135032465456332900) (lf 6376005711) (lf 6376005711)) (node (lf 139104127639725) (lf 8560172033800502018062) (lf 139104127639725) (lf 139104127639725)) (node (lf 3473719) (lf 1071965570347958342) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384583) (lf 3219847) (lf 1384583) (lf 1384583)) (node (lf 1098979476296319140) (lf 9150539909450900865052) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51133398294557) (lf 1112497972765573188) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114405) (lf 8191345245313766752282) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429659287) (lf 963877533915988008) (lf 14429659287) (lf 14429659287)) (node (lf 68723570745373) (lf 1080990365681238056) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930162520133) (lf 8117306059743079727116) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304224653533) (lf 13153894460) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 855771350710796430) (lf 125357748936804) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504854511682) (lf 1008922877649125440) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608659657) (lf 84671925010446) (lf 128108608659657) (lf 128108608659657)) (node (lf 3547567) (lf 1062970465587003440) (lf 3547567) (lf 3547567))) (node (node (lf 10920940896786848227364) (lf 9150395792063801491480) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 22549241934) (lf 12013633548) (lf 22549241934) (lf 22549241934)) (node (lf 9298240007367613317292) (lf 8560280120191559106574) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3195205) (lf 1062970465587003472) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1206988890263601156) (lf 878287699444989976) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2023575) (lf 1144046257217454108) (lf 2023575) (lf 2023575)) (node (lf 123709890863261) (lf 1153030368271532102) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023655) (lf 122056797306916) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957989897477251082) (lf 963877534184423468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 140746884644876) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358985919) (lf 140750642741316) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15235063971) (lf 1026938375871692886) (lf 15235063971) (lf 15235063971)) (node (lf 15638012101) (lf 123159531028564) (lf 15638012101) (lf 15638012101)) (node (lf 132506789159081) (lf 8191093037137563779086) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391773) (lf 1071965570347876412) (lf 3391773) (lf 3391773))) (node (node (lf 33538124849165) (lf 8412426952121298173980) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995625029) (lf 1112497969141694478) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203907735727) (lf 8117306067439661121562) (lf 140203907735727) (lf 140203907735727)) (node (lf 3227993) (lf 8781713149551467921500) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 7084333436405832597532) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976533143) (lf 13153894451) (lf 122609976533143) (lf 122609976533143)) (node (lf 958563) (lf 999883785980215322) (lf 958563) (lf 958563))) (node (node (lf 1269907) (lf 878304192388087836) (lf 1269907) (lf 1269907)) (node (lf 16711622809) (lf 1135030262003892254) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 639588116927201292) (lf 123710025162911) (lf 123710025162911)) (node (lf 8255266875) (lf 8707745998485074772004) (lf 8255266875) (lf 8255266875))) (node (node (lf 6241361933) (lf 109964250480692) (lf 6241361933) (lf 6241361933)) (node (lf 8657575985) (lf 9150611975841031946284) (lf 8657575985) (lf 8657575985)) (node (lf 61029942616135) (lf 8707745985290935238668) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002361) (lf 129757271130206) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229469349) (lf 1135033563021803622) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794187) (lf 1144052857240010876) (lf 1794187) (lf 1794187)) (node (lf 1126030764565946594) (lf 1062927584633159694) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3211569) (lf 8191345268403510935620) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (node (lf 417811) (lf 1080969474154692636) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 107764152565808) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 8781532969282489057306) (lf 2007157) (lf 2007157))) (node (node (lf 116558702772370) (lf 878307491057238046) (lf 116558702772370) (lf 116558702772370)) (node (lf 33539064438813) (lf 1026930677478359080) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101313244) (lf 8117261023746805940236) (lf 15101313244) (lf 15101313244)) (node (lf 70926889361469) (lf 9445732855025110859812) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6375596047) (lf 954870336271843392) (lf 6375596047) (lf 6375596047)) (node (lf 55531042021381) (lf 1008911882130030650) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076843046387410583718) (lf 8191345237617185357836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956250817) (lf 108857020432432) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15503515811) (lf 7822176175558769311768) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 1135043460572610680) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091597) (lf 8117459183229922230286) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391803) (lf 8707854103567829532742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646745) (lf 3539325) (lf 1646745) (lf 1646745)) (node (lf 1564857) (lf 1026943870812586012) (lf 1564857) (lf 1564857)) (node (lf 1567320846287716380) (lf 999906881429028932) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980549845) (lf 8560289133987883630618) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429708439) (lf 131954482937896) (lf 14429708439) (lf 14429708439)) (node (lf 1564735) (lf 1008901985585709100) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 8781388846397831544844) (lf 57731139018789) (lf 57731139018789)) (node (lf 1153060609606975708) (lf 14898937916) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 999903581552427150) (lf 136352865214584) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 127007486189767) (lf 9150548936441364922432) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404841) (lf 7305604285601620901902) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244301) (lf 1071978764487606320) (lf 3244301) (lf 3244301))) (node (node (lf 12416524453) (lf 123158725328920) (lf 12416524453) (lf 12416524453)) (node (lf 2752593) (lf 135799081762828) (lf 2752593) (lf 2752593)) (node (lf 69826438324271) (lf 8707863079980758712334) (lf 69826438324271) (lf 69826438324271)) (node (lf 3342661) (lf 1062971565098647632) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13758734477) (lf 878307490654584856) (lf 13758734477) (lf 13758734477)) (node (lf 8120639541) (lf 7084324430306089467934) (lf 8120639541) (lf 8120639541)) (node (lf 8265136760400524181660) (lf 120954265763920) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 113643749955258445950943288) (lf 90163980402724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 120407194837147) (lf 131952939196460) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 1035937877001551916) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 990868890009862156) (lf 130307766132901) (lf 130307766132901)) (node (lf 140204578824383) (lf 127556637229126) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 29140078370853) (lf 1135024766928781398) (lf 29140078370853) (lf 29140078370853)) (node (lf 876623) (lf 1144031966519083094) (lf 876623) (lf 876623)) (node (lf 8855486620552901755048) (lf 9529950222) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277089) (lf 1071977664975962172) (lf 3277089) (lf 3277089))) (node (node (lf 130303739076749) (lf 900812294920142876) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785989) (lf 1112519959374577678) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773255855) (lf 9445471640749164757018) (lf 140203773255855) (lf 140203773255855)) (node (lf 3277149) (lf 8781713156148537688168) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 90117) (lf 3244383) (lf 90117) (lf 90117)) (node (lf 129753983254668) (lf 6862963500321660567580) (lf 129753983254668) (lf 129753983254668)) (node (lf 16443482325) (lf 16577232932) (lf 16443482325) (lf 16443482325)) (node (lf 9372026984762097385646) (lf 10335420442) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9961593105863866925062) (lf 1026927927625547800) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8120639529) (lf 7822284265248361283614) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 129750358917200) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360888) (lf 999889283538354212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618172539944263818) (lf 1144021519279570988) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9371810785588751483038) (lf 1008922876306948140) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134706081079461) (lf 882782497342455820) (lf 134706081079461) (lf 134706081079461)) (node (lf 9445881521099733975230) (lf 14898937936) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274378863047984037892) (lf 16107962563) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679555) (lf 1035953272043389028) (lf 1679555) (lf 1679555)) (node (lf 7449976939) (lf 122055320911886) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 8191246189211708604484) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3539307) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 6862999529118679597084) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 655411) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 891797393312808986) (lf 2007267) (lf 2007267))) (node (node (lf 10537345171) (lf 963877533110681628) (lf 10537345171) (lf 10537345171)) (node (lf 104466155454618) (lf 1008900885805629480) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245099679) (lf 8559928838321111941132) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816747) (lf 8707755005684329529380) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832345243) (lf 1116999922052169780) (lf 14832345243) (lf 14832345243)) (node (lf 17181450430) (lf 1144024268192858158) (lf 17181450430) (lf 17181450430)) (node (lf 108203214782563297027211302) (lf 8191246158425383026700) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304358969537) (lf 140753327095916) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1026919682631049378) (lf 1135043458626453624) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758931085) (lf 1117015867118256212) (lf 13758931085) (lf 13758931085)) (node (lf 1639378441399517284) (lf 1044913185855340558) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3391797) (lf 8781650085962545086532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 1482805) (lf 1035937875927810076) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 135805256138800) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 9445624763136495632410) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 1116999920575774750) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 7896161319033439420456) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504023779) (lf 9445426597056309575692) (lf 15504023779) (lf 15504023779)) (node (lf 114852675792889672658288700) (lf 655408) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421577519247) (lf 131954483134528) (lf 87421577519247) (lf 87421577519247)) (node (lf 125907840344261) (lf 1080989267377553466) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498665) (lf 8560289126291302236172) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171569856) (lf 1071965570347876400) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1384489) (lf 7084324427007554584600) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 1135039062794535012) (lf 14966972615) (lf 14966972615)) (node (lf 130307497500845) (lf 9445624756539425865742) (lf 130307497500845) (lf 130307497500845)) (node (lf 3309885) (lf 8781650087062056714310) (lf 3309885) (lf 3309885)))) (node (node (node (lf 122891) (lf 3473791) (lf 122891) (lf 122891)) (node (lf 1466535) (lf 1080989265364287516) (lf 1466535) (lf 1466535)) (node (lf 123709890977949) (lf 1112519962998456388) (lf 123709890977949) (lf 123709890977949)) (node (lf 9298276040562678857908) (lf 8781713113267584204826) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 466969) (lf 878300894926897196) (lf 466969) (lf 466969)) (node (lf 4228341807) (lf 7084387488397454164012) (lf 4228341807) (lf 4228341807)) (node (lf 107598382910851810972958756) (lf 108861046964236) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023726687) (lf 108864805060676) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1297071879068287000) (lf 1026937276360065108) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 7896134315035445444742) (lf 1135030264285593664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 90169483231246) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211535) (lf 990899676335603772) (lf 3211535) (lf 3211535))) (node (node (lf 1417261) (lf 131956428963864) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1044933529236733964) (lf 14295916691) (lf 14295916691)) (node (lf 13503584176538181550126) (lf 8781713106670514438158) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3195211) (lf 1071986461069115472) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 34637904994319) (lf 7895981168451274506268) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151175) (lf 999889285216452644) (lf 5839151175) (lf 5839151175)) (node (lf 141303419363561) (lf 129752707727386) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7600842271574514024582) (lf 1135014318682636312) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622761) (lf 9150449838557864919070) (lf 12416622761) (lf 12416622761)) (node (lf 12913288357382577635406) (lf 1112516666074136668) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 2056315) (lf 891802890870947876) (lf 2056315) (lf 2056315))) (node (node (lf 1946378253) (lf 1026927929101942830) (lf 1946378253) (lf 1946378253)) (node (lf 35738222010417) (lf 1080981569856520236) (lf 35738222010417) (lf 35738222010417)) (node (lf 9003074085041039229092) (lf 1062926485121630220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023841345) (lf 17180917840) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517145063587) (lf 1035953271707844708) (lf 99517145063587) (lf 99517145063587)) (node (lf 1695939) (lf 131956832010342) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 140747018862606) (lf 8255299691) (lf 8255299691)) (node (lf 3457321) (lf 9445624786226239815748) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3260781) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605737) (lf 7822257242551085383708) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120868889) (lf 14764703795) (lf 8120868889) (lf 8120868889)) (node (lf 2023651) (lf 1071941381091983386) (lf 2023651) (lf 2023651))) (node (node (lf 14295474323) (lf 131951865454620) (lf 14295474323) (lf 14295474323)) (node (lf 35738222026805) (lf 1080962877890134056) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 6051225687487578062860) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16846119099) (lf 1062939679261327396) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 1035935129162006586) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 9297996781644673400884) (lf 565315) (lf 565315)) (node (lf 131407277777063) (lf 9445624755439914237964) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751857) (lf 891820483057057840) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 6912548903) (lf 6346382606463792283672) (lf 6912548903) (lf 6912548903)) (node (lf 1062970472097415308) (lf 1080990368768245846) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1639378441399468076) (lf 882783597659455502) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3359031) (lf 999907975236288582) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (node (lf 11363716797751741530148) (lf 1144024266984898588) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846119067) (lf 107760126033980) (lf 16846119067) (lf 16846119067)) (node (lf 7852564533) (lf 1062934181703188506) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893331) (lf 878307491728326696) (lf 10268893331) (lf 10268893331)) (node (lf 33538661785629) (lf 1135030262674980904) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504007331) (lf 7231862344203410636812) (lf 15504007331) (lf 15504007331)) (node (lf 139105067180253) (lf 15838576688) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365592731) (lf 116561655914580) (lf 122608365592731) (lf 122608365592731)) (node (lf 1026937276696404162) (lf 131954818678848) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1621361843598295080) (lf 8707908114877520871436) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3162371) (lf 129749620490288) (lf 3162371) (lf 3162371))) (node (node (lf 89464347826477860678582308) (lf 1080958478769815576) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14966972559) (lf 1144052859924365436) (lf 14966972559) (lf 14966972559)) (node (lf 8855504637150434525356) (lf 1062927584633421838) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3522881) (lf 9445804931310846591046) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1269899) (lf 3309953) (lf 1269899) (lf 1269899)) (node (lf 2023615) (lf 1080990364875931676) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 1112511167039520838) (lf 139103322218709) (lf 139103322218709)) (node (lf 974935) (lf 108862657576996) (lf 974935) (lf 974935))) (node (node (lf 32437673631771) (lf 109962706640940) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 8486367059599694495788) (lf 8523341871) (lf 8523341871)) (node (lf 128108474425541) (lf 127552744914956) (lf 128108474425541) (lf 128108474425541)) (node (lf 115457138711704186634616894) (lf 127556503011396) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 158333969596440) (lf 1135023667417153620) (lf 158333969596440) (lf 158333969596440)) (node (lf 128106595147973) (lf 1117024661869101120) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 7305649321597894688782) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391763) (lf 990900775847247932) (lf 3391763) (lf 3391763))) (node (node (lf 33538393350157) (lf 900806797361922076) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043744303020015894674) (lf 9530433550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735783) (lf 7231862351899992031258) (lf 140203907735783) (lf 140203907735783)) (node (lf 3260753) (lf 8781650099156684619868) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 11142328850567662002214) (lf 9150359765465805717532) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 122609976631495) (lf 1466428) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753663541484) (lf 891797393312710682) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1812127763) (lf 774704907143184412) (lf 1812127763) (lf 1812127763)) (node (lf 12953526425) (lf 1135017067864358942) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 6051171644292049518604) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523833451) (lf 882795692287361060) (lf 8523833451) (lf 8523833451))) (node (node (lf 51129237069837) (lf 1135014320159031342) (lf 51129237069837) (lf 51129237069837)) (node (lf 8657575997) (lf 1135030262943416364) (lf 8657575997) (lf 8657575997)) (node (lf 9003074085041038983332) (lf 8117450174931155845132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1729453183866994752) (lf 130856648556636) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 125906229436579) (lf 1144039662764933220) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794243) (lf 138554572865660) (lf 1794243) (lf 1794243)) (node (lf 16846266603) (lf 990869989521489934) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 1062957271447371844) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 1369129474381414440) (lf 900825489059872796) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1794139) (lf 15570108467) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 8191237158922709663770) (lf 1859795) (lf 1859795))) (node (node (lf 14295670937) (lf 1134992877333479452) (lf 14295670937) (lf 14295670937)) (node (lf 33539064504365) (lf 1008911880922071080) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371950412022486253726) (lf 7231817308207136849932) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68727732019261) (lf 8781641061171104284708) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6375596059) (lf 1135014320964337722) (lf 6375596059) (lf 6375596059)) (node (lf 1728707) (lf 1135030263480287284) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 1062926485121794060) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686273) (lf 1044942872669356080) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 11342766215) (lf 7895918115857467949080) (lf 11342766215) (lf 11342766215)) (node (lf 7449747535) (lf 136355549806712) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091621) (lf 8707745986390446866446) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522871) (lf 1153030364848586822) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11342651527) (lf 3375485) (lf 11342651527) (lf 11342651527)) (node (lf 466983) (lf 9298113862040845713436) (lf 466983) (lf 466983)) (node (lf 68725718556701) (lf 107764152664132) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114389) (lf 8560280126788628873242) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546515) (lf 123158389915688) (lf 10671546515) (lf 10671546515)) (node (lf 95507501207548606221221916) (lf 1117024660258488360) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 55531981545509) (lf 8191093036038052151308) (lf 55531981545509) (lf 55531981545509)) (node (lf 139104664527069) (lf 13288128572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999886538786652302) (lf 126457260564582) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027664488512300269574) (lf 1080980471687053376) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608659625) (lf 693632411162066958) (lf 128108608659625) (lf 128108608659625)) (node (lf 3383707) (lf 1071977664975962160) (lf 3383707) (lf 3383707))) (node (node (lf 11342766245) (lf 7896071238244798824472) (lf 11342766245) (lf 11342766245)) (node (lf 22549241934) (lf 9396215820) (lf 22549241934) (lf 22549241934)) (node (lf 1957999) (lf 8707854072781503954958) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 1071977664975962192) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1206988891270258698) (lf 878294296514854936) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9076653869361316282518) (lf 9298275991627431346204) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218653) (lf 1153057307581481030) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023639) (lf 127554355527716) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957988797898440714) (lf 123156845395979) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 125909316706469) (lf 882782497342357516) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304358887647) (lf 13288210502) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1017911383462019235) (lf 1035945575126450262) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127556839325892) (lf 131955624050772) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835670185) (lf 8707601871202370748430) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490079) (lf 999920069864292412) (lf 3490079) (lf 3490079))) (node (node (lf 59927477723173) (lf 1080950782456741916) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241820741) (lf 135799216144398) (lf 6241820741) (lf 6241820741)) (node (lf 132507191861423) (lf 8191093043734633545754) (lf 132507191861423) (lf 132507191861423)) (node (lf 3178845) (lf 8707908159957497610334) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (node (lf 104465350049934) (lf 900815593455075356) (lf 104465350049934) (lf 104465350049934)) (node (lf 1108007568553951430) (lf 13154803780) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007715) (lf 1044919782925008922) (lf 1007715) (lf 1007715))) (node (node (lf 1728659) (lf 878307490923020316) (lf 1728659) (lf 1728659)) (node (lf 1531963) (lf 1117024659587399710) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 7231763265011608305676) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114833147) (lf 8781532974780047196196) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241624093) (lf 123158390014004) (lf 6241624093) (lf 6241624093)) (node (lf 96718788228421268288241712) (lf 1117024660526923820) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273252903) (lf 8781532961585907662860) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002353) (lf 130856782774366) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 125906229502117) (lf 1144040762276560998) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925259) (lf 1008923978502946900) (lf 1925259) (lf 1925259)) (node (lf 1941613) (lf 1071934784022118414) (lf 1941613) (lf 1941613)) (node (lf 3260721) (lf 8560280149878373056580) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (node (lf 1482931) (lf 9150449837458353291292) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 135802839924784) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 891797393983979546) (lf 8389599349) (lf 8389599349))) (node (node (lf 954862087519273106) (lf 109964250300446) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 68723570860077) (lf 1035937876733116456) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752589668572) (lf 8191048000041778364428) (lf 140752589668572) (lf 140752589668572)) (node (lf 68727329366077) (lf 8781713118765142343716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6375858207) (lf 963877535526600768) (lf 6375858207) (lf 6375858207)) (node (lf 1459221260487139394) (lf 1080969476167958586) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076870068535266164902) (lf 8560280119092047478796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956119745) (lf 990900775847247920) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11745419399) (lf 7895963151853741735960) (lf 11745419399) (lf 11745419399)) (node (lf 5302181903) (lf 1144050659827368056) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091565) (lf 8191246159524894654478) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440955) (lf 8781641079862801956934) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646761) (lf 3359103) (lf 1646761) (lf 1646761)) (node (lf 1515687) (lf 131956428996636) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 1112511166905303108) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549813) (lf 8707863086577828479002) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 1116999921246863400) (lf 14429642887) (lf 14429642887)) (node (lf 4362592315) (lf 6862999537914772619308) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918533) (lf 9445471633052583362572) (lf 64328745918533) (lf 64328745918533)) (node (lf 1153060609606910172) (lf 15570108476) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2080612377) (lf 138551888470140) (lf 2080612377) (lf 2080612377)) (node (lf 127008023060679) (lf 1026943873228505152) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 8191048001141289992206) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260685) (lf 1062977062656868400) (lf 3260685) (lf 3260685))) (node (node (lf 128105521160357) (lf 1144024266716463128) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839167571) (lf 1112497969007476748) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 8781650056275731136526) (lf 69826438291503) (lf 69826438291503)) (node (lf 3162439) (lf 1071978764487606352) (lf 3162439) (lf 3162439)))) (node (node (node (lf 918828892453707914) (lf 109964250251288) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362543145) (lf 1008900885134540830) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811344028) (lf 135804450734160) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303956283625) (lf 882795691481890852) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 102815008776339) (lf 131954482970668) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 131954818514988) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644037) (lf 999876089398820876) (lf 134705812644037) (lf 134705812644037)) (node (lf 140204578693311) (lf 129755660517446) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 55528357437477) (lf 125359359549540) (lf 55528357437477) (lf 55528357437477)) (node (lf 647179) (lf 16107962568) (lf 647179) (lf 647179)) (node (lf 9150634525732254580904) (lf 107761669537806) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293473) (lf 1062971565098647612) (lf 3293473) (lf 3293473))) (node (node (lf 11611177100) (lf 1008898685977034780) (lf 11611177100) (lf 11611177100)) (node (lf 14832804051) (lf 12013748250) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762366017742) (lf 10335158298) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3293533))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 129753983254668) (lf 7084324429206577840156) (lf 129753983254668) (lf 129753983254668)) (node (lf 16443416773) (lf 135800692277284) (lf 16443416773) (lf 16443416773)) (node (lf 9372022478413690945710) (lf 120956614574106) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9961593105864873598986) (lf 1035935126880305176) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639513) (lf 1008911880250982430) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451415) (lf 135805524607056) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153058410315284664) (lf 1062939679261065252) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618171440365453450) (lf 878307492130979886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 1080980470344876076) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 891789696731414540) (lf 130307497435301) (lf 130307497435301)) (node (lf 9445881518900173848766) (lf 15570108496) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88255274414894044026257412) (lf 136354475827320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1794253) (lf 131956697792612) (lf 1794253) (lf 1794253)) (node (lf 7315742819) (lf 127552879132686) (lf 7315742819) (lf 7315742819)) (node (lf 3375401) (lf 8560181070686570725444) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 26941189365801) (lf 7084360458003596869660) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120885333) (lf 1466448) (lf 8120885333) (lf 8120885333)) (node (lf 2007251) (lf 990876586591354906) (lf 2007251) (lf 2007251))) (node (node (lf 12147957907) (lf 123158389817372) (lf 12147957907) (lf 12147957907)) (node (lf 137451705688242) (lf 8412490009113151242280) (lf 137451705688242) (lf 137451705688242)) (node (lf 140202699612319) (lf 8707502790911056789516) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816731) (lf 8781541981979301953572) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506572230797) (lf 1135014320561684532) (lf 121506572230797) (lf 121506572230797)) (node (lf 140750441922744) (lf 131956429144110) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407277777123) (lf 8560181039900245147660) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358904033) (lf 140753461313646) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1026919682631073957) (lf 1144050657881211000) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15906611405) (lf 1026943874704900182) (lf 15906611405) (lf 15906611405)) (node (lf 1639370194860933164) (lf 1062927584633257998) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3424565) (lf 8707908145663846449220) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 33538930286629) (lf 131954818383900) (lf 33538930286629) (lf 33538930286629)) (node (lf 16846151899) (lf 130849870561328) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 990876586591518746) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080579607) (lf 878296496611885096) (lf 2080579607) (lf 2080579607)) (node (lf 35738221912093) (lf 9150539916047970631720) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772459235) (lf 90169349013516) (lf 15772459235) (lf 15772459235)) (node (lf 114852565098911132447113276) (lf 14764703792) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606218076311) (lf 1116999922857476160) (lf 122606218076311) (lf 122606218076311)) (node (lf 125908377215173) (lf 9298185936127558189114) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500754985) (lf 8707863078881247084556) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506746634698944) (lf 120952453726256) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 57727649128487) (lf 7822194189957278826520) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714439) (lf 1117024664419237990) (lf 16040714439) (lf 16040714439)) (node (lf 139104127393965) (lf 990869989521752078) (lf 139104127393965) (lf 139104127393965)) (node (lf 3350935) (lf 9445732873716808532038) (lf 3350935) (lf 3350935)))) (node (node (node (lf 221195) (lf 3506559) (lf 221195) (lf 221195)) (node (lf 1466519) (lf 9150611967044938924060) (lf 1466519) (lf 1466519)) (node (lf 121510733455517) (lf 108863664291910) (lf 121510733455517) (lf 121510733455517)) (node (lf 991351) (lf 11006246948) (lf 991351) (lf 991351))) (node (node (lf 1253527) (lf 837764098019508268) (lf 1253527) (lf 1253527)) (node (lf 4228341791) (lf 9297996777246626889772) (lf 4228341791) (lf 4228341791)) (node (lf 107598678058756990325784612) (lf 9395896332) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023595583) (lf 13153992772) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 158331687895064) (lf 1035944475614822484) (lf 158331687895064) (lf 158331687895064)) (node (lf 8486430125394151096454) (lf 1144037463540351040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 738668407435853838) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244303) (lf 1044942872669356092) (lf 3244303) (lf 3244303))) (node (node (lf 33538393350181) (lf 1117015863091724312) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 1112516660705427468) (lf 14698602707) (lf 14698602707)) (node (lf 132507192090855) (lf 90170288537626) (lf 132507192090855) (lf 132507192090855)) (node (lf 3178833) (lf 1153052355081388112) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155655) (lf 3375461) (lf 155655) (lf 155655)) (node (lf 61027123601455) (lf 1008900885000323100) (lf 61027123601455) (lf 61027123601455)) (node (lf 6376054855) (lf 417840) (lf 6376054855) (lf 6376054855)) (node (lf 141303419347177) (lf 130852219371546) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171597) (lf 1144021517937393688) (lf 1171597) (lf 1171597)) (node (lf 12416622745) (lf 123158725378078) (lf 12416622745) (lf 12416622745)) (node (lf 12913148743045081579550) (lf 1062970470351863900) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 8523849851) (lf 990882084149493796) (lf 8523849851) (lf 8523849851))) (node (node (lf 4093878299) (lf 1035935128356700206) (lf 4093878299) (lf 4093878299)) (node (lf 4362575929) (lf 9150548925446248644652) (lf 4362575929) (lf 4362575929)) (node (lf 8707908163813707907236) (lf 1071933684510588940) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70927023808577) (lf 122060555403356) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125905424130211) (lf 131956697751652) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794255) (lf 1117019164847833190) (lf 1794255) (lf 1794255)) (node (lf 13355992209000642732130) (lf 882783596853985294) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3522857) (lf 990899676335702084) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 1369121227842879528) (lf 1008908581581832220) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 189124053745748) (lf 14898937907) (lf 189124053745748) (lf 189124053745748)) (node (lf 2023635) (lf 7305793443383040573466) (lf 2023635) (lf 2023635))) (node (node (lf 14295670931) (lf 131954482839580) (lf 14295670931) (lf 14295670931)) (node (lf 35738222026797) (lf 1080966176425066536) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194654) (lf 84671790792716) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9372081034554964132026) (lf 1153011673150914596) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080595991) (lf 131954483085370) (lf 2080595991) (lf 2080595991)) (node (lf 581699) (lf 1008911881727377460) (lf 581699) (lf 581699)) (node (lf 128108608413863) (lf 990868890010124300) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751841) (lf 107757508788272) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6912598055) (lf 7084252369413516525592) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 9150621006130030886998) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 8117450176030667472910) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408183) (lf 1044943972181082182) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 12416622757) (lf 1008922875233206300) (lf 12416622757) (lf 12416622757)) (node (lf 9224371956933029675162) (lf 135805256138812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 1071941381092147226) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671562903) (lf 109964250382376) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810925) (lf 1144037461929738280) (lf 68723570810925) (lf 68723570810925)) (node (lf 8634112179769926238370) (lf 7305649320498383061004) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224719085) (lf 15972810800) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218043535) (lf 117661167542358) (lf 122606218043535) (lf 122606218043535)) (node (lf 1026937276964839618) (lf 1144024269400817728) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132506789404901) (lf 8781695091172493295628) (lf 132506789404901) (lf 132506789404901)) (node (lf 3252619) (lf 999920069864292400) (lf 3252619) (lf 3252619))) (node (node (lf 10920940892388331929636) (lf 9150359763266782461976) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714383) (lf 1112473779751305228) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007368015970476) (lf 1071934784022380558) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3547567) (lf 999920069864292432) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 107215269134347) (lf 1155085) (lf 1155085)) (node (lf 1368215) (lf 1117024659453181980) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 1112516664597741638) (lf 123709890928797) (lf 123709890928797)) (node (lf 2040055) (lf 11006509092) (lf 2040055) (lf 2040055))) (node (node (lf 50031738740763) (lf 109964250415148) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 1080969475228434476) (lf 8523341855) (lf 8523341855)) (node (lf 128108474425509) (lf 129751768203276) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358985967) (lf 129755526299716) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1335331) (lf 1144030866671910996) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1135039060378615872) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 738668409583337486) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162395) (lf 1044943972181000252) (lf 3162395) (lf 3162395))) (node (node (lf 59927477755949) (lf 7822131141761518780444) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 16577052686) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 7305649328194964455450) (lf 132507192058031) (lf 132507192058031)) (node (lf 3293521) (lf 8707908158857985982556) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 11142328850567594819598) (lf 9297933718055750565916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 122609976631447) (lf 974908) (lf 122609976631447) (lf 122609976631447)) (node (lf 140753663541480) (lf 84667764441114) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10109185075051814371347) (lf 878300893853155356) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16711688377) (lf 1144024267119116318) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162959) (lf 78074720927756) (lf 123710025162959) (lf 123710025162959)) (node (lf 8523833435) (lf 8117450188125295378468) (lf 8523833435) (lf 8523833435))) (node (node (lf 51131384569883) (lf 878304193998700596) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543153) (lf 1144037462198173740) (lf 4362543153) (lf 4362543153)) (node (lf 1892455) (lf 8191237151226128269324) (lf 1892455) (lf 1892455)) (node (lf 1729453183866961984) (lf 140752253354076) (lf 1729453183866961984) (lf 1729453183866961984))) (node (node (lf 99517413531813) (lf 131956831969382) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925315) (lf 139654084493438) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 999877188910448654) (lf 16040943843) (lf 16040943843)) (node (lf 3522863) (lf 1071964470836330564) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617368583) (lf 3309935) (lf 2617368583) (lf 2617368583)) (node (lf 434227) (lf 7896071240443822080028) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 15972810803) (lf 6376104027) (lf 6376104027)) (node (lf 1728691) (lf 8560172040397571784730) (lf 1728691) (lf 1728691))) (node (node (lf 14295670941) (lf 1135014318951071772) (lf 14295670941) (lf 14295670941)) (node (lf 33539064504349) (lf 1080969474959999016) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 7305604284502109274124) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889492573) (lf 8707863092075386617892) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2080563215) (lf 1144021520219095098) (lf 2080563215) (lf 2080563215)) (node (lf 1859779) (lf 1080989266974900276) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394310) (lf 1071933684510752780) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224555201) (lf 1062957271447273520) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15503532199) (lf 1008893188150378520) (lf 15503532199) (lf 15503532199)) (node (lf 5436465167) (lf 138554573062268) (lf 5436465167) (lf 5436465167)) (node (lf 132507057823949) (lf 8781532962685419290638) (lf 132507057823949) (lf 132507057823949)) (node (lf 3326265) (lf 8191345269503022563398) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13490135175) (lf 3391869) (lf 13490135175) (lf 13490135175)) (node (lf 93696104730989123072213014) (lf 1008923974744850460) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846287716436) (lf 135802840023108) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16712114357) (lf 8707854079378573721626) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 1026927928699289640) (lf 14429642899) (lf 14429642899)) (node (lf 95509714830349899919622172) (lf 1135039058768003112) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 59930430971973) (lf 8560027917512914272268) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445872513900345131228) (lf 655420) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552459926) (lf 16107765899) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736546106338197510) (lf 1008923977160769600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803303) (lf 693632411967373326) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 1044957166320730160) (lf 3178765) (lf 3178765))) (node (node (lf 128104447402149) (lf 1008911879848329240) (lf 128104447402149) (lf 128104447402149)) (node (lf 22549241934) (lf 16577036300) (lf 22549241934) (lf 22549241934)) (node (lf 69826438324327) (lf 8781641049076476379150) (lf 69826438324327) (lf 69826438324327)) (node (lf 3260741) (lf 1153042459476590672) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9887652997285959254020) (lf 878296495538143256) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543157) (lf 1080956280149180446) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 120952453726259) (lf 139103053717661) (lf 139103053717661)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 1026927928967725100) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114341567) (lf 123158725492780) (lf 17114341567) (lf 17114341567)) (node (lf 134706081112293) (lf 891789696731316236) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358887615) (lf 120959567364166) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 131955758227542) (lf 1351717) (lf 1351717)) (node (lf 647235) (lf 1144030867007455316) (lf 647235) (lf 647235)) (node (lf 9150666052579048063176) (lf 8781388847497343172622) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178785) (lf 1044956066809086012) (lf 3178785) (lf 3178785))) (node (node (lf 59926403915789) (lf 9150296715071022415900) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852433477) (lf 1112516660839645198) (lf 7852433477) (lf 7852433477)) (node (lf 140203773485231) (lf 8707601877799440515098) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195229) (lf 8781695136252470034526) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 130854635823270) (lf 1008901984511967260) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553951382) (lf 13288128563) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 111830139851395718072385586) (lf 1062934181702926362) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 109961632899100) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751533025091634) (lf 1135039058096914462) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025097375) (lf 7305550241306580729868) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980599019) (lf 891802891542118436) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 1026927929504596020) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953567416) (lf 9150422825756193669166) (lf 12953567416) (lf 12953567416)) (node (lf 61029808136231) (lf 9445615748240659480588) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002337) (lf 129757942218856) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 810742502202319010) (lf 136355549569144) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8634058124478226382986) (lf 1080981572540874836) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68726792478821) (lf 882783596854083598) (lf 68726792478821) (lf 68726792478821)) (node (lf 3309873) (lf 8781641078763290329156) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1171591) (lf 3473779) (lf 1171591) (lf 1171591)) (node (lf 1532083) (lf 963880281889751068) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 135802974158896) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 8560181047596826542106) (lf 8121131109) (lf 8121131109))) (node (node (lf 116560313385106) (lf 123158389833758) (lf 116560313385106) (lf 116560313385106)) (node (lf 68723570860061) (lf 131954818482216) (lf 68723570860061) (lf 68723570860061)) (node (lf 17181712606) (lf 8559982881516640485388) (lf 17181712606) (lf 17181712606)) (node (lf 68726792364093) (lf 491568) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882915351) (lf 123158390112320) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463387459588) (lf 9298023806540972556346) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9076870067985174806694) (lf 8707854071681992327180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303419248833) (lf 999907975236206640) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15503581351) (lf 1080956279746527256) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 1144052858850623612) (lf 7449862223) (lf 7449862223)) (node (lf 132507057627309) (lf 8560181040999756775438) (lf 132507057627309) (lf 132507057627309)) (node (lf 3473723) (lf 9445723866517553774662) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13490266265) (lf 3383707) (lf 13490266265) (lf 13490266265)) (node (lf 1515671) (lf 1117015863360159772) (lf 1515671) (lf 1515671)) (node (lf 1567320846287667228) (lf 1044942877702815812) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 16443547861) (lf 8781650062872800903194) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 1135014319756378152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 9395634188) (lf 59930162274341) (lf 59930162274341)) (node (lf 1139548161054703836) (lf 15838576700) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4362330141) (lf 139651399639166) (lf 4362330141) (lf 4362330141)) (node (lf 127007083520135) (lf 1035951072483262528) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915945) (lf 8559982882616152113166) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293453) (lf 1071984262045827120) (lf 3293453) (lf 3293453))) (node (node (lf 15637749925) (lf 1008922874964770840) (lf 15637749925) (lf 15637749925)) (node (lf 6107603027) (lf 98415686582284) (lf 6107603027) (lf 6107603027)) (node (lf 13503584176538450182222) (lf 9445732842930482954254) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3227975) (lf 1153043558988234832) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 4362543129) (lf 1080958479172468766) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811278492) (lf 135805256138832) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 136905641238713) (lf 891802890870849572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120407194820755) (lf 1116999921515298860) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819226783) (lf 1117002670294368300) (lf 12819226783) (lf 12819226783)) (node (lf 134705812644005) (lf 1044912086343614476) (lf 134705812644005) (lf 134705812644005)) (node (lf 140203773386943) (lf 130855172161606) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528894308389) (lf 126458871177318) (lf 55528894308389) (lf 55528894308389)) (node (lf 876635) (lf 136354475868280) (lf 876635) (lf 876635)) (node (lf 9150666052579047833768) (lf 108861181181966) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326241) (lf 1071984262045827132) (lf 3326241) (lf 3326241))) (node (node (lf 15839109284) (lf 8412471988117571960860) (lf 15839109284) (lf 15839109284)) (node (lf 14295916741) (lf 16577151002) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762366017710) (lf 10335256602) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3342685))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 900814493943431196) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 1112496871106445348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192107241) (lf 122056126218266) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745353871) (lf 131954482806808) (lf 11745353871) (lf 11745353871)) (node (lf 94300641436780481642561560) (lf 8412580075608140677150) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 69825364451359) (lf 140746078945331) (lf 69825364451359) (lf 69825364451359)) (node (lf 1121531563521933496) (lf 1071946878650023972) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618172539877081226) (lf 109964250431534) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356260913) (lf 9150539918246993887276) (lf 35738356260913) (lf 35738356260913)) (node (lf 134705543946405) (lf 990868890009960460) (lf 134705543946405) (lf 134705543946405)) (node (lf 2105473) (lf 15838576720) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044227608580) (lf 138553499082876) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1925325) (lf 1117018065336205412) (lf 1925325) (lf 1925325)) (node (lf 8255283307) (lf 129751902421006) (lf 8255283307) (lf 8255283307)) (node (lf 3408169) (lf 8707755023276515573828) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3195245) (lf 1597603) (lf 1597603)) (node (lf 35737416622125) (lf 7084387479601361141788) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167513) (lf 974928) (lf 5839167513) (lf 5839167513)) (node (lf 2007219) (lf 1044919782925107226) (lf 2007219) (lf 2007219))) (node (node (lf 14295441555) (lf 1035913685531148316) (lf 14295441555) (lf 14295441555)) (node (lf 1126004372998078618) (lf 1080958479843557416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 8781289767206029213708) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 990882084149657636) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832345229) (lf 878307492936286266) (lf 14832345229) (lf 14832345229)) (node (lf 17181450424) (lf 7084387492795500675124) (lf 17181450424) (lf 17181450424)) (node (lf 128108608643271) (lf 8707754992490189996044) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358904001) (lf 107756703416368) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 131956429471830) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441399517228) (lf 1071934784022216718) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3473717) (lf 8781713136357328388164) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337380) (lf 1117002669220626460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 135805658841136) (lf 14967070875) (lf 14967070875)) (node (lf 8389566517) (lf 999883785980477466) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838675991) (lf 878297596123529256) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311917) (lf 9150548923247225389096) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369789603) (lf 738667307924226060) (lf 15369789603) (lf 15369789603)) (node (lf 141304224768237) (lf 14898937904) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014032031887) (lf 1135014321366990912) (lf 105014032031887) (lf 105014032031887)) (node (lf 954875284611965122) (lf 1117024661466447930) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66527500738601) (lf 8781650055176219508748) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770504547611443392) (lf 122052099571760) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 57727649128485) (lf 7895981166252251250712) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165199) (lf 1135043461646352504) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368016167116) (lf 999877188910710798) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408193) (lf 8707908146763358076998) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155211) (lf 3539327) (lf 1155211) (lf 1155211)) (node (lf 1564839) (lf 9298185919634883772444) (lf 1564839) (lf 1564839)) (node (lf 139103053766813) (lf 135802974240838) (lf 139103053766813) (lf 139103053766813)) (node (lf 1040503) (lf 11006345252) (lf 1040503) (lf 1040503))) (node (node (lf 1515673) (lf 878304193461829676) (lf 1515673) (lf 1515673)) (node (lf 8523341883) (lf 900825490133614636) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304034852) (lf 120955675049996) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 115457138711704186634747998) (lf 120959433146436) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 158333969612828) (lf 131955624009812) (lf 158333969612828) (lf 158333969612828)) (node (lf 8486466154191170060422) (lf 1080989267780206656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 738668408241160206) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260687) (lf 1062957271447273532) (lf 3260687) (lf 3260687))) (node (node (lf 26941055082509) (lf 6346391615862070296604) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 9529876494) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735787) (lf 738675004505620506) (lf 140203907735787) (lf 140203907735787)) (node (lf 3211601) (lf 8560289170271767347292) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286727) (lf 3391845) (lf 286727) (lf 286727)) (node (lf 61026184060943) (lf 8412490002516081475612) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839052823) (lf 1466416) (lf 5839052823) (lf 5839052823)) (node (lf 1153054011731837160) (lf 140747824168986) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1163404) (lf 878288799225069596) (lf 1163404) (lf 1163404)) (node (lf 16711622837) (lf 131954818400286) (lf 16711622837) (lf 16711622837)) (node (lf 12913288357382577569822) (lf 1112519965682810988) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 8389615707) (lf 1062939679261163556) (lf 8389615707) (lf 8389615707))) (node (node (lf 6241361947) (lf 131954482987054) (lf 6241361947) (lf 6241361947)) (node (lf 4362575921) (lf 131956429127724) (lf 4362575921) (lf 4362575921)) (node (lf 9003056068993060733092) (lf 7305793435686459179020) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70926889590849) (lf 127558113624156) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 99517413499043) (lf 1117018065000661092) (lf 99517413499043) (lf 99517413499043)) (node (lf 1925327) (lf 1144040762612105318) (lf 1925327) (lf 1925327)) (node (lf 16040960235) (lf 891790796242944014) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 999906875724660804) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474381430828) (lf 8412553052910864777244) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 189121772027928) (lf 14899634270) (lf 189121772027928) (lf 189121772027928)) (node (lf 2056419) (lf 882790194729222170) (lf 2056419) (lf 2056419))) (node (node (lf 12147990681) (lf 1116978478823964700) (lf 12147990681) (lf 12147990681)) (node (lf 35738222026781) (lf 7822284270745919422504) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161129118) (lf 693631311650439180) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2072701) (lf 8191345250811324891172) (lf 2072701) (lf 2072701))) (node (node (lf 2080595983) (lf 1116999922454822970) (lf 2080595983) (lf 2080595983)) (node (lf 1614019) (lf 9298023803242437673012) (lf 1614019) (lf 1614019)) (node (lf 131407143526599) (lf 999876089399083020) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751809) (lf 990899676335603760) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11342766243) (lf 1008892088638734360) (lf 11342766243) (lf 11342766243)) (node (lf 5436465223) (lf 1117024663345496150) (lf 5436465223) (lf 5436465223)) (node (lf 139104127639781) (lf 8191237152325639897102) (lf 139104127639781) (lf 139104127639781)) (node (lf 3424567) (lf 1062958370958999622) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253511) (lf 3187075) (lf 1253511) (lf 1253511)) (node (lf 16443154597) (lf 8412670146501176623132) (lf 16443154597) (lf 16443154597)) (node (lf 1810525) (lf 891820483057057843) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 1153006175592775706) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893319) (lf 954870334661230632) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810909) (lf 1080989266169593896) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 738667310071709708) (lf 1876069) (lf 1876069)) (node (lf 141304224719069) (lf 17180917808) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122608365592719) (lf 15034024131) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 6051225688587089690638) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 1044956066809086000) (lf 3318163) (lf 3318163))) (node (node (lf 10920940896786378440740) (lf 9297933715856727310360) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 22549241934) (lf 9395658764) (lf 22549241934) (lf 22549241934)) (node (lf 9298226494919463764140) (lf 1152999578523009038) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3178821) (lf 1044956066809086032) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1206980094170578948) (lf 13423370251) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023591) (lf 1135039057962696732) (lf 2023591) (lf 2023591)) (node (lf 139103322218701) (lf 1112519963132674118) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089207) (lf 120957285662756) (lf 2089207) (lf 2089207))) (node (node (lf 85232590831888008332066826) (lf 954870334929666092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 9150449846254446313516) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681093) (lf 130851279847436) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358985951) (lf 130855037943876) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11208532131) (lf 123159665205334) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1144046259633373248) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 8117306060842591354894) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195163) (lf 1062958370958917692) (lf 3195163) (lf 3195163))) (node (node (lf 59926672416781) (lf 1008893188418813980) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933445) (lf 891811142040076302) (lf 5704933445) (lf 5704933445)) (node (lf 140203907735759) (lf 738675006653104154) (lf 140203907735759) (lf 140203907735759)) (node (lf 3342673) (lf 8781695135152958406748) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 9371720694350722990108) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 2023484) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753663525096) (lf 990876586591256602) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1237139) (lf 837755301926486044) (lf 1237139) (lf 1237139)) (node (lf 16711622825) (lf 131956429013022) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 639588116121894924) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833403) (lf 8191237164420267802660) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878285) (lf 878307492533633076) (lf 4093878285) (lf 4093878285)) (node (lf 70922862534705) (lf 8486529189186280128556) (lf 70922862534705) (lf 70922862534705)) (node (lf 57731273482311) (lf 8560172032700990390284) (lf 57731273482311) (lf 57731273482311)) (node (lf 1729453183732744256) (lf 127558247841886) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 125905692598437) (lf 1117019164512288870) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925339) (lf 1144050658216755320) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 1044913185855242254) (lf 16846282987) (lf 16846282987)) (node (lf 3178801) (lf 1153029265336959044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 483379) (lf 1008911880116764700) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 16577839214) (lf 6241869851) (lf 6241869851)) (node (lf 9224480056518695862450) (lf 8707745992987516633114) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 98966516727954) (lf 1144021518205829148) (lf 98966516727954) (lf 98966516727954)) (node (lf 68723570860085) (lf 9150449844055423057960) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668572) (lf 693631313797922828) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889492541) (lf 8781650068370359042084) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4228112399) (lf 109964250579008) (lf 4228112399) (lf 4228112399)) (node (lf 1613893) (lf 1117024661063794740) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1152998479011381260) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956250849) (lf 1071964470836232240) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 11745419427) (lf 9150296712871999160344) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 139654084690046) (lf 6375989319) (lf 6375989319)) (node (lf 132507057823917) (lf 891790796914212878) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359035) (lf 8560280150977884684358) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384601) (lf 3416479) (lf 1384601) (lf 1384601)) (node (lf 1515699) (lf 1080981568782778396) (lf 1515699) (lf 1515699)) (node (lf 1567303803656110108) (lf 999906875724562483) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980549861) (lf 8781641055673546145818) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546503) (lf 1035935127954047016) (lf 10671546503) (lf 10671546503)) (node (lf 95509714830349899516968988) (lf 7084333445201925619756) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930430971941) (lf 8707601870102859120652) (lf 59930430971941) (lf 59930430971941)) (node (lf 1153060609606975724) (lf 14764703804) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 999903581552459918) (lf 16107765955) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736550504384708614) (lf 1080981571198697536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404873) (lf 7231817309306648477710) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195149) (lf 1062971565098647600) (lf 3195149) (lf 3195149))) (node (node (lf 15637749927) (lf 1080969473886257176) (lf 15637749927) (lf 15637749927)) (node (lf 22549241934) (lf 135799081664524) (lf 22549241934) (lf 22549241934)) (node (lf 61030076833839) (lf 8560289127390813863950) (lf 61030076833839) (lf 61030076833839)) (node (lf 3293509) (lf 1044957166320730192) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11611119757) (lf 878297595049787416) (lf 11611119757) (lf 11611119757)) (node (lf 3825639465) (lf 6420241643651337650206) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811344076) (lf 120958292295760) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658034793) (lf 130852890460196) (lf 8658034793) (lf 8658034793))) (node (node (lf 102815008792731) (lf 1035935128222482476) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 1026930677746794540) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132933) (lf 76971183046668) (lf 130307766132933) (lf 130307766132933)) (node (lf 140204578824415) (lf 122059079008326) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528088969251) (lf 1117010368419266646) (lf 55528088969251) (lf 55528088969251)) (node (lf 745551) (lf 123159665246294) (lf 745551) (lf 745551)) (node (lf 9150666052579048063144) (lf 9529851918) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211553) (lf 1062970465587003452) (lf 3211553) (lf 3211553))) (node (node (lf 59927477723149) (lf 6346436651858344083484) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045637) (lf 1112518859862933518) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203773452463) (lf 8781388854094412939290) (lf 140203773452463) (lf 140203773452463)) (node (lf 3244381) (lf 8781713150650979549278) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 130853629116558) (lf 8412499009715336232988) (lf 130853629116558) (lf 130853629116558)) (node (lf 1108003719927611542) (lf 13289021510) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023669) (lf 1071941381091885082) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 109964250284060) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 1144046257351671838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 639588118269378572) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599003) (lf 8117459195324550135844) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020038606860) (lf 1035935128759353396) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441922744) (lf 1008911881324724270) (lf 140750441922744) (lf 140750441922744)) (node (lf 108203214782563847118798886) (lf 891789697402585100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002305) (lf 130857453863016) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1026915284316102818) (lf 138554572824700) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14832738501) (lf 1026943874570682452) (lf 14832738501) (lf 14832738501)) (node (lf 68726792478765) (lf 891790796243042318) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326257) (lf 8560289157077627813956) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (node (lf 1466531) (lf 123158725361692) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 16576544816) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 8707755000186771390490) (lf 8121131093) (lf 8121131093))) (node (node (lf 116560313417874) (lf 1035935127282958366) (lf 116560313417874) (lf 116560313417874)) (node (lf 35738221977645) (lf 1117002670025932840) (lf 35738221977645) (lf 35738221977645)) (node (lf 17181712604) (lf 8707556834106585333772) (lf 17181712604) (lf 17181712604)) (node (lf 114852675792889672658419804) (lf 13153894448) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882915343) (lf 1026927930309902400) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459221259480481796) (lf 1144024268998164538) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 8781641047976964751372) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171700960) (lf 1044943972181000240) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15503515783) (lf 9150341748868272947224) (lf 15503515783) (lf 15503515783)) (node (lf 6375989263) (lf 1080990369707769956) (lf 6375989263) (lf 6375989263)) (node (lf 139104127590605) (lf 8707754993589701623822) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522875) (lf 8560289158177139441734) (lf 3522875) (lf 3522875)))) (node (node (node (lf 109962438312070) (lf 3408255) (lf 109962438312070) (lf 109962438312070)) (node (lf 2023609) (lf 1135030261869674524) (lf 2023609) (lf 2023609)) (node (lf 123709890978005) (lf 1112516664463523908) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443547829) (lf 8707908122574102265882) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 1144021519011135528) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 1008905284120641580) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280644) (lf 9395732492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1153060609204256988) (lf 15972810812) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 4362330137) (lf 139651400097918) (lf 4362330137) (lf 4362330137)) (node (lf 127008023044231) (lf 131956429291584) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608430249) (lf 8707556835206096961550) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326221) (lf 1071986461069115440) (lf 3326221) (lf 3326221))) (node (node (lf 15637881001) (lf 1008923974476415000) (lf 15637881001) (lf 15637881001)) (node (lf 14430150867) (lf 76973800554508) (lf 14430150867) (lf 14430150867)) (node (lf 13503516619794991923246) (lf 8707908115977032499214) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3342663) (lf 1062977062656868432) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9961448981879698046982) (lf 963877532842246168) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8120705081) (lf 1080959578684112926) (lf 8120705081) (lf 8120705081)) (node (lf 9298154428528259072156) (lf 129749620490291) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141303956185273) (lf 90165322580004) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6862900449933387776138) (lf 1135001673426501676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325167) (lf 1144024268058640428) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 1062926485121531916) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881521099734106334) (lf 140750776959046) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894341157) (lf 16107962507) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328519692063621130) (lf 138553499123836) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9150666052578913616040) (lf 9530114062) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195173) (lf 891820483728162884) (lf 3195173) (lf 3195173))) (node (node (lf 129753983254668) (lf 1080956280014962716) (lf 129753983254668) (lf 129753983254668)) (node (lf 134705007206597) (lf 135800021286938) (lf 134705007206597) (lf 134705007206597)) (node (lf 8855513644349823500462) (lf 107762474844186) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p36056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34aa8aec379070e0eb43798ee30c0240ec3058ef8a2b70e141c49139075a4474257808b061e0c8c8acc5f104022bb28abc3b31de54556047803d07120eb4694830f22a7444c8a8c75d0eae201c428879d0eee08bc103914fa26a022a8a6c0df0171452e3798600a293196431b51478d420a928a2c3350c6d450e149831ca283039c139513f840e0c14117512786f620b48938807196a1d74039513d87da116a7b7cf6f1de544a6034913d029244a289ec109222244a289dc8330f8144e60f681eb1a4d44de3e2875ea26b04ac0b3511386f6444a85cc37b06ee042c85c51338632059a898c6f308760e9c09384b508f2449689284a8a25f182c3768600a25b059c3bcc8330ef144ae3cc822ea253045c0868cb4a23701cc88d8756a24f0dec1bb90b919c51fd642887f4a24b0fec20f511b90a21ddc0b34f6fa2363dba891c673083d4486415903708b1447621d86f32239447e21d911d896a12ba88dced303da3bea88cc11b08b1445e19783a309fe0d2288ac06b220f026436f4f6f86f23dbc2d3882710a2441a886c03d01153dbe7b7837b2219444e08b8072a22302642238100a21b4434693811700e6443e3af87c50fde0f62886c3b5011a36fa885c3d90466442687487eca20f1f9c1ec51058ce619bc2595103870a0e04880c6730cde12a287fc1d900bd19f633e8636a1fb1bcc25750fb80860db41b250f98436181281fc1c7207d42e6412882d109e201c3b6875d217143de35e81f7023a169c8098072a1eb437c3fd50f3848208fc01450f1a026169a877c52906d60d92876c6af0b4d43ae3a485f10e8543a6403879ca1cf1fbc3fe83d106ee115a872c1df01ce017a871c39f08020d1a870c1ab1ff5437e403882c89630e8c03d44ad89620e3425650dd81aa1072838c66f05f641c2381c66f0e050a8e35086d684a308f412882a3031e436e04c8028a09308f482450d98fa21f9a86bc02d21ab01c4869c3d121a31d7c3e287eea19f0a3c05b504985f20a8a342c66d0d09239633690488d1319b414a856d0d11225e33686889127239444b82bb1125239615e82d111c9422e10d81bd0bf5216e845885aa19b214441350218cda4082865c299204143262b790bca18f0bd43938324a18b046470b429f846e03ac14f50c384ba09640a8485d90ba216a860c067217f01a404750bd8cda0a5c34150bb887204fc07750b980de001407747d190a21f4285bc7db104942d680a8754a1670cac855c02d215601ba824c573209142c606c90af87be107a856c32b00e242ae19e90a98ebe1f143ec50a78fba21043b250a58ffe213c3f247a590921e923dbc85d0f6d428e17e821aa143156484fc1b50a7142762748636a137055c124506f8cda0a5c83750998cda15a434150978cda41ba84ac2f30649424e17f85fe8f530a4483d47518ea21ea2124c23504914246337869b0dfd423e0358067003a423609480b8a1172174421478b906e1e2a805c23d201542262dd86da908f212442350878cae1b62842c5630c2d420e0fd85c1034142062dd86d682af1e8c422415382a609a40ab507f8eae21443bb46d58cae16cc284862f0da941f632d86d88f971d443e5507b85ea0c9283cce53021634ea83bc4c30a11206641b8818a0eb19b4328907304b61a0a41cc66d0caa0a3c34147538ea620e430e5073898614e23d1c8570f4541c635387028f571d4c3d582548f1321243c4481590ba205229dc1bd0bda14ea837c64f0d0541b634d8636a01b08f4806506b847a19bc3538636a0d308ec12850679cca3b2c0fa8cdca0cb07dc75e50638d220a7611b829c84431a6c380421f843e099c110506182de070236fc44102011b6e36f86210db5417e11e86a10551417633980d107be107282dc66d0ca2279282cc62f0a152ade11e82a2956319b482c4aaf8cb21b724efc66d13bd144e33881b9099614da286cab71562109455743278a1a188c2894323864e09641915059852e194c3434bc996d62f1c3858bc8a0af1974284481f95d21c3458a474f8e9e207a82ac82920a721043e9505184ce0c7a827c2950d1141363c888490f5d0d961988364a09719b4824c2970d11128633985e7073a0f9425086a5083a09a438150478c4218c42034793906e1e4a4f2c2970d0d27764ee89e4a08b0a6434449df85321a1a4eec9df084a2772821c1bd098614da820c6510d0140fe01581e700e208b481ec75710a21e623a6c0710eb21d343e9833ea07713542d2432185120c8281cc75b206f20cc3fc503586561374017833ea067163c818802702e614e428285fb069a171c352865907c218da818c1b9036e17fa817c58f073940b6017832b067e0614815c7d70f07201c3c15029888618da813c037204b083c0415023888e0e723c0c02b0f0201c60308070a043193c342408380c6020a80fc02f038e13640c1501d85260c9280dc85710751f6e42787daa03309543d0885d0f55405e01b8082a01f0c0434d900e8ec3213c3b05015909e1db2809c82d100e1d723c0c1830eb221043c0501189ae1692807c66f093e1c7438140a3814600a2806c2fb20171a9c1535009879a022a803c18d005140161d18348a00719bc2fb9001837a14f2569cbc50a862b4a7ffc1b50a6d081603b82049ffb034420e4bad8cd219ac5d64b1d85b60b7458e4ffb8982147a0c4c1890051274613a827d13a1) (ReplayFast.packedGroup 6 0x29e457982ed0cce1b9c0a0886510161dca049c3af077211c41d6820103da1d7c5068129088e43f4049475f822e046c696447186f60de47e990f71a69058e63883bb075e058c6bf4375885228d20b1cc7102c6023404783af075a0c3c1ba8d3303d61d7a1bac3af07720dd425a830f08760eec1d6837903da11c4095814917e61adc2d38827105a214440387770eba444c894879d821a32da238c069064644342388109022e04348838cb688e301a43ce820115da23a450285e908e20e723cecfe50c261adc51c847316d90dd61dd83b7075e0eb46978fd91b8e07bc08b830f0fa60dd21abc12b2219058e638816306ae0ebc1dd8d7e86af02341dd83af06f21e741ab8c9f1b96373c0f786b721e2444a3cec3b7075e0de46978fdd1fb207bc35b90f106e90d5e1dc83bb075e0eb421d830f01260b5e63f8c831a6607ac889875d100e1e741178207221a04ac0a480f11c95024e18783b907760ebc1bc81ed06ae04ac0a48bf30d6e169c4128827105620b442788511066201c3b687990f821d748898233045e2f7c65b810d03520ee41dd837b06ee0b5416b823704ee0b8c077809310512fce69b8c89190e03c4727435783da0c3c1dc83af075a0de488684af040e0d5c35b85a7104e21448954357864645647f24281865e0dc4871416398e20ee41dd83b7075e0eb41ab8c7f190a3f646418dcb1fc644740958149029a392c07891311a6503c6086830f06f60ddc0f591130eba1d543ab8807109e21443ce876d0eee08bc11980ef01e2058c0d482e301260a04414c255209a08521abcc7107720eec1db83af075a0d5c0468bf31b8e373421d86f3223a12a406c913086eb0edc1d791131a5d0d5e63881ed06f20d5c2d3882d100e1d741d7911319c902ee1bd8377222632dc08680ef05ae058c048824301be02ea1abc3570d5e31c47d583b7075e3c0a1abc6af18e20ee41dd83b7075e0eb41ab837517e6371c6e6843b22490dd663883570d5e07b41dc83b7075e0eb41ba8d2f061e1d7e08b87d322250dd61d6843b08fa11dc8b18d3507da04241d6837b06ee0dd418791130eba1d7c3aa88070f8a213c3ce87d90eda08bc103910d0256052472680ef0802001419e8f9486af1abc0f683b907760edc1d783ad06f60e1c1cf83571b8e327c6e68dab0de6045c03991550eba3724403860b0f3a44fa1abc39f0d5e07b41db83af075a0d5c6978f8f005a0c3c08b80710fa71d743ab880710a21e743bb822f040e44d48864357873e07b41dc83af075a0dec1bc837706ea0d5c69a8d11223a45c409581490c1632dc698810d09aa40ec4128829109e21043b687d301de001419f4357873e0e141dc83af075a3c24379911d22e212a409581490c1610240f683af06f60de41bb837522f638bc7c8830f022e444c85c875d0ebe1d542d288070f8a213c3ce87df0eda08cc0778543001a0d5a8bdc1ed06f200b4038875d100e20b481d8f04a2e31bcc8b8517986ee0fcc1ec917788ae45d63fa87e6a2e7209c42887e6a2e31d1439f8295063a053c10c84af072e180289fc745227e18028b1d11d029a458a638cc711da545be016910f00e1454e1cf9152a2db0804574516b87e642ca8b4c2690639454e197915308ed459e1ff83f922b9456e197834ca2ab0dec1bc802d2076404c03a515387fe0fe48b250b18ce642c28a8c7450e7e0a5418e511b836208727e5c23d054931c66388ef29f570e9c7b7c43b22a131c67b783b518e245540468faa98e33eac63883b1076a02346dd4e438fde1df63e2877c98e33eac1d383b3076a3dbc35783ad087631c46df8bf11b821adc8a94c7187663eac7b786af223605240a6915b08760e9c03383ad1f96458c1918c7118e6390c187810d024e11fc44d840307f645968ae839ca2c710ec25a86f308ee12a4857c673215d458655b86aca2bb165c2ca8636a2373dbc3578fab2236456e35b8efaa2370eb488d83b31f9710ec1d38fcb096a4546093847c9f573dbc1bd83791f56454477a90f71df54436034910ca2ab36fc35e8db8a2a3349c35e8d20a2530c3c0b3511ba23a3bfa7d5d139223644a468f8fab077e36dc0349154a25344e4894514f85120c72894c3b11a46045c1da8dbb00d2454288dcef322360c3c89c8d2722261d74403879d045e081c3ab88510eee0ed46df806922520eb401e914ea2a7370c25a9125a23a1bcc23b90b10951446e7b786b70766446c89c86af075a023c01e915308762f6c6958d29096a44743798477029a44928a9c30f00d20ed489483ad22a544a689481171939455e0d09127849a09ca88dc3892272023c88d91271a3e455608b9150a24f44e41d88d23022e458288dc08f073e0e1c89c8f6f075a0dec1bc912922363ebc68f8f7f0d6e455c8aa80731f661d74379911d100e021c41686012076182c7d6511b811e44a401e838922720eb41bd915d0766023c894915b073e44e47b786b722aa458c09580870292449c18791392235458e8949139075a44741878323040228128adc389227204248ad9151811e00f41d6837b22c2454468f5161807a0eb41bd83b122a2348a8afcfc31f620ef47d54fc387660ec47e1515b8212023c01e838922720eb41bd915b22bb349c8a8c30f22a201ca8adc109011e44e48ab91551ede1adc2388109007a0e7c89c915b0256021c0a49127061e446e8ae837b2236)) (q (ReplayFast.packedGroup 6 0x46ce40b880f09c146c61d285c715e71b4c3658d3515e618da8d7c2f7106145261f09148a35b141489251ab8d9a18da8d4c3a5234f1b442e351a587420db48d1c5050691452634f9148a3431abc2e3519f8a0a456a84ec4f52139467626185368f63138440887b0a3371c6436c519987020e3c2e5519787be10728cac0b50349464e2c786070b95464621a8456a31f136419f518d874214042e7865922b5462e32c86d8a3131bcc25451878ec202022d4c6af0b51461635a85aaa0470f248115183868e460632e850aa2ff41741b1517d817245ee32f819b22e30a3483444ed82e213b28b5c163102d458e0b78028a2bf0ff431b48678f7e219a8acc5a706fa11628aac4f30a0e18da8a3c6510a9e130c285513f86e20d2a2bac5150ae9005680a8437002a03ba89ec76b10c144d621983ed08ad005600a87aca26314641aa512f8f7e0a72895c099020144961cf840122b54486206886aa23b0dac82651138a5217fa877c3c506c513b62768525099943861e38049011542ee04c80b8a16701c40008082a1571a9c17d8fcaa067083c80b483f827e20fc7fdc00d01013f0e2c1820f0bc132e629483648f9b01243e6486b806e0d4a434c38d206520a611e8828894317bc25047d38c521f4a42bc061215521561d783d290a307b45f9484f80c245aa424c061216520b61e6882c9083165c897483f80ca42ea41ec66921c120de3348ffa8a4319a429045238cd2148a28fc6690a3d0cf6195833c86830cac1a0433b86560cea19fc32b067d0a8611b82a08cf3199433c46eb8cce1baa374c6670dd103d603280f481e701940794351865a0d421aac32d06a920ce2a08b9081df0194077408580c60212123c235048d092e11a824a80ff018c03f408180c602021a9c32d06a501be030806e80e70184039407580c201d2418c23d228d208e65c8821875e3f0a3e6c3c521dd1f161e4911c8f7f1f343df47958f9a1e523c6c7cd0f191dae424876a850f1f1414347698f8a1da21bfc85106fd1dfe428877e902320dc408416390ae058a3d7c8570f5d025642b8094903b215c42a480f90ae203a3dcc8570f711dc642b8770900f201c43547c3900e1f0a3ffc83310d11fc6420881c8fc721043f847dd90821f723d6c84f0f59005e42780168fc3213c41847b5909e1ffa30ec83f0c391ec641e861c8b1b208c2c647af904216321bfc7e306fd1eb63f0837e850f1ed414342558f6209523b5c7af04a91d2e3d68254812b1dac04a40178e96005a80bc3bb00c6405a865c66d219512c603384b08d131ce4344509f8ce2427a850c671214143761f390dc844319bc1105099852e426229dc6710a7541d62a79074a0e719c483947a98e4e1ea236fc06b0dbd41163369044a08319b4820504f8cda413a4f2c66d13c9410e3389042820701ac08140ff80d603fa082c06b0209041e035810686d30cc41b4436186620d82804c0692011022e034808a8dff19bc37f49d184fe2742154c23d05511c063378700820301ac08043eb86660faa03dc06700f51a1e33686868d0719b434146818cda1a021a3c32f068d1c1633787048a7319c429c50018ce2400229ec6710a7914d633885349fff19c47ff45378ce214da1b3c33106cd0d8e1988362899b0cd4266434b865e0d2a0b9c23f02e53ff63398ffc883719cc20d44238ce6108a20ec673083910863398420869b0cbc1a6505b8ad2416a5d6c665175940161979004900b20cc402434d873e0ffc283834ca2230f141ce4d35887e34d2883c381071a11e241ac807106913ee27584fb0c6d43f637185e0a1eb081c2ef50e3807e438a878c5150af1438e0208272a173160c2f05055a0aa1692826c32f21c5406e32b86d69fcb1af422c4fab84aa187480d87ac9c9f076c1394dcf8cae1b726e3c14304e534d621e86368e9b00b43a64cb9a2be0edc1dc8fda991343d42d44c8783be09ca3cec1170f391ece12a87cd0f651dbe428876e9907008c05e4c7f85220c7263cc201034931d66388cb1021e341a638c10b023238925f9c1ef19bd1d5e428875697bf0c647704af386660e7253cc1ef1db90d261978348947301ac88847f98ff220cc3ea48e18d4a1c0a432c6bd0b4d20ee81e822e905b1bd410c86009053451c23e47c185e61f040ac4827822e043408d8cb890172314474822911c1107e1bc83770d7a107a3e9c62f0b2e14e430242a7847a0a9a3e0c25d06391e7e10088e88ee718dc8ae833507391db6187822e8ebf1f143cf46e7849a0672238c3df0c6d0eb630583ac883f44842d343ad8cfe1d02049cc71075e024c76a416390761872049c09302c631c21bdc12105db026405f42d7821a046c722416387760ebc0a0c08d1afd03c600c819e817700640ce409382c631c41db83af06f60de40498fcd1a5e43dc7ec409382c631c41dd83af06f60de40498c9f1b8a43dc6e5409398e20ebc1dd830f07720eb416b8c71075e058c1dd875f061e0ee41bc837703da024c0958149025203c435e85a7104a209c415882d109e214441988070eda1ddc3e087f90eba44f405d40f198f231d469680f11c89024e63883af0772058c1dd847103da01a43af830f076e0eb488682190402024c0a083230db62bc435b86bd1fa9050638386f302822814152c73d1421050609480e9088e026488284b3020e08f415286310d16107c061825d063a) (q (ReplayFast.packedGroup 6 0x2b6a71ecf6103da3caa3cacdbd027e38f2067c2150f2a206a065c0cf019600a29a2c02d00e14d0e11d8241017d3a3e0f78e8e907f40543b083bf107d4d0626a833ea67f182497151e7805a479a99ec03725c94cee06a8028a67314bc1b45337872e0e34338866f0c0939e60fb81f51cf13a3e7478f2903e23a12747c1eb03ce3a3a994d3291a16079466b533599aa13746a553338d1a2afc361881d10bd27665bb89d908522df2998c3b501090f5e1d883d6a65f0ed41e9532da1b20f4a995d0d906754ca60f7932783d207b46645325872e0e1430485c6a4a319049284a6b8a8a29aa856c02d21594c8e1cb838d178719c433785fa974708bc0498b9ba1d24a6a5a1c22f2522405a59acbc316860adc59a49dd93ba2e6c5d4842717452e6e2158429173549f606080b9047649f2990d0e300bd4c7e55e8b850a8e2e4298ec40d19f54c6e2c183b30f591246095840909214ab695683d4a63307bc2d35317825612aa98acffb01dd4c4e089843701dd4c4681c8456a61f49943f3530d886e1162985c43507620dfa984c437021e48fa983d0d125f14c1601b83548903083c2ef447b88f60e142405303821607bc03952ff8eae1d8497f806ea60300b495c52ff8002020297ec3f325f70f4486c833ca5f300b403752f78356150c0e745d1833a067c2b088388b9317241c385d08a6f17b40de8536a5eb15a40f052f3888e040a978c02921e606dc139469d8d3a1a7c1ce52ef810e0562976c2eb0dd14bae2a0883699730dbc0218cb8a5330cbc1cf839c971b416c558834a970f00ac26b92988e9b0cac3a64b838c8a114c3614abf8d1a1ba2110c71b05fe17c41104abb8bd61c1255ccb83157e2aec2a08ab897072e1c2a3854517052e1e5c68543170d4ba61d883cf214a122a973c3790fd20f4a972c3b507a64abc04152e38b1e1732970c69b0e054b7e21a8458a5bb10ec1e4839ca5b700ac0fa8070a5b30ecc1e9478189ae1e0296bd13125ab4a9442a52d382324b4695183d0a59f1abc23b52cd8f161e9a924d24922554b1e0e592c709c14b2e1cb85caa593110423c52c7901e1e1a962c39708f14b0e25a9188a583049c03d52bfa55e0f428afc40522bd4af622392bb824244aa95cc11900dd46261e49188a56f044c21b8456a56b19b42bb52b389ee464a958c5930b220ffc1fc8636a30f461c3f252af8ed21fba956c7ad0fc94aae0978080a5531f941e752a78da211da952c7dd0fd14a8e868806ea54345d422e529fa382457294ed0df25371fb41e952998b4a404c038529790aa43440385295886e0dfa949c22d010a4a463b08796a51f0cc426384c300520d9c1b283c321b943fe07390fea51b12d423e525986624962945c52d04e54a261e18364a50f111c0ac528583360302941c58f0c014a060a48a3881130e34044912aa4bf197c92f527f83b2074c0c4927d812e09ca909c207242549ee7e586a90739494e1f99252a4f31abc2e75277805e49ca93ac67716c140ae8158182a4e70fcc3fcd23f0ff20cf2938c4c30c6d49be2228443248549b601784dd068149ae21b923ea4d300dc1dd8080a4cf48fc3f987f7202a414c0778005067949963fa923ea4c704e4404c3bf006e1034246880924c31da48fa517d81320dec8be84b0a4bf066c834525d898606e40c88172a3bf0dc48ef525ba09a10040939232a4b30f148b25257841e021292ac10523d20402929d253067940961e09024a4a71fe48c8525184f219e2927c26d0439493623e84790cb21a7431b524b8d4e0bec380524985f20412923c81d0d8149162258449248713bc2808636a4831da43fe523f87e6115a91ec1b9099605ca91dc4dd245d48e61b6904ca2e3100489280b9017e197c8b8523788661eb291ac40d161148ce02c80b8a4630364210522f8b061692643c0df00bd075e0eb8c86a45b195c285522b877a1eb2914c10b087204cc246880110061dbc3ee80ef001a0d4a913c3eb0c6d48968ea807490af046442b5223842e0864139522187f6474a0b2c42702c9487e0a6814f04e548761f39122a43708a455152198246485e04c8104a42b0e7408286a91f95105620a83eaa42704ac04552118136104c1f5520f832600a2906c133087203ba905c045008e09ca904c38508961124903d15522b544c61dc91309b8f051c6e351ed813247b48955205820a051c41851ed820a051c8f65203a15612ca42bc32d10ad480600c81a0a3ff18042a68604a3fb12cc25586f3097d478e19891e2a3f71de43b350bb824642ea8fcc0e504e547de0268272a3eb0efc09c8080a3e70be47e551f1874a1b4c201847ea3df163c811c06b204547b6418847ea3d711fc08291e985f220c28f3d1d500dd16a626785a899730f1465c51e5875207e403d51e38b1e44428f0c1e700e1470e32a91c2a3bf0e8427b8348a3bb10348ec485787e6215a8edc0b70cc202e28ecc3b90a320d428ebc02d03ce136403891d5a1520cfa8e9c5930b2218da8e8c0b70172198483451cf86aa081c28a85fea39b10341a951cb889644aa8e4cd350c6e164c1ce51bb80d20f34303858f09f246ea8e3c4cf067d471619783a10739468e1d091a2a227163c1e286072225470e1478684a383026c1f551bf8046067a8dec355214e405a8ddc4ed236146e621f8441054d46de1d084ef0a020d1469a847f0b5e0e728dac4490c6d) (ReplayFast.packedGroup 6 0xcfaa1ec3cb029e0bfc04552c1874e4b02a1dc72d219548ee1d1915a89db165427650dd8ce6437284cc651213130461c785cc981b50e41e94071981a304401681eb00e21d743e1923aa873436419f5437819a0562a1ac319045d50ce86c92d8a86310d4246542f886a1764a16c3d7214a123a9c9c0d1082e4e4a91dc1eb247550ae32f8508a127424c2fd4fff8986154c7ff5429876a4bf2a13c4ff069544560919114a84b0db41a4523b846e08d408b830f05a5429e0f4923aa04f00dc1dd90a7204d508e27c819ea8430a64342541f87aa43449da541d805a4bf2a0dc3c30739506698d92a8a82f0fcc8c85415814a00a2230c4610739449e8b19126a82704644275145866645128f5c3a7024e026422091eb257550460fc85cea81f194c340540d8fea433422b837d0b49459619783f908be4592a05c4cf245d50261968435076e1eb2a03c5ff0bfa0c042cb9405893e1c0a9b1c457076240dc9b1519f8742467aa01c36d068d29361d38a4ca05740ac19f54018132041a9ffc3df083548ae21a922aa7fb133c892486783ce01d2301c2e70d2e0a7443386e88bfb180c1c785fc82af4fac0ab9250a7f70ea403d51cd813203fa8b1c331009a458a2fcc3b7239917d62fa85f9073931d634886c2904f209c63a53f9858e168436053f78c7a151c9fac2830cf1422e1cd839100d2422c10f5013a02601ca9f9c2f704354fc60d481caa7df191c12453ed8ade412a9f5c641048d4fa632d9068a7cf1cbc14a9020a7cb11cc25f53e385763b729f0c64f0d011e963d28248a7bf1c2c9eec68d0dd54f6e17b82a6a7b30bdc30053d7a386412c0d0454f8ab6153c1a453d58ca2277a9e9c10f00fd229e2a288a6868311fc26783ed06814f4634b86eaa79f19549e753cba79603ba019c033006a1daa9e7c28f0d0d4f36147865520d1473e1dd91cea7970ddc0404da586620ccc6d253c98e32408283dc2950e4641ea9e3c6e1081212a281ec233207a01ca9e2c65313bd4f0e01b90a7a14e44c29e0c26908394efe3d887e4a77b0214948822ea777342c03953b9a21208ba9dbc6b90e254ed608c8072a7674af47d053b1845a09ec1174f679ece07ac68c53af83ca1db29d6c12500f5478601591e0a75701c49d4c7570fce4b629d3c1e526f14e96948822ca7470e5430253a1828e026490a539f87b21f9c3ab876f00de0014906539d82e600a22f1c0490fda178c41a837d0bb94e6e01b9130a73345d422c5397872a00a29cac033026a02029c9d1db080e02e29c8c0190a260d929c7c04306c94e36261853480ff04bc0b387770eea1dbc3b0808500fe0ddc00680eea717046c894538983a605bc0ce5387812e039405e5385a07201ca9c1c50309e218da2f1c3c70fda1f9441a87b5091e122c095840901160da410385150bc54b2e1c292caa70306ac9bfc4c10a4121ae1e680490a5e0d923d8c3bb10d5162e2c1858b0f614df643086eaa6834cb49a0537b89f20ea40fc9192a39f00dc3b087db239e020a9bcc30f04654dde890803724c349843ef5375886e043c0775373823610d47f25371a2e6169298bc371069121ae3ed8761006e21ac0408409262d16b61d283970b5a11fa9b7c1ef00e14db618c816aa6d713bc2808d3508ed4c4606c841ca59313e42e450438a9a410a3fbc7f720a60cea85ad0b500dd4a9e21d84b5254d47de08c8f7ba62201ca794c36b0691012e02591f69e470e8c1a34d0ba1a22152526c125259128ce1dc835285db28cc1768f230da6196432b86cf0c9e342c52683231e524daa685c64f0cae19643698f2305da28cc3678d0b06263dec191936b96c210ac5a853699906068a9accb1108562c0a7bdc32306262752685cf7b01be293409391251a320c4c1918d0b1e693dee06f8a4d02120c4c0b587770ef21d5c3f592f907b23dea8b6c07704013dee0938d329a1707ac8b64a4d821244940938f671a164be43ad877926b128ce1768f230cb61b4c32c86cf0182037c5198479087611045268f7b1c5204cc79481690ef21fac1eb8ed4949b196c526936906260c8c596536985820c8c02c8b48949b1964327862514ba29347fe842514a928ce36786590da6196c79182ed01820e9c51953679f9604129b2c77926c71fac1e8535b828e3f2a519c059017e02645198d0b26b628fa519c05906460c4c519810d022e32fa176c65b0cb211cc17680c0a2230cc488842ed88de11cc791865b0da6196432b86cf05d94d862608faaa6bf042c97c535d80920f1c1b15355821a04cc4f54da581a2448a176c0591b4a0bb49aa8ed485db3b5408b810d05da0dec7254da59b4a3b7408b810d26ba0bb61768cbea6bb015c03d80bf004606840fe535b82160bb47144da580b20d2406f93551ece36949acc16b1e530c647945357876a434a6d2c7770ef21d5c3f592f91a1602349978da4a6ab0c4c1918a32a6a70d5495283d2a6a302f49a7c02303414d361cf915a9e471b3c3698f22a6970eec4355349893e4d1e1808704a513448c944841c814f029c0144adb883a2772165c16f07260e640208028858b0b1416582b9164d280656d8add14020aac5024add95b60abc15a8adca65314a42ff821b009210741b44adb94062b6c1608ae2a63b07ac8328eca9d1f419c747932895cb4c7467a4ae1a68e2bc457082ab15c94d1e9a38ae3056e2b729a3c2b10586)))) (q (q (ReplayFast.packedGroup 6 0x53e60f192c0a9ef04340b554f583c608baa6fc06529bd4a3621d928ca9e7160c2d3515983da1af408d9158a9e30df43e887f50676167422a54ef864624daa76c6f70d59485e1d3812708fd46ce09092168a3f13048d9851ea9d74fdca74c8191095539e24c84bca8db0194a36416382c6205c41e40fb811a03eaa72c6dd0e8103ee5ea808d01f5530607394c081f703ec67254e3a06e49aaa70c3f3086e043c3fc54df886e4c6aa6ec58329a9536e20380bca49f09a492754d98586055a945c4dd2515535e04e8028a9ab00bc26e81e920a9534e1f98e6ea9a30c640b454cf847608fc0d054cd875e0ec479e54cb848208ec05e40fb811a03eaa64c02f25f9531e1e994c5a21208b2a61c0e5012e02e2a5bc85521b3436411c4cbf86e6017a643d115197d0bde0ec81d304e503ee6768cdd296e0ebc1e987e70fa240d466280fb05ee081c4288cdf0a570c3c5d140fba96e03ec295910d0796321a66ac40d2925321e1d783d30fca1f6c1958cef19d2160c2fc946b000232b497e911519cd14ae07d94b7075e0f4c3f390cd19aa07742958c86955308ac1138aa8a8171eac3c281ce990f33bc66f820103da502a295c12b075e0f4c3f7877d004608fc0b78cdf061e52a48948169195a042406f94c11b8d03eea5b83af07a61fbc3be8cd5007a402407d812b03ba00f45e88cdf040252a4373852b195903ee09583af07a61fbc3be81dd007a08fc4288cdf190e52a49c58059195a339c90c852b01f603dca60c24d016d1db60f6876ca97308040cf4cd599ba0bdca5c8cd4a95b1f6c8984cd5a95a335469294bfa06a52f61d7932ca97352e467582f7066e0dcc67183af10aa4d043f280010fb644c41d78353081200f45e88cef0bf243fc10b821919d209cc0a694bb81ca025c06e54b999d6135417b833706e652dc1d79341000221543f287db075e0d5428a87e70fa20cec1a991310fda1d3c01e8bd119de17e421290ff201233a42a5814d029e070c8308272a96f0bdc67154b5817e015c9a754b3826652a2a05d40b033d321e3f7877d0fda43a4187937902d2070c64342f7811a0bdc67654b19b8e4452a57c02f09b25166a2c833e85ef0bdc1ec87e70fa240d466254ad998a135401781e926820de482a52e7a06a00bc26e81e920a64b9c82a528b8b06415217bc08d05ed0eae1b790e525160d9217bc3ab19b9087617b821c87570eac67646e589722dea1d5c3ab0fda0f621d5c33128fa0f1c01e88350dca52b41b781dd06c60d9402f85150a5a03441d590e504e633bc0a783b30b0643d487043ab878e00f4a56836f06c6077402f80d106ca149c372833128fa0cdc1958069083a417431883e50b320e741d58ce919de0ec41eb85830fca51ac8938caca95b437c3728ceb09aa52b2373c1d90dcd52b6677922f03da337aa55c02303391b9687486e5295613541ec87e70fde1f443be833b07da0fcca568ce7195a52c410394af0f8a33c418c8851045d52c687094af825652a466f54ad866251f48938ce6a95732e467554a9821a44a2a53c14f10a7086487046e59972174c198947d19d21b943f283d68dcb1ed480a880721be0cac6748bd3179e33ac1d883d709aa4d043f38003000a1f4419d83ed07de0fd41f98ce7224e32b4099920d021a1b9421c946d091a123c07a859f084a180c18c87168dcb13543da9015207616ac1be85850b0e1d4c30e88530f7e123c07a8b830dca0a72893c0690246445404c80bf0286051c8934f73878e3dca432c1ed10c9529686e8028a94310dc08784568a57371c29594a08dbf033404e86dea75b0e9c9d654a38432053c80454a19b8e021c830541980ca10dca0c549fa6361f92727c1d51c9d52761ea80150fc9526e04e8106a9330494a4bc44108fd52562959060a92704cc21c848ca923026409080b8a8d70194a355401888e5002a47c4dd03d21692a46d24d0739522e87f8272a9130bcc18e548782424732a42c31904654dc69b883d6a9071f844125481822e059a9d0c441274148662209218a8ff0c4c0b3547d80d200f4879547b849a0692a3cc1f11cd951dea00812880eb40e403a5475870a0e5c2e64f738ce219cc02483688b5b0e942e485ad0b9d31c6084811718e24a047b9547387be101a854c07521520cf2a38c3b307623faaa37c67106d147261d291c898230e04608520581324814895546d876251ae21c87aca8d310dc21a8e46a8cf090411e8104a8cb034c06680b6a8bf517c300546387e642b2a30c12b28bf1b8424751b5889646d2a2ec1492229516e19e9459a1b20f62a2bc3b125f951561c283970b9d45e698081190eae1f9c8bc83d4a8a71f9c1eb545186ee0f3a9d0c069222a048c9d0544f804e0672a26c3cb0115512e1c0838f0b9d512632f9068a88f19cc06c8272a56b19c495a54458216479a87ec3bd21f9510e32b850ea88300b4a1c8854a87f04648f3542fa8121f929fcc33f21b20f5a9c9c379285d4a3e06a9392a05700bc815462b8c564a3a914c3b7245100560328014a6ef190c9fc50b3876a42ca56ec3bb26ed0b161628adc970f07d45c3517da2fa48ea87bc06121ed055e13c8156a2430eec8904e7983de39e2832c1ef20c94bbe17e92ee847300bc8c74095847202529f5c27927d54f7e17093dea60b0eec98253d185ce4f429c0c54327014ce61e29338907b150c41e5055a0aa) (ReplayFast.packedGroup 6 0x57b61d795e5a1a64782617c3a109ee171a609c0f9025109066098be9048207ec1308257063a023c607830f047e08f411d947d122e249c15b89470b82068402d89368483303c5f48c2f04c2095c18e823f0482304c18790bf11d25792617cbe9181e57b40f58c12983f0ddc3fc4bfb92420aac4964be9abea307c5fd808d17d12fee1d78037257e08f412091f5010230bc5fd49e980ee27a2afcc9d502b628da5fdc081025e2feaafbd2910ed94d0e200934288b70df422d55f580ce57a297fc7e725fe1f92617c12b185d57ce08b8072985f041c2238c2ea50f4a1ca3355f18ec2519e3f2932ea6af4d5c03952878ec240547fd40ff84c2099411e824101fe4a1ca3355ef874a478aaf6c26304c2095c1328bd0abd704a406054e3a9c61d6a9a1c127268557a6198804321e5579e01e95baabcb023c01e8028a73b02e414680be984f01241e3833100d2309c1b290dd0a5a4e72af1c4f52391529602483c7066201a4613939129495276087949cabc3002c008931aabbf045c0858e20abbb045c76855db8cee1c5aae0c11b2b81573e0fb9566aa87197c31b54ad89fe573a389c6b906261c4a82ad0552a860004a568824abb3045caebd0d300e5575604c8128aba70e3423f530ba616514aae8c1490115573e1cf8348a59f0e7c1a6934d099e13cc2d18d35259d5736357845cab971b442e455c980560ee4ae3c1f521a957160a49400ab871ad4aad50b7a26242dc2d255c18d7a1172adfc4c50b3144f600085f8861b0c3489e55bd8fce215260dc069007a306caddc32f21e556e6085806f0eae514aadbd5b319d156d600a87f2ab6747743ee9522ab6300ac86a55af89ae2a9247ac8e302fa23d2ad6c40d174d56ae0688420ab533b440f88e68ab4f0ecc0f184cf079e4bc68b9922e8fe315243f887e890071034099949308720434400c80110061dbc3ee92f101dd50cea199034a51700bc94555a58f9e08e25e8cbd517a209caa21c33507060e542e694430b95568e14a89dc96330ecc1d88d46962f04346844aa5962e2a942a28b18ab4303348e8559f88ce173a2d6c02d0eae1f44037833f067a04242d650d1a1a22152638c11918e1567651b8a5f0e16298240fc81f1621566e08c81171b413dde1fd809b01712af65c88b8b0a8a2af2714ce290222047472a4e299c52044c7bb53758216045c7144ffb825e3fec9ba5599822e3b52acbd57d047116b626783ed0b5951e6a3c8ed4a5e300342fc41bba5e206ec1395595823a213aac9d4c3017e09041394075805a047403a86b925bd2fbe5f78bf10c6d56461cb847eab1f0ecc6ed50f1899e43c2ac6c6b908b9562e41885c8ab130dbc1b155878d8e18da316c62d080d561609c9268ab070bd4300457d8ce219b42be5581847608fc0ce557fa4d63602abed0530fd24cbaabdc3b5222a04ac95f9268a1a343449805579997235aaabbc105014218da8abd0210d0a194c23f4045a99e00640229156aaeb042494051e9a22a48648f4874caa7708eca9d5573a2c6371aab8c10b1c1155be1da9340a92b011ca4a556d8e5a470aab5d1151bc9539630f86290cde5392ab4d46b0fc941562c184d520a9559e35b94f2aacb54bc41a95638fda4b62ab0c4dd0b49557e0218366aabb012c20c8368aab7160c2d15559886a1152aabc4dd09aa39caa4fd49f25b155561be8454aaa7470c0d05551876a435aaa7c66d0cde1d1aaa6c3b521a9551e8b18272aa8346d408354b98d2a45aaa4bc3ed25f54c6641890ab0e89475601683f3023a42a2899c3f31e01309e02483629847042c09991328f7f199c33485dc8e9b048ca4b43579ee631a2106d433047103ee1068ecb01f641941ab46b3a99a435a1abc0fb22de3b0c106d54701f600b410683572aa23aac8ea91e086af551c7839547041a1374736420d81f655340f7874d01f655340f790ad01f600b4aa6936f0eb61de43ae87c321d2437c3aa84d109b6135426781ef2a9e551c036832b07e60fbc78281dd297208fc0b78f091852308c6138f010b064c6476a8201022e0c3c3b686b3034a081c106861d048609343df82d329620a84aa094a907960d5aaa8c1ef0e99553eaa680fb005a4dbc3ad87790eba43a401e95471daa0c3c3b68207201204aca40554daa8e3c1aaa5c39707d64572aa4c3b121ad551e07d9547005a443c9b7554781f645bc0f58edcaa8b0ebc86b55438b0640eaaa0cf0328d6380aa83c0972a0d42d608590b5241954fe19a817100514836085920caa7b195c288552f876654ba2c5c02d268116262c4858aaa770a24139502b89b240aaa9cd053047154de2ac8610aa6b4c8c882546b877a51aaa99c09b080d54c62f885f70aed54be2c185deaa5b10240959430aa57093406054dfa9be0ecc954552987ae4a942fc552783da1af42d555258a32152233ec2731c9e19f42bb54f187e60cac1eb87e70fa253c419e80032615548e3f483d6aa43090411d80b6aa3f06c40f0551da2e616aaa8dc2f1063d1e963d287baaa3304ac88a551787be3ff405b55158b060ee41bf55138e7a0c8aa88c40d1299543e206841b1299543617a8704a65b4cb481a46a98d520aa2a85c53306d154261f9945aaa0f02640aa5505875e4bf2876d2c1242e078c876550383fa4b02915c00b245554060f69378a9ff05c426654fd8c1612fa8a6c12101324532a7dc16113fd)) (q (ReplayFast.packedGroup 6 0xd8c1e28512a7cf4f9c39d847a962f55c458b8cbc94d713e42bf4a49809e483a498d54b0c0123fe47f8e27021e3dd247fc11b021a394a459ca4914520aec503489394da29ac4ff42b9912623fc49882b91165290e4fc854514855b3623f84bead970fac3568636ad9319bc17a953aad8f0294a9f9415066214e25c5c2f10ce206f4a9d483390662e2a569cad313395b164fc8547148d2f060858de8968b0b4415c8b4494cf299c51782bb141d2b4e2a388d8959f2b3c5698bc0ad870a34177831cad83228c450842511615afe1778fcaad7b27bc52a848914c13d9e7b3964783da07bc68141b3a41e51220d7c1b3035d06c60d880872c8d1e3e3dc878ea5eb2154952934a852f0a5c97a4809827210d440456bb8b2e0e72b5cc02f28515adea1496b58002590ab59c119183d45361f6914cad6307f425856af8792406e21d832f074e019c0939125080258d423c9217096a1a7480d56ad8da212f2b3fc677178944c601b967f22615aae84992e0ad5300b408c92528d031a04820864f0b8d5a9e1da812f2d4b57c404056a38272495ab50c195051506be0d78028ad3f48c486e841b07ca041ab45c1211aa5307e1f98c1f25f9561e1d2843b0da24a9c23e83ed2d154b1665c8d8e830318340c0502f80d20f3481752a1a5420f42923c387258913a63209251030f491c42241818302474c36684f50b9106062e585cd09ea13a4ac34007830e001c0c04803876e200ab4ece5b0272357a400c43902660edc4008cd4a0b3188482c44c7898e05cab4dcb3305562d8ab4cc49924611fde1f987f708b95a5e310862f0a215a563198623080d5a4e09c81331aa15a46066849f02a92efe09c812f1cb12b3e5df8acf0a822b425dfc5470a8a2efa1afd0dd00520d7c06d8420a4f705f4739414b888e4aec8d9814b24f54a1e1da9286ad1f49a4b46d2af10a95a2e0848848ad13163c1e491c4ad0f18042fd81bd0a715a161d09402ad07490c1a4568180024d028dbc38d236d0b9e3db82e6acff4a9499753c3a786589a978d2f125b1591610c9008ac4b112c22484faa137151c0be8a2685170a2c9f44b27859a0aec5934bcb8c82426c9284bc9961229ec2448b1496570ab416382bf16552dbeb128bc917962dbab21d1f5255e0f5ab0fc3a12c3d4c761b6804300bd419698e9064ac4b1b84b2255358e1a590aa4ac1e72c45510e197944283ab0754a4a517d824245f27e1c3c11f85133627884cca4930a54b12449b81324922173c2e7093548462219210a9770f24a9a5329807e52ea977c65328e5487606692eea32f03648cb51b981aa4872640c241190145961e293289747166c5d14869874221a2414d1b9105111a62349164a42b01ac90a51b7865e46da2f1c3bd0bc549361cb924cacfb1a8c1ce5267825e0fcc21b9266acf702649248a00acf31bb42fd413f827e10e440452bf875e4afc81956778ec2589ab3ac0990242111c0958100ace704ac95d51bd806e1bcc1e486010bf6081c28a91bcac770ed4b1d44ab870a12aab38c3bf00c61d843d6801123e90eae02183aaacdf0fb48735065a0ca3b72b36c149289959ae0f190d6acd30db402181dd09fe017c8bfd42506960e048bf511786e2445ab16c7e72c5a1f92b33d0d907a5599609789eeacc707e496055e389d2578a266c1710a5e1332b30c6330a15597e0fc85caacbb07a40c1565ba126086ab2cc10908b9595e820940f22b5495e1e09256a08717b482151978932465ab2ac3b5268200049725653a38602da8eac1eb23a959460f78ec08e2319dc388564f8a32160c1dc85deac9b1f6c9a547018be20bfc380564b8c5a18d417b564997962f22b22cbc917965912b23c2fd04452f2e3868bcaac8b1c245b64bcb8e1e2f2ab21c70916c54cd699a84d509b2335a9d2d3a50105590620091eaac7f11040918478ac7b50941b680430c5646028b8c099024645c2b1dc3d1254a44829b1c43526c558e63f583d6ac6f133c91d5635a47612c42e0847eac670f2430285ff0de6185a979d47725e5506e223806b0662506ab18c1e3096158bea5487770eea58b63b787611ff558ae2c18864a4e3110c222839707921bcc304933f0b9617ec3669270a2cf019c79191672c3958a61ea87e70fea43348ac5181a84a4604a0152a7874a4a9aa26c03d2899132e0dc84cb0a71589e0979268ac4b1ce42b08682a9b303441ad921d0a7201540dc8028a6cf0a54328873b0d09289e38794d8944b091c96681ce9447158482041638cd213040b14a0181325304035862d0c6a411c8718a010166039413982f702de0684014865d2289280604c904723b6101c1f093668c5b187c31646358c6a189c20342c594020b145138a23055a2892513c2bf0566289ab11c1f11d7913362c884ccac431c642fd561fa4865092858c43b231242c43e2561d865e0e7c96e561ba04a4abc1ec5619a402017a24dc6970539124e24d84930739585e282819eac2b0e94368933e80df044c03756138ca61a12b08c24118a5583e015954cac1b0e1c1c282f505de1ab2b05c02b03ea2e1c1bc90d4ac1301241e38364ac0f0f248a556058d0a15da60dc58f074a4b725f4c1c7045913de1d084f71e5109061208be901f6306aaf3c0692bcd42ce3f387e50eae1d848594be997d2023ab01c07d011d580601e9008abff4424a1a55fd9c86059aafdd10907b1) (q (ReplayFast.packedGroup 6 0x4f415080532da6497c02a89f91166286c50382251d79014e29f828d03c2014c02e818b05b3227444f8028854b04f405782d1054a0ae602c8a40854b02bc15080b3054a04f429f80a505a25b5413596c92d860a3415c82d906ba01541469449032602ccb6e435d915e229c448435987164e8a16cc65f047641cc261919d06620d741ad85e503660e64b6542b9851a197c92f82a1027a14fc05782d101660d1c5219077233a4cfc19142a5854204f429f80af05a202cc1468893054a197ca24819324be130c8ce88ab25c65b1c2848055068d0a9616880af027a224c29f828d263e430415290690c46015429c83312da10a9616880af027a430498f8893054204f429f80a52daa09acb6996c92d8602cc02a824f04765b74a9f80270996144ca6c8359126104f609e82a1854202bc16889eb06450a8639a8322827b02bc16882a10572297405996c32d925b5417982d1015e0a34152925f05420ae452c86972da60b6450e8a2d14be2984384813d00ba28fa34bc63d0c922942173c1950ab2078209ec9ef14ba27ec09e8a6085730a9434b96d504d65b24b6180b3279a063c02790bf2db90a8615280af05a25b5417996d32d925b0ca8983230e0e1cec510828d01660b6492f8a6f054228bc4f88a69149e29943dc813d14050a8616c8a6f0c8629b451889f314e204f402b89fe827b1a4411b866503520a0c9fa88430f6e21743d593dd027a0a82152d6c305a21a5c05796c905720a9417389f72a26291a4fbca6f057628c2173c2d1015e2834a898a10854b133c17389f7142a285c5098709054a3b824fbc9fd0b9227dc19149fd9d7a2fcc76e49f78c1a3b6a173cebd099e0a3432a82e717e63b742e487390d090b9e508873906450ae634b80af05a25b4cb6496c305723af41738655279a27f492489f7142127f650f8a0f044a3b6c531856f13f90b9e75e80b3051a0b9c50f8a0f044a280e02b89fc85cf51240cc82e713ef2fcc76e84f91db50b9e50a8a09142e280c50989f70c8a1c24173884327e90ae605782d12d86299c1469449032602ccb6182d1015e0ae4b6a826b2d925b7402a88b2854b0a9450647b98c7e19145394697815e1a5a3cac2830352073a34bc69701660c8c3dc93e70f291ee6399951308f51e5614686972da60b445c283a706464b0492f80b300ce5b5417996c914b612d439a805914a655c423f8057009e4c7c2bf8601087a02341c9941514523ff49c887b90f2a103451e4a298f722efc6eb469785a20a3434b80af27d2479436d873513d71ccc52d46978d2e0c8a3dcc05913d51a5eb6482d12daa09ac0578b452d860b64514806700b2013cb6094152da2063c3838a4b0d2e5b149e8885f0f7222cc14e56c5890612e451f56c180ce02cc01383832dba58360fe807a968b02cc8f293cd009e2d146d296c0945301645144a47945a5b3c52f4a439486291a5c2c0af17092906b628a40aba7297452c854713f52e16b6196d505e64732168d6d505e65b0c08491cd05a120ce4198b8485a304245d895d3070e01ec05982d106461cd408495d314a60e545d880672db2013cb6855d3851a0b44191873d0e6a2ec439d95d32c1a497cb6d8edd00b2015c2bf931f021a397ab6dc3a90b8d5836052960caba70b44191873d1762029439d95d32c1b4b04146810900ce01ec1c18057009e06ccb6d55d3ad925b4c16883230e7a1cd45d8873b2ba65834b6cc28d24be02ccb6196c905a20c8c39e87351762019c39d96d504d6063c0ca96d900aa5b72b06c59b03f9574e146925f03c602cc08496e100ce0e9cab8847f0c020e4c02c804f00ae15fc98f9415031e39ccae9810d1d7a3b549738f64aba739849458e34aae30e04ae942d182125b5417996c3239a0b445d8cbb1205b043408b8cac9763337c524c10b1bf90b46b6196d505e604248e680a501660a340338a4908f65b84b6f95710662010c0d9941500b20b445a296e3173f046c76e4b4580ce4794b6842d1821211ec5a284dd173e58340c78ed715ea0b445bf4b9f96e2114c5bf4b45968a2e7c2298bb0968b042423d902d1dae2d1457b502d82da090c0f1818f205a5832b71cedd021a3952b06cdf1021a3a32ab8d6c32daa0bcc0848a4906465b24ab8960d04d60a3492f8109239a02cc23d806700b2013c02b96e30c161cfc9e6818f2db95b8e9e788ff1572132c29c833528295b8691d925f096155c60848a492d865b5417991cd064609acb64828d2c1a497cab88109016611ec14691e520d24f3402c80570c461cfc29e860d157223fab06c067014a0bcc13580b3047601ec1c183852dae583402795ab282a5b441f5824f02e218daab8c0b300ce0a3492f9571031e013cb6ec24f014a08eca0a953f07260e546d296caaae30a3483493cd0c461cfc29e861100b2015c2bd4a4980ce0424059828d27d229249609571031e013ca0a4a4980ae5b5417996c302124734191872f0e660a349f48067014a5b7403d838314925b6ab6fced102363b9ab6ec3230e661cbc14696c32daa0bcc08491cd24be5b6e02c96d9a63e15fc47f56d787020e1425756d5851a0c72b69c28d05e20c72b68c28d20d250543118172ad9f0aec506550b809a0f14a85559182de067aab8c383072611e26aac10f1aa9294e1c395909457282451582bb14a51e763ce8ed4a20f0e041b24495a20e125425e554baabe) (ReplayFast.packedGroup 6 0x12ea1dcc0d1019a12ca160c64702f2091c9668520855f1ceca10405d97022e5c5a6827f055e01741608b31077225745cc84732c6e2f2a4aec3b905822cc402e8b97169a289c0ba86c380ee07ea1dccb9705822cc4320805d055e2e045a6827f172a114c5cc870f1dc23af41dc8ac112ba113c23684b516ea3b6476a82490ea2216436184250d1e4ba24aec95f12ba01dc0948051013206240fd43b9972e0ee42a2822917122e3c8218b2288a711cc84442e7810e023a160c05d29062e5a02ec2af17022e5c5a682c117322bfc5988a2f0e1e18ec525827f00ba19e49f8828d05ce45ec5c442e7a7ee15045608b8f036a0b9a02ec70f0c76292c422881d02ba2a545bc89db01662dd42298b8300ba1a2c8f98b3e96f305746e78a9495ff2e5c5a682c117321c3c157827f17962e5c1578a4b05822e645ca8b4d0e1e18ec13f8b79152a42045c482490f461f1c57f8ac100ae4fc257fc27f0a8a2e3c8218b2304522bfa840c243172e2d345c083b91582015c4ed8dcf885610a48cb8b7496f3292c0ae8b4c85832e545c0873105822dd423584be85832e5c5a68b8114961cc4160815d15290b0621294e716f10abe5c08b4d172e578c5cc8dcf14960abc1608b3f16621a8432d8b950e6242029f8c16113b5373e5cb8b4d1702578c5cc847327e202bc59882ab167e1a846e78b890772015c56050898e6242226e7c5c11b9d4fc65cb8b4d1702276cb0f8b3f05564fc4598561fabc62e64239823d0d42587ab1bc7070db616ec5ca561fabc62e642158b7508522abc32c8b790b8a19cc1ef9683080d578e16482c314962cc4a41c0af13b64fc605a842b16e9465e8cb8b7895ff0b7418d415782f2055a1dccb3102fa2e5c2a3863d0506426c5cc93f1048e055c3d387070f162e541dc90b7171e2c8c2f6948315fe16ec3095483972e151c598817d050618f412387a70f1608ac0e853f1a1362e640be854705060b0415582bf14962cfc57f91af164642dc3c6884d27ee1c1c5c08b9508e64222290c22527e10ee613d84c1035605f432582470f421e9c40a88110f1620f429084e1039642dc2c183b9045642e4a4185a6ab97012c1b453ef88364ca2905d20b0115406680c93ee944b192c0be8a24ab0f009405b5571805e4bea0dec671037a09caab1c56306e552268619488a9f717ec0de8600a9b30e8428285caa91b0e84b4153e7899614e419a8028a7bb163c30385fa8ee70fec2018772a7a31834ae5503d8c1a1b1c2e34619861e045c81e44e783ce3382271c4e30c32139a9d1c20f1ddd27f64fe906503da33728c2d29d23094e5e2c783a5079a2f0c8a28d35205d29ce945902e8c5729cc52943f997662ed43878b5e87330e7ca0183f907fe5094021836d071a0e6421f83612bd218ac31b537d8bd61d0a9b7d041281e4d3299dd0d326dd4c9e30392e28f5b1d842c187ad002240925dec3f91a6a52321b0c6730ce20d825ddc7e703c616b25b2cbbb177a1c3c5b253119a6a0fe48ae9298a54b097412c81588b5f16bc2df839ca51710f41cc838d2bc549ee9379688978b0d3c28c938d1789492602b80bca33b000496b505fa4aa417a27ec395066a0ccc1c584fd0aa259e431b51878cb2101a8bbc6c70d9a4512509c1f9279a42ac50989448b470df42d15153886a1ad422a44a389464c428a5c1ad0bb620da85bc1a90452072a83cc3b52d4941de1da942907a200048c35067888e0402824c067074658f2645c3c91db131d62c18b8698a7123c10386e10c013096021836f00bd2fce0f48ebc970b589495d4b4588260da2530ca5d0e1a2982539c39723e24882538c4b52b0d29b6033835e809b0134299836494d345dc1e74465879a1192533c3af081a123223ac37129591196236846508ea454a532c583216d11a61ff846894c70e84b0f83fd28051a7e34f925494b3163c25c84bf14a30f24304914a88df08d416f9019148111862378460949f1c649704a47852a1a0a521c2950e76584a4ded4fb1379290632382c3048d28f60cf93cc9463194ca104a2f860a1d04b248ee081ef03dc82440db81b64cea516c3df251120161f696368bab10341be83792c72201424585d507ae4a941a84a2988da101a50fc46b080d286e0f9928a942f281ca794a158a8649ea509c7091291284631d87950e121e3442693f4941f083c1e093a4904b16ec384894680670ecc2c188250fc21efc417875f0ec2083c7e19025010a08bc9d882e12bc2121c019869526f928261d985830f7e1d841078fc3204a021411793b10d1a0b84af0848700664df2503d0df2ac5280e13c8bca93ff03ecaf38c5293f7090461249f9894e0c0406c87030c62108a4fbc2e9018a1eaa4f8d6471d7d22ce1978335072a143c288860d116527ae35691449263185427c861291670cbc1c185cd0a210a76171829c915f339c76281e71cdd22ae0879664914f4c9c833489d8e7a185a449c1191fd9224607d808e8f7319c495a8acf19151ede07d8f3487370e6c9cb469780b215ea1aec1e72a910b460e995908573023c027808a854b41e4152811919790a96087907885430e0c1ca85ce853f0e848ad4053851a014c133831c827b0b9414f405d857a31d2029c13d0a7e4f3c09e80af014a0b441468053054a0e241c1805d03660ae202ec2d1014a02bc09e805300ba0154520405d851a5b0c16880a5015e))))) (q (q (q (ReplayFast.packedGroup 6 0xd6430a4a958522009c54a81a32a3d414619a83310a72096c828499b866a0cc44cd909f11bd264e19a83311282427c465431f8b6620a419a8331131614d429c85eb04b6099c4c9831f0e1a24fa863c3310a7e0cd428795190f52431cb0f85350bd620a419783732af5587e1978331132e151c4c5956312a5431e3d495190a1e14fc414961f132e4ddc4cc88d70e120a44863899aac3f0cd41988535066a0cc484f85eb11b6237438488de8f5314fc19a83310f5214e412d889696f3237438588de8f5314fc41c95190a1e0cbc013891f2c3e16ec2d9906f0c9e067c47b88d716f205e43d48940ac3f14fc28788291332587c4cd870b209e2502b0fc50f0a7e0ccc198897d208a503c4428965084e25ccac4c4970835546629f850f066a0cc44ca853904b65464ac4551baa362672287c50f0a7e0e541c186812c3d58de2a188d8ac3f143cac4c99d0cee20a2525c66f0d364512287ca4b0a1e562402d9532948309d45205589a7da292e287853f065e0cc4525854306e62542525c53f065e0cc41b988cc8f530afc744450f8b6e1ea429f85d1066a0cbc01286151496143c32f865d2b1251acaf1c05901795626414867711b551ae2a28958949716dc28a87a90a7e1744a6b85b310520cbc525835928d64fc448982251d7d51aea278289218d292e3d485b7289e14fc2e885b3105217c452593f10a8a268ca3589a48f5316cc41490992b12016c3d455899052016cabd557dab52340c67981e519951ea64ac895b0e1e1ea449b557b92b2256c384895e98c70cbc1988c510a32318a489c91312094fc69f888dc8ba30cd419780270ba21944287553392a215044ac551b8a8a2362a8cc3950706425c34186510b8d53ae1978ee4a6ef4ddc4cc54d791fa23dc2a288c4a9070cbc775546b8e1625129f8c8cb0e1e236a9bbc9970e1e2502993c93712b21c3c4ad530d9342267438689429e2b0cbc7684d49933e2674387894299b72684386899c972b2684385899e90530cc44148efe9263102490148299e1620a449883af1662435a498c32f10523e5c1d783d10fce1d5c7708b312be520a678a882919860cbc68e8d3710aa1f943b09627195203ec4988d4107e63522498cb951d9e3c54986839507060cbc1988ee106460c3c086889b11d224dc2398cdb06e61734150932712612e567678ee106460c3c49e48299e2a20a46548b952af634da414cb9507064864a2e911502460be425e8828972b3c541978d1d1a820fcc5ca8ca91a934c34197833301f612fc4b084070cb219741504b959e2a0e4c1c58add1a9234dc25f8b94a61b4ddc98653bf822e4d5a9bbd37703c63b3c770830f022e01cc3ad87790eba43a400d838b045e081c045812b22514dde78a8ee1004a3b3c191830f126e016443c893d097a12fca2e8cc3021a226c2368939017a10ac8e18944a61b023c78acf151e154b3611589570ad6236215ac077124e226c15e82b52d42245a82fc393004a226c167905f128d43e648b82b7124d3c5678a8ecea10b421447482b3122d421615682ab11c50aee84288e3124a0aec48a5085a10a239c1668932a10b0acc15b89009e2b4b349bb8f150c2e184c2e990851dc109be338826b04de19bc87c5085861e0c8c49b90850ae2155c2b6893f119625044a292e9a9d620f278acee106460c3c9df92e91136046c78a52e9a77e4ba41d7937707a61f943ed87e70fea0c8c770830f126e0e541c1807711d24c344a385cf059a133c2b18917181a20e40578001128a21e42148352a61b042435781211e2a4c3470753bfa5d20ebc9bb83d30fda43a41918ee1024e0c3c49b839307060cbc198807b1136078c2dd9379045e251c23f82bd059e0fb485589172ae2470c1b98949128a14fc50853779dc20c8c18789428d1f1a3c0b152e986623bfa685cd0b25f14b361978ef0a3f70cc41978372a3e7251c49282ab1265465e4a68da510f545ee32b8508a24f109c4445089884a10ac43f42bd9136249c15e8946a1030f2c03484452d75410e0c780289b9f010cac44cdb9d9e079466d4d4d80d61104af74be3876e00dc09c8081179747ec8944b9988ee02d423e4b97818254cc05b437789f2141468b84cf1a620ddc6518b971a760fccabe833a972f0ed499787e70fca1f443b0833f00024aac040951919790dde27c8be509e2140c5f184cf0a0a0ddc69d8d3500d234c45cb803d09f2141468b8be509e2140c5f184cf06ee34ec69a83a500d20cac3f387e50fa21f6c19f833b00020fb45cc8d4d1796349419883c7224e47241ce8cbd24221604a358d42979713e46a683ed0a0a140c1a785f914660dcc6a1842521fe4a9c343893117212e6601e83a500d234c4af7902f1a4a0dcc1d790ff06a61a1c2128958972f215496c8d252bde35321bbcd171a62113c1f9833b0faa414c81b87e907ae0f446a1837708ae042494082a4972b4efc9974b8f883a506c8914b89a9f641cc2fd4b838ce219b455e4b798e5e291a5bac44327052d362229382967f3cdc9d18db496633b840f58ece9647099c29c909295ff49ec1d0834895831c243468b82952b1ccc525c2892a35186e0bd85a10c86151c9fb884b108a204440e84e10c364dda019c03329e51a8635086dc9227244c38789108dcf1b9c01194c0807f01ac01f94d6945f15449c649db87c2101a4aec0cd0602127c0aa90712432) (ReplayFast.packedGroup 6 0x7441978eed0d6e24f451e80eb102622e2075c927065e03aa51ec393004a04143ca8100942728f4387870d134d0a8e50981d1054613940128109072604141978dff065e287e0868ed09427139408483231052009405f8659142611ac49e859d0cde1a6c4fd9144942713940848025017e266e32c832f0666101a151c65b0545229619a832f2855223e19a832f0ca2158428444e5905213941978f2690db25844c2842b084a22046d2896e8b3b262438689848ad30cbc198856d06e5139619181d110520cd419784e50ad214441938657187115a6452888f064624fc2b48a1f128d15a60e8832f1dda0c8c2d0856911d115ce21588788ad3139444781d1040913961918a13127e05d443688a5111e0744414832f06520cc456989470c86266c77686b70d6216842ce8f611892312c4748569128a24f423689390ae6065446585471eca13944a08557126d139626084e5101a3b543a983af07ba4ab22b9c93f02ea0cd40138331122e06849f590a10f4e25044088541098213922b4cad31336284c45283930706009c2b484770ca6470c86481a08ad30c8c50988a5111e00942368573107215a22b9c0270ae6554a4cdc323142620a46a48cdb2386266a66dc02727ad2b4e452888f0646287a509c8a5111e0c8c5098a1f88e624f2509c32303a220a461c8947065e3bb435b83351eca14243288677128915ce2b98936933720a40138c39126e15cc0d048a5933622924f8c333066256224cdc82903a20cbc77686b51dcd22960e886db114922de17f85f12235229625f89869143197c288489986263af244ac653080d223e44784bf1149223e191889b10520e4c197801b0716009445a88a111621c3445288b7115a19bc110900f0d3627ec0458101111e4514806865b113222541558e21025e3672450c8a50646226c45a943b10e211ac450839307060ccc198915704ba448c21388a2916b20a41c98383004a22d423f870f116228c4b294905884e25d243bc99d13421c244cf482585e2560a409c49f09791e5624f90708d030cd4198899a89c726342d0899e89bf0cbc776435995a6263218fc9f11dd90ad62148876851726144c48709130d094e443842b12cd07461918cdb16f20a2c0e1832f03a223a41ac82531da207947344253804e508a0e8c1d103f62de4129828b063e166c0ba819b127e138c409878d0d02241415a879512890ad61ca82b50706094c0cd85c71072155426f468184a6066c1ca82b50706171c20884df96f2094c0cd893f05160c7c0ba859b09c62504409878d2386251414192f688230cd419885ed20010ad65bc8a1e84a7074414581c3004e420c14581c310520e541c1802704a6068426f85b70d023522129c1fb03a32de44a18b79051620a412981d1122d094e2db893f0b7607e4197817d056a3a220e8cb790b76251c2db893f0c8607e4145831f10520cbc19893cd1426209449382370d2224f40e88301093e15bc4fc8abb0ba6181c49d894102c63e142088f9e83a3249c1c9832f004a22e40838077057a226c075c0eb1c4107360e88253039923d647a817902f6247266dc32f1d7d30e649b8c390ace35225bcc32f16f23afa61cc5630ac24c9a5bcc31910512a564c3870b13111ea63d489868c97009405e4569a08a02f226fc02709f20682145c5690516193c336839507060cd4197833300420e2c01290212386432c12b8af329b50a2e5bc856905160d6418f859b072a0e0c19a832f06660cc461c8a950442400c17f85cb0aee4b848d796a109be260c24b8975084a231c4b344df931e265c4978923098209d4155864b09bd2a56414835916f230e454a8cdb11b615c44ac4cdb8e1a237c2b8895e952b0e541c185cb152a267261ccb790ad220a42d98cdb0ad20d645bc8829065e0ccc337869b213a0c6461c4b7986460d6446589430ae224da50fc5bb1285231e32c8a1e8ad30c8c1ac88290ad2231a51ec9a50e16268a463c32306b220a49f888d90ada2332145c32306b220a4197801b07160a2c46588c7147a2de446c88d30c0e4d2459f4a3d85162364414835906460a2c4658f15065e009c2dd85b3118a28f476882bf11913c5646388cb065e006c1c593f111b61c3446988df11b2403c3038b3f81160a82412c945129220944a14a958e1e1c344d385bb1341239e41487a90e1e1c2c9a489a48adf20a44a389450e1225249a4893c85170c8c1ac8829051615a62b48d490ae24c9a2b4c395070615bc2b485c6856b251c03b82bd20be284c48b42a19af64e8c75f428b90520d641918335065e006c1c58331051642ac41882f901163c541898943120a252430390a1167e176c4a0428ba0a20a2c414835906460a8419782b51da242141898926856b20a41978ed106260ad2150c32f03f655f454a82a111d223f4145870d120642ac47390851da141460ee83589e4f0c4c18c8f2685430e541c185cd0aca0a8254ac395070615bc2b485ca9327109449c47a98e1e26123a8c8890e1e21e226fc4df10261d44124450f884a24ea1acd483063f0cd4198853f0a1e54643d490c70b7616cc4c9831f06b2151c4a9909f1199264e19a832f004e0cc44cb898f11fa14d484f85ed11b6067c488817b044a39ea1acd519218e143c29f833506620c7c2a383591326266e2f585349327016c46b43598b6616ec414899b0e1a264c82888d7152a)) (q (ReplayFast.packedGroup 6 0x226a061c053018a25248e18945127a065c44d82771276030c24f88b902b621e4059899281870314199833500a62524108906b124e08dc8e189450c7620a449e8197057a19bc11d91450d1628f43328d4901d609f445c856f060216740a985f10bd6055443c891326ee030c14282e3035a1ecc25d8859089e1b142cd80fa84fb03148e1893d032e226c1c9838302b621e4059847f097509de1998053018a25248e1893d032e226c198849713f23ff445c815b10f1084606291c3127a065c1c983830cc25b320cbc0c500a6252405a8939128a27c4287417b832e0c9a09ec7a50279014e0bd80c51052014c38483231289014e414817b0dc20a2c06289471346084413b896b00a609ee215888a80a70e4c1c58053077212f213bc6e113f603144a382110cc20c84123c395072609ac17789ea842305ec41486e110ee084412385712af5091e414817b0dc2091a108c17b10521b841088247a3f655ea108c8dd02f6268c492864104f220a437088770a7e08444c8817d2af6155c4cc84c125ee1e143c38815101e20f427085d30b36184a108c17b10521b8443b85632af505ee063817b130608444b391c304ee2494326904f26ce14fc123895a84ef05ec4c1821112ce1914063904f26ce14fc4ab824791ca156c414899f0cce1a34490898d11b2265411a827702fa130413d8da512ea0f6c3a987a1101a091c35b84e084f70fb4325417b818e1a240bd4275929e08444a5417b818e544c4a740c7818a250c2b48936818b20a406286e10e16284c5ca856912b503161828829018a269c0bd8d49134609d44c880c70a7e15043409376818f03144d3882902f61ea418289a304fe09d44c8932713e225e46a4832f0662031c2f8827b1226206c3c68429084a0dcc445896b0ae202cc9f8892502fa42da063c0c5134e20a40bd87a9060a268c13f827513224c9c4f889791a920cbc198924b126610a42128373111625ac2ab857101664ddc9f880c7124909ee6a485d30be217ac4899377035a20da13ac829060a05ec993817b10520c146a4832f0662558a0bdc0c502f6256c2b391fa82f703140bd899e8423009451896130426433a0bdc0c502f615b44ad417b818a269c0bd89991072256c47289251322009c46e81a1142905ee2aa868082c715b4a0740c78a8606ac1558a24818b20a440980c502c6031c54a89830e0218848648210818f058c40980c505be05ec13a85690822257c4f887010c421a2c3539421219223344a5895110f62534494895304f606ac32280c70cd60f6c11b82db26c109d60bd8829066a0cc45ca8967131a27c4801864512ae25d44ca88e50cd60f6cb1b84c111b2470c490823502fa29043d087a70ea6204435884e082f720a4328942104ea2e544b3888713e224120b1c813018a20a40bd827d05be0a740b18b950ad2257a0b1c39507160cc44f887952692139434582b902c641d413a85fe85730e2c8fd85690ab6501a0b1c5d312ae23344a58951129a24a42f5864507b608dc0b18952853b23944af84e50c4243244ab427d84fa20a20bdc813018a20a40bd827d952a260c9f6821184fa08444bd827584ea0a7213ec9830ada253a108c4cf11a6009c41c86810342246c50a897c82f7204c062827d27da204c062827d0422078c14e82c70ad20ae429f855502f6242c46a827b0582470c48e417b8c8616840bd42df865e0ccc3298213116a101a0bdc8cd120e254c113827b035205ec26092c68573204c13e821103c6031414e856910722544163895f119a241c48c868104f60b042a18952853b42642b085d084fb03144148b95121e23044f889750cd6032413e898d0ca250840af888684fb255c47288d9238609ec0d4892102fa11ba108c813018a15a444f8813018a15a400d838b0116084447642758b6e223a109c32f066611b444a41a7866a0cc44a990a111990316414870f116203140d3892e842301dc04741a7a156284a062c8e710520c143878691056203143a881a704ea02bc49141a79052084c3d48305142627446a483350662069c80182ff042223f4075821f223603ec30a85b70d2d08464148a13060a352445b93f104563af20d3c213046e230c16f8305066a0e2c198891304fa23f4113829d0f761ef43c98211034e06b429e937684231dac09a82108427230c16f8a13060a35241c585d30bd617c49bb8913035a09f447e8227053a1e3c109427d80ee0ae2062c237060a20a438787a91426274447388c305be352413e80c512ba1dac55d85eb0be24ddc0d689129577069c4148335066214f49bb81ad0356244c9f882ff223527464148d49066a0cc4334866b26ee25dc2f5853d092e099c382495d90521c3c47388c305620b7c3dd906291cf20a450987a9060a352418088e7093e2aec2f89377122606b4180849f10521c3c3ca892f056208dc47385f1163a0cc44fc8abb175a25dc4e8895d10521c3c893896893a302c405a888913a2248c0639018902720a4387881315a605844444ad3821220a440987a9142628f4387859d02ba230a409c109004a204c51891c3017d204e08480252ca51676180969089cb0c04a0242a3884e2532075c2a301d613940848025017e28c405b42a3a38603aa0e8c59d127903ae2728109064620a41518b79128a251c3848949127a28f480684e502120c8c1518b79128e20a44a287091292) (q (ReplayFast.packedGroup 6 0xcc42ce909f06b1084619a832f22f507462b382208333009411087a503320ab4108882903a2260c2b681631072578a108c1990422260a16dc7870a8e150c4cb41cd8cae0732108c221033201643958210855b0c8c397819904420164108c7a50aa9080e43888b10852228a0ccc221004a01643d380b9042220440cc823b00ee0ab412f824d04050ab6408956d033201dc23982110e625a8411d833124be0d64156917711210ab619092b518fa31b48688be484232044110956d03321e9c02c87a5004a20a405c845306464c320ccc0250332088402c87a70171073619a832f0a110666408822100b202d49f287350e5a15cc9f2872d0e6a1cc438388110cb602d4239822100b21e94197802706660cc40cc82110d421b7416d868b06e612e429f805b01f6120c44884fd22460974134826d20d2086c0ba819f10163af415686eb10c2211c3c481cd11b6233c13f83f50cf113f6241853f004e1c1c05a823b07260e2c259885902ea067c27e821f0f2a202e966880a8f2b0b6c75e82ad0dd621843c481cd0f2921669f4812121851e5646d9089119d066611d8395070645dc2e5825f289213e40cc8795189a0c3c6214811902211cc1108059004a266c05e4573927215cc4a2481d865e0cc41b9805b0aed204e19a832f2a792046110880f804a203602c80b68f4b08841978331101a1e941328257215e01649e4863508d6138a406c22100b219bc34d84a30c95191e8fd8220840745dc10143db89f20f6a16cc647128e0b6448b46478c8e249415f89008c8f0b1c32342d785ae3b523e5c327114a513a3e4c73d0ad11f1e4788875084e23ba3dec261048d1eee0638e728d83262445e848912dd1afe08d93628a8b0e4c1c5853d0951128e19a83330f750b6612182cd0c8d061e31d827f030e19e2164c077112109d632b8a4a8443253c4ab8221119a069c16c895904ea1c1c39e87310e4a24dc4ad895f0d1a0b242b281b18546128c0d8890684eb088446682d912b227ec41480c312b609d449b870d12be292c32c87bc85b31cdc9f642a381861c1c31d8335065e0ccc42f881d0546252c32e840720ae113c2cd86be83630b8434680c30e0e0ccc19893df03621ba2164c2e10d1a09fc06187070cea0ccc19889512a6618f4421881510ba452c9ef86e9120e06c624185d3083606c44a68489117509d63988322844309d44ac82c905b215144ad8731105253bc386822912be0884483454584ea25644a883330662030c383873d0e4a4fdc49b895f108608a440a885d120e4f7c208848312a6106ca88938085b320344ad80c30c761c1c39e8725126e257c114822b0d1a0b8448388ed082216dc4a987010a8a24649fa82c309d2289c42194d510ba160c37442c984ea25641418027003600943e5880d12b6030c39e8725126e257c16482d90f7a0c6e19783330cba28a2164c2e10d1a030c383863b066a0cbc164831b0f921f1c423881d0cf22b04360853f1296166c82b480d93f61cc432b88291496257c38694ee8f9709d44ac8951101a1f2c3d3895a8f970a0c013801b004a030c383873d0e4a4fdc49b895f109a426c17087cb12320c6c05a82c905b1203613a89590f7b252c151c4250856465a13ac33306621cdc13a80c312b650ec810887b04ba448c15145098b66158c284455f866a0cc42af47bb8476196c31b47b98d36193c8cd42ad926a0ab448142db85c20b6c49a463d8c7a150433c47a984be09ac18e47a7865e0ccc46347a58cb2292a0bcc1c3004e067419a832f018e195c28885b3124205e447d4795866a0ccc34483590ce2199c32b906c8ccf0cd419886670a691e4e4d0878f8bb626523c3c98f0a8a262a2abc32f0662155c1b94753865e0cc430683728ea3236c2a088d48e730cbc1998661080d1c060cd86648d8b0e541c185c724be1732358c0fb1b351a9e07d8cf28d2f00b49124689aa362652236c46d23e5199e1ca802100360e2c012833129f64f9c2fd4665866a0cbc450464d866a0ccc11d95428c8f23a416188e288db11b487c46458cda19bc3a045d1827a25d22cec59d133916864c78883085225c22cec9950a8226322b8cec3041e35fa2afc1b50abe14e22b7c961110210ac4c244e192de13844b045698e721c9c2aac53d09c72204271896e8a7b0e4c199838b0662106c287d12301b212ba272c6470c76248a271c429130913862138880898354cc4a944a38bb64bb2062c0c50186251a029c0c300a6269a237c4e311f511b616182b112290a161328284848f0bd412343db8b2640f2190c66d0f710bbe1d4941085c7010caa542df858e2c9a160c3b719a90af627f8f2885730e8495941d5842e0752155c3e5094501361e2804c81871abc061429da64621a2145c3bb2379011e1c29270808b011c022428584ba557213ec387249909de087926684ab0e7cb1a4237896a42c2108c66d29c9065e196951482ff046ca3f413d8852221a061c3230185031e47a88d5119205fc46240c3818e031449e84bd018a251449e80c3122e09e411a80531292125c24f893b1172065c4938691056e04f42148878832f032406289450cca20a46a4805312920cd419986a720d6492c38085d30bd6244c9bb82e9035a095440c92eb084a24fc32e8938827b03140298949128a24f424b893b093e04f40588992827b031445c89450186245c13c8647027a) (ReplayFast.packedGroup 6 0x74429f8335066242842608959085a257c0d3805301d61c1c4ad868d129e1cf40d88936854715bc0e8853f12ae014c0758707066223344ac946b0a8e254c4a884110d024e34483895f0ba61824175821112b61a341518abe8adf255c02980eb06531cdc4a742c980a6520a15ac11703ee01ca0e8c2c90ade15cc029832f06660cc420d82b503a20ccc198841b129a255c02980eb065e182c41183d30fca0ca42068f2a856b255c02980eb129e1cc439b872505690ca6029832f12ae03ac3068eed10de1c1c194894f0e621cdc392873d12b625644af89370c761214170830f26364cca2b9c2c900a60cbc19983311f1e543c7bf456f8592113c25c894e8acf014c1978d8d09130a8480b446d8452251215ac73d00a603ac38382b4885b255c029842d01d50b264ab805301d60b24216c725129d0b26241895700a603ac38385450e621cdc39e82b592be256c4ac893704a718ec15a4221854254ba0e8d5111f09066602980eb065e3ccc3058f3682fb1e4c487413d8d924512062c13d1339030e029832f2c21014e2b380530332074406282210e8a0b2432382530cf60e0c1ca817d0b8e1914199833119024514377841b09c20cd40cc8053018a191c129867b06660744110874520d60b241c1839502fa171c1c9832f080e2e640618edc8443122416486470332014c06282530cf619d41c1839502fa07442e3832f06660e2c19887210ade0fb420384b5044203ec2ad85fb104611b41e887e70fca1fa43e887610fc60cf42168001010236fc2068dd888db0cc4236456f8ace074444381d112ce109c2ce448983a2260c2b786470332014c06282530cf6074419783330662122420d84b5080e259a244c0530912088402c893b02be21fa244c19900a60314129872107260e2c095840909660b243238383072a05f40e885c70662088407d855b00b217ec2b984891f823fdc7ec8dd90f1e4cf22b9c0531292057c446456f8ade15cc2cec19900a603141648383072a05f40e885c706660cc41f9859d083612d407d8fb91fa24bd46e9459d83a225d22b9c3ed02560b24323819900a60314129867b07060e540be81d10b8e19141c98335066600943a2847720d6041c1f98c8d1caa451437781331fd115be0e8822100b2109c44342c98ace05f40e8819908de0ccc198864700a6031412982c922460e5433d864504ca451420d86ef07160cbc06c911f080e0e0c2e3889100ee530a164c2c903a2014c4a142c983a2221c12981d112ea058421389830592084c4b34569875e4d4a129c1d10332014c06282530e8114267e38ddf1fe658ec7ef42c9915a074632381d10ada08820e8c32f066208841b9822100b605f40cc8053018a1c1c1c9838306660cc430681d10592142402c841b112212e423f80770f8e15a42d0856f12d624e44b4861b119d15be844842712ed15a643e8889084a21fa284c1d110d90b260e8886d0ad2120c0e8819900a60314110860d01f6182c29f805b02fa009c39284b50a120b240cf83f30ade0f643f387e50fa21d842b98ebd1ea63a0450d8f508ae70cc42b990351f723fc48198dd28ae70cc46b78eb320663a7a2b7cfd31fa23d14a6e8ea68ad307441108025246514260be819900a60314383896b1272258c4b4896d0c860ad613f867910b64f7a0e8c22100b2066402980c50c1a016c0be832f004e0ccc01281d1080e1ce40d091db0592031c16c8e6683a3088419880590332014c062860d01f6182c19981d10e8612d420d85090ade15cc2b48037056a3ec22b9c2b51b9915be15a8fda8ad349841988569056b087c2b88911056a24222b4d1211f6114260cc8053018a183407d83ed0c160cc441183d128b61f9400087db0a12590c0008ec72c363c6a284c3311afa17e46c144e5ac864aac6f9446d9fb23ebc56e8dca83a3066402980c50c1a0e4c1c1872508fa049c448417d8c8e05f42b1822082fb191c0be81d104a7066402980c504421d244ce805913e217420bec6470332014c06281d10e81030e029819908d9014e02984e5018608840be80590ad1014e0cc817d0442014c0128253101a0e0c1ca819900a615bc32e85c702fa094c27280c30a121cfc8b6846f1dba42ac15d456f8332014c0be84e50186142439f866f07260e0c19783330662101c23e80b113f64514377841b09c5142627280c302fa014c0cc839507260e0c19783330cda194c39187bd080e11f409189fb22c24512272c17d0332261a13dc3330662129c20d425387260e0c125c0b508fa1ce20bec05302fa19840cc825282fb544c490819900a6290c110951304f605f44ce80c30e0e0cbc19883730a7e280a0bec19900a6290c110832f06620dcc02d951304f6030c38384e50a7e016416782cd064242bc125827902f9092e0cc8395070622c447e831b00ee171c448417d8cf221143d1824b0a1210a4438817d10e5142646888a302fb05f418d85a084f70cc402c8a430666268c445842912f20c8489142538f7a453a029c50900a606642b3827b04a6030a2b3c0590441142683d805284f709ec4d144fd855a3c72193c32f0f95094e394856e848f0cbca2783270f75014e123819904420164029873d0e76094a229c02508a5094e129899c84f709ec4b54453a29e02f2123c22100b2091c2b7432184ba45a2123c199052a0094a6580bd0caa091c18e42ad866a)))) (q (q (ReplayFast.packedGroup 6 0x69c02d8053065e3bb401381e3085a0b62062c0c3034e03142af8994818b038406181a7018a15444ca40c5818a031c2378274818f014c1978eed018a009c0cf80c70cb641a44c1828d0f4e073443a88ef085623f2063c0c5004e067c029832f018e39a2070c0c500a603ac19a832f06620744193835909fa038462f824708de14d433386ed0945038606180c511ee0ab40bc40c5a2da069c02c9587018a0cbc0298331034e3dfc06181e301c234440ad87550fb63cb43ad87790eba1f0c62a815700b2090c075839301263b541a88117061e102420682d32252080c7c7829b025612d4a3b415bab3201ca070c33100a60cbc7bf80eb072a02347968dab260a2b743ef8f8f0ed20a2c8198f94818b038438081a7103a19c402c80c500ee055c198899d110e22b4214815b12ea5a6446040c580a603ac1978331018a343c0ab81b107623e0c25a916d1f02046445641b180a60cbc19883d103571f9c3ab8187856a3d82062c3af034e016406183d10fca1f6c062835082af08ec1c9838310da04f412540e183c6030c029832f06623e1c7c983af01c234640ab8355000243520abc32f00a60cc496a8f8681c30cbc19880531f0e03ac1ca808d1e6a36cc01b8add2c363e841458fa6818708140d8805301d6030c30682c8818706c40ab80c300a603ac1ca8383066a0ccc2e3865f0356193434586c505121d04835899f128624b4158815701c2014c0758707133a267c0c389428357097c3624157818608ec28a805301d60cbc10281b122ee097c62f93e90c1a13e40ab96a10aed030e10280c30356014c07586d1065208448bb87a92a9d0846197846c8357069c01287a72bc5030e0d581090186014c075832f0662084403b82050362094c3068f911f0a4eec68b42538356084410281b100a60cbc7758383072a171c27c86c2842308140d3805301d600940ab805b289e0164459865d01790816029832f01c23bb20d8c1b1018614540d3821100b616dca6b41ab901e069a0ccc3950706196432e85c682f70cbc1988373034d03860d3832f06620384ab180e10b36030c02980eb0e0e267447d8701124205eca8d81991026280c4cf8921059e081445641998b3603844ce80c311f61c040bd951b11b206ac490805301d61c1c928884b0f1609e40ba81ce82f7069c197856b02f5038618f805301d6094c305832f0662038475e8f2b09be13043f387e50eae1d8415a8cf3011a159a070c1a700b2094c02980eb0c16030c1708307033203842cd81a700b209ec1878053065e0cc44a28879174608bc2148f7f1b5659343cb427b811a0c3c3cf40e180a603ac129860b034e016417080c3060e06642c183310b36024c0d886690e0e0cbc7b08c491daa14742608a1717461fb43f290e9106a1f6c9d885e1141236740468d03252e44f40704199834e016c0cc805301d6176c16d8725040e014c075832f00360e2c3a184e304f62cfa183c0530f9203aa170c1a700b2094c02980eb0c16016c1978f691f2a13043f690e90eda1f241704253834e016c0d8859b01861454029832f06623d9479984111f2218442e982e10a5506660d8851500a603ac1ca832f0716094c0cc8f651ed2182c2fd871d1305066612986af0362166c0618515034e014c07587070662101c18f805b0e361ccc0cc82e101262e8c1e9830b060e1f9c3f690cd21d2169c2d5822d0b0e20f440a88191086218c31e86e91349101e02980eb072a0cbc1c58f9118aa3e5430585fb0dda1c7c85584a317f6250a129c6af0186285c129431f8a2a0c7a09ec05301d60cbc1998659027a101a236c63510d90b860d882e108da236a170c05301d61c1c170893f25d2232a170c1ad00a603ac383822904fe235431e94e9106d094e02994ea81c30b84346805301d61c1c375825310c22224070876a89bf014c1978f2c8983014c197833125b20f4c1d78f888823014c0758727060a166c1ca832f07160cc47c286111f223ccc30283af040e4ee41e9431f903a069a16dc8df04522522061c1a7004e078c061815704ea016c16cc19f03990aee1418e7b054707b4744428383e62fca0e6c053065e0734768427580a6137a0e6c053065e07cc73441cb83da3b420d8c515034e0b6c02d875082f3014c1978fa51eca07b4799415780a603ac1ca8383065e173c2e596110c1218348bb8c6318bd030e0f181a700a603ac1ca838302ae06c40ab82a30386078c0d3805301d60cbc19981cd0d8e030ca8d958109f2317c9c140c380a603ac36381a7039a078c19783332886030c84e825f180e4fa40bc41b18ea617320abc1e3085a26740f182a30386055ca278175082210b40d881ab00a603ac383828303961e3442686790c7e18ec15d827512ce02cc3d385548577078c029832f12d61ce4960831e8397078c0e18327085a072c29092cd121e250c178914e82af078c21681b105460cbc40996970cca055c16c96bf0575055e02980eb0e0e26740ab892088230cd419786272b021442151c1e305461044216c1a700b6158c1934411834e016c46c42a38546078c0d3805301d60e541c1832f0652173446c856b18ba317c8bb4329834e014c3a980ea8547069c02980eb03621d4c108d51b03a3016c0d341b18a7e078c0d3805b064d069e4ab805301d60ca44ab833506620a8c85081d10a7e13040d385b30421069e15189570386) (ReplayFast.packedGroup 6 0x168635792a08b3b4a1c708458da47a00a22c4c4891b6915ee2bd8459086610dc1ce83c925be356a2bdc11b1aa915ce64591ce8673133c19c95cd2db50deea48837b051a4fa22b7c12b025e4af472b456b80ca4a522b3c58906fd158e338866d0af5157e26f844c8aaf180404396d68aab131c06d401b8036410a01fc01b007d154e00d90808aa3006c2d74461803611820ddc01b0375036e00d80da8a8b006c536414b8036052a0d7c01b035d032e00d80ca8a7b006ca0a41b3803606ca295c01b205d0d7e00d835e8a4b006c8f744938036124a290c01b1835147e00d920e89fb006ca3e44f580364e82274c01b2391138e00d85f4814f006c05344e1803643ca26fc01b0d39130600d92dc8947006c90a44a1803649fa238c01b204511be00d84a088db006c803439d80360e72051c01b0145062600d81888053006c014446986e2077402f84ff069602cc63c446587da0a7a22ac6f30971114e1d7966b0b5a56f2216c3f3067510460fd85ca85eb006c30383a5205e4a2c17a440790aa135ca8e4237846e11e21cac31115d1028601b83b507a64b943f282070ec21f6c93493050256145408081030bfa028483543938b0258ca1c5d12f0b190e0e41f87e48517163c145435989aa54741e9428b8c120a2a156c4d7038e0ab219ac6ab05510cce28c81c715a10cc630691a8865f0fa49c1432980360d341cf83cd00d20d241a384f308ca11a45de43278036163c1d4902f0c0e0f340338c1b05a64a2c29296db23525aac9ee431f8de62e2218dd21f24150bb617686d6861710ec9614307a5821004093928522490bd60fd92ca85cf0c4411942e1a09a10040939125236e095216dcc0d25f6192428f42d9823a3f92169c01b0b1e0f3403483a514e646c2164c6bd0b4e107c94e42ad8b56001c161823284f7189422642758fea1172132c01b21b5098e3ff879a836b06d42a9907284c3460c1a44253896202d491d42518b224714b4a424b951229d41148a7e848f57e40af815d135d090e32e84708447049c960806708820732109d6090a4e309a108cf47011a3654258928702423862102c6b5040a0fb410885a706f20df41ea917508a9084641590df206e1fb4a288454840b48ec267951d07b1080e79880fb1b290746189810d146d073600d80992366040424d8159254a033406b91db04a202da0bec17d037d06e60dc81bf811a358a0dcce6d03635a3c56e812b025e39c495e8de4834f0664b478e6c833304ac097956a82fb02640908e6d2d1e04ac09c90671ce105ee0bd8cc51cda03ec6b183b507a61fb43f290e90ec2399c73a8e650eda07f410793ad1cee379465c96271cd505ee0bd817d1ced05ee0bd8e6c82fb00b40368e6d02fa3a3c07d954d1ac505f60168e6502b6006c1d290d52a9a0ec46b18e71087640ba0bdc02d1cca0ecc0bcd0d502b707ac7334157a55e5a8a044c01b0246110404c9255093644541d3921508fa022424e92a52b42056209ec3a523d103ae01684011cd10386886808e818f006c0dc81bf0051031600d88e12cfa1c0a061d31f20e62af2029c10b2189009e02081c0804b4df43a4402186da4d7200dc05301d600840138737034e1cec02c88870036084c4a181611159006e00d805301d600840138737034e0164443842712cd006e02980eb0042009c39b83950e420e2c0d3832f06620dcc2ad85fb0cf6009433683930666006c06196992246099413691450d5a08740be808b1f1236d497a8f9481870084013805301d61cdc4ba40278042069c0bd856d1305009601081a700a603ac1ca832f07161c64395872d0a8a14f4012855b0bf6009c130826318c231640be86c1010e088a013c021034e014c075872d0e3214f4336813d00b21382012c05301d6008439687190a7a193c33680250d0e138412b813c804b01640d34021834e0e541c1832f0662009c01280210186171c2a8837281870084013805301d60cd419886090c1a14d2010c0250042009c0d3805301d6030c3a987488187009c0d3805301d61d4c06181a700b222144cb8021004a014c075874113e210a44b94025818600944be80c3004a265c013805301d60cbc3d3961112ca45dc339842512e50096013805301d60cbc338961122ed008602980eb0042009c36887350f5208448bb4021834e014c07580c50e4e055c010805b0d1100860628383072a009c02980eb0e4e171c06380e105ea19bc19a802100360094198853527ce1bb4131815a82af03141c18395004e014c07587270b8e031c07082f50cde0cd4197833118ba055c29a86ed02b745140cc914308a5055e013805301d6031439380c705ea030c19a83331332247c0ab82b7228624ac835819908a5055e061899700a603ac3838027018a1c9c063891f24a221143d18279133218ec12440e1804e166c06181a700a603ac3838335066614fc27a855120d6265c4cc891f12561a4415b84e8818b069c02c802700a603ac06280c70c1a05ea063c2890d890316013805301d60e541c180250c9605ec30685c70e7e0c6c05b4027834e03142ab8053065e03140618331004e031c7958f2d075e0f4c3f287db260a0d546c68001011a4a5c67940c78186031402980eb018e1cf44be40c78186031401381a700b6235c4a08229121a030c4a081a700b222140b081a700b2221447b88a900ee0b9c0af88be804f)) (q (ReplayFast.packedGroup 6 0x47c00b824502ee0a1a24ac0372c863adc21d968f025604bc95d8df686734abcb134211864608161898b48837f06fc0468d86837f06fc1028339042111e61d3812701124a3472e8ed90c8a3d6219cc02f0ae6215426787e70fa20cf41f686d1024e023452983311b09081696082050423023410843138ba2226476742119b0a477c6bd420586460e9c0178211097a01dc04688550fce1fbc3e8877d067a0fb45268479087a106c1024211887602340178323074e019c093808910aa1f9c3f787d10efa0cf41f6921708f216c42308495040b35dc6a88d8b1af219140868313084e28d20d8c5b10c5505f619c817d2c060ce40be8ceb067205f464a867906e208440d8833902fa1a2c1028371075e0f543f388a703fe1a3425c8ce911e633bc21a81968d1b0ebc1ea87ed106a00f41e5844702925134103924f19de4bc4a9790b9099e1454370834b145a12ca345c3710d16081645382048d170ebc1968cef283232b2340c12b28bd19e60d8833902fa19e464994bf193519e619c817d0cc303ec6704211867205f4673420583fe2bd4a7e8afa83630ce4676817d8d1a19840be8ec9075e58a476d417d8d1a19840d8875102fa08141d1931706e23c8c34584cf07460a0c75e81fd25e21a0433c82111d9a1604238468b87da133c1d783d503d21f9ca0681092d6108161d19317099e4a1c6fd9287006e0ebc95f83d503d2590c3f387e5040a43343b085a5202e16041038e0f1c1a1a2c703417da50e05f46f247518cc21a343a1c3af011a35dc390d6291af106c6330868d03621c8239cc0372d4e5a3cb21873382561cae6f392bd1d0506c601b83af07aa590c3f2876124d204ac0d896b90e564af4774472b806e5a9c6ff47218e421c9ca5f8ebe8e4f39ec07d8d648e470fccae047218e424b9c2fc47219ac603ec734471b9a9e03ec6f546c59d361b0607d8d748cc31a3436086610d8a2b749438e1d2be249a409581210132419c7ab46c58d8a3c72377c21b0bf91b1612083710dde4afc1d193172be249a480b812b040e1b12380c1212d611bbe79183ed1c16589c92094a08d8b1b1495d93372c491b166478b848cc31a3436086c52d7200dc56e928720f204ac33046eb806e5a3cb21928702563fdc95e8e628d8b00dcb479643250e04ac33246c18d1a1aac36086c3811a377a360c08d1b3202341b88f2307464c5c1208bf707da0ebc1e887e70fde1fd43be94a11abe589476e967327151aae77686a181f6361a348cd7301f63a62346c6891e1e192c34686911cdd1a760e684b08d230e8c98b84cf1d8a0e8c01b81e92c863c349788f13265e1f9c3f290cd0ec21694b13858108e23812346c64b1cde52fc773468b8c16581a325c0372c863fa442a87e50ec2589c32592688d1302346c046818d7a0e8c791834907da133c64495c08cf3561492093728ccf37ac95e8e968ccb37d495e8eb48cc34ecc71b465d8d7a446232ac6690cd60d42326c1210947026424d84a28c9759d472a4649a066083cafb4645861e53da2c4c10907da16822b9c855005e50e219fc3c909be173219cc339067e16242b986438c8633822bdc435081a122c1a886e10a2a4f722b9c5730af63b24322811b075e0f443f7877d0fca1f6c3f387f500ce0c3c9c5816b025602343248add2696109c22b84332d123c5a324c11b0752019c12086491aba14948be8121290e12e46eb93ff21565af2324cbf5100652846eb83ed24f60a7a322c3a9011a368c56e92871db21494713457b875202346d88add250e3e7c2928e348ae7163c1d7860723be0f443f285730af6189e0468d8c8af72b748e783c91e6115ce1d783d10fde1df43f287e70fea477c120808d0ae6046c187938b02d604ac06f857b0c4e1914323cadd1dd119166d7919107da5242313c64515ba189a322cd57100636ba2bdc6070752019c2c783c90a4a52ec1ce91cf088a110c2bd909d2341189e9438e328ae7477c303858f011a367456e85728b5b0c645af4589867e0ce42c48d3b23be344a2c4cf0f0752477c7978f63011a36b4b6f85ac867f0ce419f85890c4e190e8ef8cea8c4f0ce419f8ce10b1316248ef8ec9075e0f4431392bf23be02346c246278fde1df43f387f523be189c7308f7d02364e2c09592bb226a45f2313d1df2c5a02346f045899d7e0ebc1e887e50ec2162495f85f9811a35ea2c4c08d0b110cfe77391df1e1d0ce61d786270b1e0cfc42a87e70fca1fd43ed833925fa0fcc000802f294215a42fc8e731956145466986070792473c9ee909319261bdc7e595c48c7b0fcc5b84339875e0ce4a648e7286730ea442a87e50fb61f9c3e887f50b1e0ebc30392fd07e60004017833b294217e419c811b1db214946f4433f8c4e339c78788550fca18f4046833e8c7f589c70b433f8b1e181c3f387d1005e0cfc26796db067a0fb43f2876106f6360401b9643239e589c1e48e508c7b181c2c7808d1ade00dcb2191cf07923aba31aceb31d024afc6b74627875e189c31a94c910aa1fbc3be87e50fb61f9c3fa83af19b2331c66492bf02364e2c97e83f3282e48fc649812b00025284669843306a632ac1e589312b8918d61d794c90371189e6738ec5011a15bc30dd2bf1b0115be6ea80372d1e590c2b78fea8beb12fc1918b490ba30c3c5ef45cd87922f0c2d7d029073916b65f18f990a4a38c4b13812f1795) (q (ReplayFast.packedGroup 6 0x125676e8d9910aa1fbc3be87e70fea046c894812b07e648fca5084332576357a22cc08d1ba64dec6e8419780ca125422c81970bae339c67792d90fce1fd467584ff06e20d2c1f695c119bd175e67385d725b21f9c3fa8ce10e46337a2ebcd1b10aa1f9c3fa87231a1915be24488052b81065e2eb856f25b21f943b092690256018c3f38197086600dc95f96a7257637ea2b7c5d70ade5a3c09580372c865a9c323865d9c3e4af47ac4647875e190eb148ede8adf175c2b7806310aa1f9c3f281970ec210ccb13926902564aec70245d79b0235dc1d7872088b3019424a8459192a33bc2b9d2bf19b911662b9864308b2191c284445988b218e41d7832d10aa1f943b087db1b0e018c01b928720f2590c80b93051cb604ac2eb92372575190e2b98f131b0200dcb2192bf1e9915ce2b986430c8e3fe46ef92bf1eb5191e8f2864723ca361495f92870242386a323cde1250e0484730464388b218e46c392bf2d1e4a1cb3a8e1c8c731bac6f1445989f218e48f283af065a21543f384590c7e4afc0908dfa8c7f47940908d508c7313e48f283af065a21543f384590c37048470645739e223c4c8f288550fca1d84090861b0c7e364a24ac065011a12542cd862b0ae633aa315c59b0cc11256046849519d6477c67644958b4612540468ce919c2179e1d788550fca1f6c89e92fc8bb703ec68c45b1824238222d4c0fb1a35168e0468ce6892b0194046849519d6477c2b9c03d08d112560468ce100ca023467388550fce337c3fa8069007a125465681492b8a0264a268029043b05bc10e4495823649aa244c6bd0b46197222cc7f523ca04242b584370b02116435782ee82a309c413581512209102e8e084fa85eb07fc587417d879a163c3038bc305e905de034852101f5019600b8ceb02fa0a040be801700ca05dc67042eda78e17720bbc59b10aa1f9c3f287d10ec240d407d8c932d1e589c076c12b02ed019600b817d01da019400b817d265e5a3c3f3812b025e1f440bb802f067a0fb4643813d19590b8688a8cc082ef44546554065802e05f403280ed8c86352c1408d1880cb05f400b8065198a00bc0768ca519420f5c3f387e50fa21ed419e83ed058204f464840ed82fa005c662806501f6005c01788550fce1f4419e83ed0fca1ed40be8ce9027a0b0465640a1874a351c1608cc10e9a5ab4b1f406580ca190c6764065998a215401787e70fde1f443be833d07da325407d8cdd087601a41e583a5073a160495383af065a5174656806506fe32b4678831903f61aa41918cdf03ca52a40768ae2802f05f400b817701420b84323932f0fca1d84934807d04460a045df42e182ee17e404682811b09074603382e0814305dc1e481d105da122480d8063074e019c26085950b020f2421d83af065a4cbc3f387ed0fca43341bf90e90ec21f6c3d8962724d24d2c98284b50256102420584b30bce174c60c8ebf1bfe3bc40f48125063202842d285a7046618e43474489890639cc244824106e2300c8b34489a65e1f943b0962724d204ac33342ed80ce0f24290817720363bb20e8c3a700ce13040e881770bf20ebc1e887e7219a160409392c10802449452981e30b510746033852102ee1b0c0338521050202346d9417783a200dcb21817705da52fc78b82ed00fa049c11181530ae65a3c267812f092a5a72176c0372c8601f4b47812f044637ca0bbc1d102ee52fc0d34177a97a09040bb802f067a0fb41d380670982165c290843b0912485c25a82ec82ef019c01b964302ed07460e894bf0b3603ec6b14489879210ec88083a700ce13042cb81270ee6491a193c7e7219a0a1e3b990ec83a30a1c017832703a221543f387d1067a0fb48f5808d1aba375c4018da283a30904244822303a1122604a80fa83a300bc093808d02a607441eb93f90fca133c3da8489092b163c30391a9067112261608d5e88f3163c8d34339897a0c4c1918a851692016412341d1824e37646ad85730b1e181c2678ed923520c8c25e81d11bb90c9e03385210d410a1e03382411ce60a1c29080951ae20f5c3f282230f6a0b046a74287866e1a4212ac595245906fe1ea8e43296505ee0fe93ac82ef39d42908e70812b163c3038327079a2f0a00bc17d002e05dc0bd825500c606fc200809484ab05dc0bd85f92582569c892417b82ee05ec0df964105023984122c339265d06fe03e932f0fca1d84244417b82ee05ec04682811bc105ee0468db482ef166c0bb943302f639ca0bbc177297e12520bbc59b297e1b0204ac583075e0f543f390cd032e10cc876401782fa005c0df8095257e5a3c095812f222a387204ac0372c863fdc21d968f025604bc95d8e62802f05f40df8017012a00dc0bb91df2c363b220bbc0372c363afa04ac09523be2b747fa843b023f049c2008254812b3cdc7b4830f00fa0a840448e39021a01fa00bc17d037e005c04a802f257e00dc03183af065a4cbc2b487e70fda1f943e888070ec21f6c19e901726960fb421285d70bb60dfc219811f0da2485a08fcecf06261c5204ad2bf0e71005e0be8495002e1b4401780372c8621543f387e50fde1f443ed877d067a4d2c2138478802f00bc61a803700c6113c19683132d1e21542b4812f026e04d43f387e50fde19a42b987d10ec21f6c3be833d202e4d2c1f781ad084e109441b816b102e206c3b880950f66) (ReplayFast.packedGroup 6 0x381c26083c90af210ec2c0828684bf0914705401782ea0d3c03683af2cce005a08fc2dd023e03241208ebf034f049c8f2904d080244940e880590182097ca244135824e47947348c0303a1047e04680c9034e032416e8241023e35ec5f681d0823f032409391e5069e01b403281c705ba022412092c103c60ebc01b9027274a081c09a811f03a24cdc61b41359da204d46ff42dd8192049c8f2834f00da019406494b7011a069e09391e5034e358a0dcc5211ea9032604681b90192360213cd5fb274d06e60dc8495019217e404688550fce43343fa82cb1b0e15bc6bc4249ac523b4211ac4d7000f0ebc0e393790a92001c2a58233045a19a428d82350c8209e412482dd0f421eac01c840f06a506e606481b90cf10bee3048ece83731c541d780c907a21fb4874808d0372071c9d38d78819303242c442e9a1d24e9a165d1e503f214148d1919f00b6465213fce050a4a3c3209bc1c7274d04d69d392912c4d032624a86350e2a032401b92d7026a2154b4792f5267a15a43f3812b081214543fa90cd265204dcb2192870ade3b6413f81211bf909fe51c8dfc826f081c01b82412c864a1c6ff948702420264833912b29820b2c7d18c5b071a0e5c13982fb0c0904d601b964320f24a1c17440c98e2a18d424a868b006e0ebc06483a307a2590c83c92870fce1fd486682e90ade04d40f1807b02420a0c6f44135806e4b5cb219079250e0ebc1e887e50ec21f6c982851505d21f9c3fa90cd0ade405c103812b026a1974395901107263b1a09ac3af07a21f943ed93050a3619a43f6874f21d21f9c3bf803720f204dc09a81b909ae09fc20342e982560ba40908e0a85d3382c51c8f18819300dc96b8eed10aa5a3c97a933d0ad21f9c3f6812b01920ba433582070a2a146c3fa90cd0efe43a43a79643250e199c26b84890c7207a475f463989ae16ac2d2858104fe3cdcb198f3084ff071c11980070a9609fc11a90188c6b00dc38a92d7075e0f44389964320f24a1c3f687e5025643a440387610fb6405c98282070a2a18d475e865d0b1e3b1c1e4828b0c0a0c4c76786e1276d18d601b92d7038e4e9c76c8edf075214946fe4495892a18d407d8d81092a162231ac4950d1201b41a783a9032e125401b9643296e18d48f28121075e0f4c3f287612c4e381231ac07d075e18d475783d30a4a1f94b3b8df0892b18e43a186390c7e03ec24a4639806e1c5496b863f0d160ebc1e89079250e590c2b487e70fca04ac28a90cd0ec2405c1038639070a0e1c95d8e072c66383231cc68d006e4b5c07d868b075e1c8432186388e430ebc39081211c1658a46fe4721a02e081c03d81e30e421c8c2c0839720764aec70547238c0a58cc85594871c0d1c86033838d07920734703471580da0d3c0cb463f875e0d3c1e887e700da065c3e882390e261c5404687f5261218fa38ac3af07a21f9c3e8823903711c4e1d783d10fca1f6c3b087ed100e00dc9439643202e4e6c98282070a2a1c548f281210c36381c6fe858f07920a2c30287131c1d1c561d783d10fca1f6c98285150ec2405c10380372c864a1c3f68807075239dc2c78e7107920a2c29286051bf237a4389c6e10e251baea95927c885b1354216431f87920c7a361c28b0af21b62345c06d069e14fc0cb45d7a85e0f5a2cbc6bd2aaa21922bcc3c90b2d12ae222839c88b30f2cae84247844a2c7a0cbc065032e11642eb824719d6023c42a84ff03ba0dc41a5803d00be037c0ea83ed262e0e141c084ed21ca10141fe80b301ca02c40d281e30fce1fd4a5084ab09362f42255c241179a32bc34586372446210466142478bae01940cb8459048e33aa1bbd5c5088e052490143558cde02648559540848f580c1d783d1048e18ac64a424786aa0ddc12343558bb63292123c4ab192a12e43f287db075e0d5400082470a2a0d44a82840d1a29091e1e681dd0c0e163c2bc85770bfe4f748498a4f20f642ac04385c700b20e14a3b912b048e209c4f7435583ba07541e68607256a163c1d7824106a60d5420485150aee17fc9ee9093149e42ac04385c726520e1413994770cfe0ce2255c6070fca1f6c0ee83af079212ac64d8c9725fa00041aa85150aee4f7483d86f3195212fc2d646c1862628da255c7e50fb60ebc255800125fa3382255c1dd0792181c2c783af06a60d5420485150aee17fc9ee87b9010e1bcc2e384bf09551a4685594008d171fbc3be87ed21d250d434594d08d1f02640958dc702ce0424a60468b8256081cb0045d780ca065c22c8ce68b63467c8e29149185d11662d884590d1600dcb5385d72d1a1a36ac2926902563b1c95e8dfa8baf00dcb5383af2c520f543f287610fb6405c934820702564c1428a85d71bf91a2e2d8874308b119e60468d768c97036c99446479da203ec6bc45b18d12162601b9643075e0f4c3f287611e1a589c9348509acea381222cc64708b2162403e85b10a125a3c943812b257a397a2d8c64708b216248f292870b61191e22c858926f600dc1d783d120f24a1c3f2812b0ec21f6c80b9305040e145470585d7a576521c1c68397215618122c4c5891fda0ea401b96431fce14941228e528b2f11142cb839c8b134dec3254459875e116404685d7222e377c2c791e50a0a467c2c482ee8baf023422c85d71bbe36c48f2885502121f9c09087f524d635722ebd37b1b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4415c87e702f209040378007065a002c64a83a10a4a0f240348cad17aa15aa005c06f000e33a403282e5075e0f443f690e9038e4e9c0bc82b90ba61f943da87db0b3601bc0038435081a54a45338351091600c4005803b007204ac09d86690a2e175c18b82072012326218bcbcf062d0ae603283af07a21f943ed806f000e0e2c003806f192a0194a5b806f000e0ae467083cb00d2019417283af07a21f943ed87ed106a1f9c0bc824100de001c196853517ae34042b5851923b232bc2048447029212cc8e286e10b0217722b5c3a10fea15aca50858107da4714937915a8a6b01941d783d10fda43a40e393a700de001c66f42b98a6a019417283af07a21fb4874806f000e0ae468081c7274e343218bc69304621ebc42f874b062e1ba22a5c1790b1e0b940378065000e0ebc21a83d7296e1fb43f28c9b21d21ed401e8cf3038e12162428609042a3472242c3cd09ce08b4103868120110b960bc82e500de001c2428ce68a6b01bc2a54485890a0f643f287612c4e00dca9483a500de001c6748525195912160378065000e0f643f287db07174e6c67742e582f201bc0328007296e0f643f287b505ca01a4242858f079a14d48e2838b19f258742208cfb058232ba1c5c48500d2001c0378065296e0f643f287b50a6a1fb487481c7274e0e2c2c58d39115e08b41198207063213ec6a0458b8b1e587476c438b80ca071c242858f079a01a4003806f296e0f643f287b50a6a471421987db0fda43a41d7840d07160d44245812b0a2a1b84b0085fb040e18242e882308a6b163c0348d13074a13042958d1508820b04659448580d20194a5b824100de14fc003834f090a33e45eb8d0119e61464ad98cfb079610ec8e28591256214d49538ecf0c2a4dbcb3f448580ca0f643f6874f21d201bc00381c7274e12142c58ce71a1a071c03482412a4a133c9a68ce9079610ec8e28bd52561162e032806f000e56cc677448580ca52dc03786408717299c85283d885cb01bc31a421589ce52120bcc21502f109561e484b3072e181210ac06f000e019410a8cdc833321543f287db0fda20d41d785190b064b5c8ec85dd090a57820bcc06f01d7001c676406f80de0b94732406f80ca06642cd80eb05ca0ebc12a81790ba6163ca0e806f1bca39c473483a108e101be1d7811300de07acaeb425581d60ebca94800125a506661728e6501d60b942078e7481d70b9473782e501d621543f28761033249a2075c2e501d605e473783a505ca21543f287b504aa01a42958521088239c417282c11bc909561728d6282f30b9473282e500ca0ebc73b92d7000205e2075c2e51cca0e2c1728e6f05ca39d403288550fce1d5c172853f075e162c0f7933b00e6000408495291ac639c473480eb00d2449421d839f2c3a095423f438b85ca399417288550fce1d5c1c58ebb1d661b148b893031bed0e2e03282e5075e4b5c000863885cb0ebcaf2802b2c464352079c119254101be42a87e70ede1d5c1d7832d022610dc2b5806f000200142b4931301e6145c34c82e507151756180964483eb58ec2a5415b875e0cb42ea956907a101961a7806502b607d46858667822e3af232ec1171a1515d62678574880f0fcc6c9415b82b6101a31cd33b1ce90b6e1d788550fca1d843ed9017260a082416d415b83ea0ebc01690d503ce056a0fac0070c72337432e863903ea199c7ae8e8700560ebc8ef95c71ebd199e31c8e650cce197431c83af0056572433591df25a63d3a335c3af25a63d42333c65d0c720a04764465d8c723afa323c6c70e81190e0f783af041e42cc1ea4641800e338215cc5d5075e0f443f2832d245654a20fac4070c7207d475f82b90056588c94b42b9981e39cc60282b91d020ffe1b883fe85730ebc1e887e70eae477c7428e79276907d631c8407092a0ebc6c68d651b2e00ac86a81e303ea0ae46cc4639880e0ebcaf284070c7239a21ffc39f079a01a41a3834907fe13ac9884639abda39cc1408007075e477c1e887e70eae18e4758863f9d1e4ed231cc1ef056a4ed47464635800e32522c4c00719d5152e0038ce88a37001c66244fb8b1e294224ac07d08fb001c047440f875e07bca0f4407869e01921c9c385088613ec98b4383875e0c1e0f795d6846f12d411b42dd8dfa1802151c28305450a1e21a939907ad097e07d8ebe848b13649fc42358f6e366210ac3af07a61f943ed87ed0e9e43a43f3877f03d208d20d4ce212cce37a208fd2a706260c8c30a8b4a8193163cacf852a802f0e0c1eb40078192005c88a812b2c82001c1d7811f07a21f943b092690c4d047e0648017222a049c220849b2432047c1d3806701f6088c0a588310351005e04680071aee001c1228dfa800f0324003911502560ebc1e987e50ec249a4b2080170bf1001e00b80c904be001c04681cf1af5001e1d783d30fca1f6c3f6874f21d21f9c3bf834f0192005c12f92c103c601b4032808d1af6449426780071ac5073e8268059060d005e08f80c901f6049c1d38067002e11041118099222a052c92a81a9893a11f200bc0c9069e005c08f80fb066e4b040f1825f0c8e361c6a88be717d60c3c0868ba310aa1fb43f790e90efa54040d491290c8a04c409680e313ee1dac3c28791039e415410a425f81920e9c120811f00ce00dc95f964304be21543f387e5219a1d84b138bfd1c1a) (ReplayFast.packedGroup 6 0x1b643048bc282c714ac2c785c7264a065c0b184bf0646174408c81171dc249d47ba4199a33e101401e83cd00d2163c1d0850509be1b648af8609105a05c4a9f94d9094202b40d041978b9e078caeb40d794c228da050c1971dda065c05080d70482125400581991e6e30ec8dd8d8c8333002c01883af03323da40ad95d88333077427c83a50c0e163c2769193256a171c16981e30d961b4c6ce86372bae04446ab83fb0279065e0188197033207d6832955083331aac0cbc0a101ae00c400583af03323b3427c83a5032d066601883af0332056c86b41998062002c27c83a5075e065eb35919282b707ac76f4131a1ae047e0f58ed681af035c75f8031075e3b44071c1eb2bb1035e05080d701c6001c44840e381c63b24018802d001605d416d40e38062342c333803108a61b443578037075e215486b933d288215a43f68b31044e1504403871681af02843508031074a114c36880e301ae365c7ae8ebd00d20f34295858f064611842338313022e28da06bc0d700623df40f5954481af00c4005800701ae2c5c68540d78b1e0e9423880d681c700c422986d10d5e0ebc42a90d70fda2cc440383132bb5028607180a11d7d03ae9408ee881c700c48688d0b022e3b5a050c8550fce1d5c7738031276a01be0f58ed0806300c4037847d0016028407584750062038c2c1800703ea166c05080eb075e184496c87ed0fca20d43ed811f19fa14640cc91d90bba33ec20486e108760f2c25484b526de3b3c33b8bc52249047e01880e3000e4b643f687e7219a03ac05091250b06133c2d28ceb0e9e20d4b2782252a49038e050800719da03ac8d6800a8143001c64a80070c56190407180070bb6047c050800b01d60e94003813107b60d44656815b19d104c642a87e50fb61f9c3e884bd06260c8c5af8b4900b215b44ea8b61085210ac51980010679047e00381f5062e33aa050c8550fca1ed40fa80eb000e0ebc6a3952901420004a4b40e3800e3254071859b000e1982071c007192a038c08f412d88064882018c1f50061038e07581f5000e176c1d783d30fda1f943f790e9106a1f6c3be865528ba33bc66e800b00d203ac21d83a507960e742c0853f02ea001c1d78bcf195a337ca548645061e04ac096813101c6513410385df04621474a05411f83ea03ac00383af023e166c1728197096a0aa41a783730c1e0b9410a80fb1a3a19dc18c8b91209e2d2a172cca301f6345a0cbc11f000e03ac21d81f5075e21543f687e5106a1f6c0cb82a99936329c8ce9340832f166c1d783cb0b5214642c182ed23b1047e2c48007011e0d3c1b9800701d607d41d785db032e338497d83ed023d065e00381f50002065a0fac0eb03ea002c23a8007055233aa0fac31503ea0b921a8d11526b6486218ac2e5075e0f4c3f287db260a14549a584090ec249a40959627006e4b941038483000e0c52172c00706a20d4a154c2a9006e03ac00382e52d1e590c095812f222a32ea172c007055200dc2b485152d1e04ac972820725ea102409782e48617100469a929f25310aa60038c95000e337423c82a901d60e7c1e68007075e13d46748cad037e337a154c007192a0e2c003847919ba001c1a880eb0402002c1a68069098216042a9853f28ba100415484ab061612d433980eb0482002c00388550fce43349678cec89571b5c30b831306462db459d8aed10a24f8a23cc00706a219821c5c00706a203ac1cf83538cc232521a8c00b01d6001c1a880d719d2001c66e83af07a61fbc3be8007195a52cc66f40d78b1e0e9403584410246445404c839d0a56126c0ac80d728ca006c28f925528950d461d2843b0a56023a0cbd2d719dd03ae1a880eb006e0d3c0cb92d700610d460038ce701d600dc00383af250e0f4483c96430fca04ac3b087db202e4d2c98282070812145418acce905cb32b4348825481d7001c64a800701d6339a160c58f0c1217ea075c34f032e0ebc1e887e50fb61fb441a8007065a0b0418a80eb1a0233fc8ec964f29be2b94103966d195d03ae18a83af07a21f9c86687f5000e0b940754315800e0d3c0cb8315062f56dc6774315800e33741d783d10fde1df43f688350fce1fd4005800719de146496b800125fa33848cf83ed19be046c9c5845702560df487a944c85830b041d7800719ba0f443f390cd0fea33b4172d15919bd0b061e683af07a21f9c3fa80690482002c003858f058247148cf803d08660fb422b94a1023632c404c844b2a7e2f648af42c1800e33841a781970a7e0dcc00382c105ca179c67d42e5897214fc1b98b7b0c1217d2160c3af07a21f9c3e883cd0fca1f6c3fa800705820fb4a50833d00020d4c204837719590b061f98b7116e6182425f42b983920c5411942158d4e325a0bcc3a50c1211e209dc4d507e64caa037c0070ae501962c984aa80771644a7f4039818e4f9a005c00b00de146a018c00719dd002e00396030572019417283af07a21f9ca5b8179048201bc003832d0016325c6798bd721820f341d080310ad6149465740318b1e0d3c86091c508660e84003806f17ae01941d783d10fca1ed43ed844f048214fc67d84b915ca0b041a8848b195e14543708449089617ec20d92430c122e94b2b85411751002e15c8065075e0f443f690e9296e05e40378007038e002c10a854b1a3a345427d820709ce08b2005c2e5075e)) (q (ReplayFast.packedGroup 6 0x137c8af432d870a171a18bc5790b990a760038f02851700dc0038761239e47d41e48d2e81d70e842c7918d01d6172a102c205000e3b0a13ac4d9287d08160038f01000e3c141028275000e3b540cb832d038e098c56e8f0b05163c0a12ac1392715081610282cb04ea001c0508ed503d60474039875d0eaa201c3b087db202e49a49a59305040e04ac204851522423c0c14582551e161b8435c8710840b001c78083af040a02841f88007226604644244205840a09d40038ed50b1e0a743048316853b001c0cb832d038e098c7854205869e0dcc14e8609064612fc10243f1800e3b9218bc0071dca001c01b8e6d04721f3c3b091cf23ea0f247814315800e3c0214ec1f90752163c2e5850325c6019c13a86c3062d09d60038d7f069e02cc13a83f703320e84036858f0822579c01e83a10a5601a427783f1053a0c520ccc58f079a2f0c1d085050b8e579c0cc43f7871602ca1f8c3a10b1e0f3429595e717862e24352926f248a11321edc319045e484c0b3427584ea0ebe0038f0484eb001c6bf83af0c1202cc003827507063c043048f0b079a163c03491c5086618241d084bf2cae19dc58885b707b6456a13ac00704e90ebe05980071afe18242c7800700d20f341c591c5233e503c21984bf075e0fc47ea83190cee0c8c5b043f1a33e0f6e1f691f6875f07ac76a438b800e3c0442b8ee48707079c73642759cda079c8eb91e1038e3e5c13a875c86a717c4252944c86a33714a1f8daa865b001c7364317800e3b54780811b17c63c0a18ac3e900510c1e8c5919e85f7026c04c844c85db01644ee42e582520996035826485b71c74970426386221ae433b82e704c61c5a169d65b0bfd0aa601d88e084f7137c13d86d88367182403381f903662ba41e484ba84ff01ac922839c84eb43a4a42404582e201a4022953f034214f405480ad0dd508d605e95d50dd5089641683cd178601a40228225031e093400d853d0152026c04b80ad0dd618dc911853120c108960d082150996588210ac1a109962b3a0d9caf115ce1b542dc84df20fa016c0d2419783ca39b2075c5cf0c12137c36c40b38166001c6bf40b3811a02860038ce480e30f3403485f1018a0c0407040558a56154c5ba403b84ce41cc84940318212046408b8b171eea01ac04c912508024134a6080b9017e01540d94007800e3af401d8031075e01be86982b480173ccc07d8d96800f001cb01800b00e20ebc018803b03de507c0378475252e0c1c00080b280df00c401d81ef2a8a0ebc037810902164cec0008d7b1bfe54a4075407180de00c408b8edb007601c403780a1006200dcb2186430216045c0f7859b10aa5a3c99e85690fce1fb4095815d040e145486690e90466150c2d285811db258cc11291151c55028601d8241032e02820fac51f017d065e018810b022e04240f7800b10aa4a5c3f38001219a065c1a6839f224a100426784f30b561abc23f874d17fe34d20cbc0310167045c6d0952918e10286018803b03de5514aee40718062103c01d406f80760e0c018403b80de002c0188071007611d40508f3503ea08d2050c00b00e200ec23a8196807701c40378031014200ec200904d00b242ec9ba403b80de00ec0cb823522623d6a038c06f007609040058031000e01c410a837103ba13fc2b1931706960e1423480f12402078c12680b3016a4c8424d8e29275201ca10ac06f00620284449806f007600c41d792d70002419486a40a180de00ec0508f1c832f01bc01d92bf0d55058e04b81b280df01bc75e800b02c646b475f865d006101be0b1806f001646b401895dd00620ebc016954525f607ac1f6813d149101be0058163235a00c41d7821500dd058e0b18031022e00c408c8ed682c701c4005919f080a0ff41f683a123be141401d824100620ebc05081631e9e310c8e985a1032d058e8ef95d703d63b6a038c03b02c600c413a827f0a7e00c403882a91d7a047476242a9806200b4030800b02ea0ebc19683d321aa4beca2087e703d6047c1fb845107e230542b3427580620ebc10a8ebf00df01bcaeb416384ea058c018827f82323b9a0b1c03104fe058c08c8f4e82c700ec0b18ec484ff00ec01883af005a43540f58edb00620ebc01690d502c6047a13ac03b01423bac10acd0b0061058e1d792d701e7000497e40a180624b5c96c8001254500ee12080a100763b2c12080a1007600c41d780e31db900ee00591ad01e600ec005919f07da0e84282803102c63d4c75e8c47265e04743f387570fea0ff4202807308ba474c0f1927882c703cc01d8031044a00c40ad93568077002c8d683a1006200ec75e8163023a044470b963b0a4a3d320b1c03b1d7a3b142c7800b233e0fb401883af10aa575c3f381e30fea5364ac682fa8077002c1d0919f0a0a0ff4202816328ce00c400587610fb649a4982812b0a2a00ec10a8ed7022258ec13f4215821204740898c171bfa472c31b41638016163c8cf83ed0742141401883af032e1abc10a40f3801646b40b18ecd001600c41d78ebd0b1e467c1f683a10a0a045c0cb86af01e6364c620819882c700c41d7816302b6575c112c119022e3de20b1c00b00620ebc0b1421580620ebc42a95d70fce09d408f41638b1e467c1f683a10a0a058cacd81970d5e03cc0718da082c7163c8d183a123be467c2828069079a10140b184df0332) (q (ReplayFast.packedGroup 6 0xce407e8d4d011e019c2908153076a03bcb3383d30fca1d842728001181a133c0bc831306460fdc09781391be50fde25e8a848353043441f40fd81de0ce465c81a91ce600bc07e94291e9e394c097932f0fde1df447f91291ee903f6997808f0752149419c8cb903520fdc7f3858f00ce44441e280430fca1d843da80fc87ef0ce407781a9197215aa0d4c3b501de0ce42c7808f0752019c888843307ee162cb3383d30fde1df40d48df1025e52a474641a9876a0f4c3f387f5066e4a1c91f811b0351162e1da858b2cce3a022c5d287265e43646f343f7876a03bc19c858f011e0ea40339111078a010c292966707a61f943b087b507ee03f475743f781de0ed404783390b1e0ea40339111086614942c583d30fde1df43f29667078a010c2c88ed902364e2c090826507ee04ac8e6923d1d7242ac16045918f6a1d8404783a90a4a0ce42c7806722220f1402180fd897203f22c5cebd0b163d341228e808b174cbc08d930e84f3099491e8369251e2e3a077c339011e03bc1208cb908f236c46b48d8d038e09e46ce40ef8672163c04783a900ce444465c858b1a9a14841cc80ef1e6638d47b28f9f177e1636086883f0eea52a2077c58f0752019c88883991a9a0ed4219858d0b2204bc1ec87e70fca1dbc3b092ab001a287c0774591abf616422c6c58f0752019c88883990a4235347988ebd002e38422c5c3b5011e090419c8cb908f2162c7cd8f330b1a38d4097962f1ec9163665c8c5f1e660ea412083c50b1e03a429284531eca04e408d91290ef21fac997458b8672023c12084790b1e0ea403391110866162cb6f83b5265e1f9c3f687e50ede43a43b0858d0b2204bc98a45919bd604dc710458d8b3a3cba2c5c08f0752149419c824108f24cbc3f7877d0b163a5474b8e8904aa39ea2c5c08f0672090423c83a90b1e019c88883c50086162a246c3b5027212322c5c3a90a4a12e499787ed0fca43a43b087b501fa3b6409b8f3081fb0ed421980670b1e04e4998848f040e1b8494186090c0a0c4c1918a8501fa163223cc06708f20d861e2836d06c22bfa23cc58f0752019c8888cb90086500c1b683e108f243ba2c4c05b154d15eea12836d06c249122b9c1e72a9913ee10384fb1a3915b601583b125a515aeb5c8e72848b00bc1224569888e5b5c85592f288a73e7c2298e588acf48f41324563878a010c2c783a1280650941b691c521de0d841f0924521ba3ff420e812904ba4742229c3a104fe509219cc33908a5152e8e38178868b043c60f4339814235f40508e6b011e0d148ef80a10a960ce476980670a42028477b80a10112158c0868e008ac704e48948775107e380219cc08f00ce14841a291df01423cac79e802f27f2133c093808902f2054c19c454b81423b8c01794291de914d6aff83d482bf057c4d545319a42435c7c0451d861e520228dcc69250e30021a2c0a11de6028473580a10a3602841a2808f1df2019c28e85210a62071c1ec87ed21d24e9c76945319d7a3cf400b8e128a3b13fc0e3851d1ed64a1c711451d876a2e6c9d344ff9e764a1c7094345814239ac050858f09fe0ea42388411068a146e6c78d9f1b7a071c13c43458b1e0ea423880a1068a0dcc0448121097228fc28d8fb702363db228dced30236599c7c043458b1e0ea423880a1011204848be809909720fb41a28fb71eda1afc7df4345a65e1fb48748ed3068a046c09b8f3a868b28fc02c805b068a474405b828f2ba5145e19184bd0d8113fe050851709fd005e08680168a2f13d473544ff814213fc6b58ccd277e3a2a27fc0a109fe145c6cf8c9d1b7a36a408b83fa8a2f0ed4ad88d252b2e343a27fc58f074245c4238841109fe56c464e44ffab6234146908d2302364cbc9b181390fca1fbc3da877d02ca50c227ac45119c512ae10384fa894b443c8f04495aa1609ca08ac115086e0fcc534447da92a39f40f58e8a88f30134234d05d08cf4c740f0825d0839114e0508ef288a3079c760441187620ed46dd440f82f2585426781e30d2d011e2c783c9008e0e72202d0e3013e00a21fdc4d90d2d0fde35c837ba7320f3a0d7c1af03c10cf681c92de862b171414ec4df20f90a2e1d284410a55081601592b91e0102ce8fa8fcc814302cc050937b2cc60812050c29d014102ce0598315040a0a74003858f23be0a2c67b8e7f1e5a019c1d4802f1daa046c1f992530ff23d1c21983c907390a2e059820523be181c2c7828b00ce0ea419e808d0242149407f93fb039a112c2249323213a5b6c8c3837a867b02cc14583a900ce08148ef8315000e163c16b833d07920e7421983f7011a35b493b8daa87ef001c70180072c4e1d8c3fa923f1dc90cf600380b305160b5c76a820523be0c5419e800702810cf65f18e4704ee3e3a145c0b3040a477c3038315053a001c2c78ccf1a2200bc1fb83f3067a1f3c3ed87b50516327c1e6803d04ca40c41fd8d2f2b8a528c0fd84c72b150fee1db857a87ef001c667820523be344409fc02f29c232da059c13f053a02ca09fc29d027e0e94292807d000e2b741118d2e827f163c1d2829d0142019c26080071e0604fc0038e02871701b4047429d80da023c1c5829d074a14ac2208007081a48a4701429d874a163c03484c105390fc68dd817c875f0e94295843f02f218242788503272d0d3e1a7915a871708148ef838a869f) (ReplayFast.packedGroup 6 0x39ea059c017011a005c07480b301fa05f465c8069094a00ac0df84d91c36042c9af8757183e1f9c7a783d7037106fe8f393f900a6042c2908e1882fb03f400b80b301d212940be417786c205da0bec02b04820f34034817d0a420d84797910f257105f612081771e6256e47084113886e044c93941778b1e47141cc856281fb02cc65c80e9002e01a407e81770a4205f4a578d3a82fb00bca57817c82ef03f40598cb901d205dc67e8cbd1a8604cc1d8856b1a1105f61528c1e81fb02cc65c8241002e01a407e83611a2e33cc1ec87ed21d2071c27381bf290a13ea07ec0b31972005c034817d047257bc1cc8d17002e02cc0be823900d257bc1cc858f079a03f40e383d90fda43a49d38d028473090403485631a2503f667980fd19f105f6227824100d2158c67041778472414ca918ce881fb0e648e240b3802e028405980fd02ee3bd4059802f2d660a7a07ec017053e02cc01783370482028407e91e103ce1d64829918f04f209140be827e81fb005c14f80b301d209040508e1301fa4d7c0be87592a723cfa14fc0b3005e005c07480a1196a0a7c0bb83451a410a7e01782411a460ec4b338d2502fa4bf469040b3802e03a403480a119c600ac05984a50a4209047958c3d1e76014c93d92b9053e44dcb3740b38142338c05991e10eae1f9c1eb8ef6848b55247df40e9802e028414580e9005e091419c8cb905d209e445793450eb2414c8c78f0e85d30a2c673802f05d10ce614584f50672518c77a4339851600bc69082e9aaea307a122c0e9005e005c1458245197252bc17483391fce0d7469d4339805e5acc65c802f28ae350a174ccb919fa5acc7a74245802e0a2c07480fd048a079c050833704f209fe7da83b10a6109e601796b2848b005c14580e9014200bc69194571a4103f6050802f1e76533497e40e9802e02842c780e908e205241d09601040e03f465c8eeb037f3afc81f8ce081fb163c23883a11dc503a600b828b01d2090401e83cd0b1e03f465c8f7301de06fc68b84530ada3e6a0dfc28b037e09148f087570fce0f5c7744245851606fc0e3858f1a2634541d8843507ae1fb43f290e90f6a12120dfcf311e5e15b467940fd85160f34050858f01fa06fc8ef8d0f1f0615b47c041bf84823cfc6368d251f6e3efc7c281e7023210d41d0827f08ca3dea07ec0b3094a02cc0e3828b04820f34034858f17b6343c6918d210742471413f83d7053e13d43f387ed07da1fd48749559290a1abc9928d2a816733d4a6684512b61005e00b80b31daa0ce46a68e03021a005c6bf8339002e02cc6a680fd00ce380caf7843300ce148476a8f03025e0efc2c894a91d8503f619c80b31a9a005c3ce80fc827f37bc0858cce81fb03f419c80b31a9a005c65c813f1bde333c6b692f9025e103c3ad8ead0ef251fc76a413f99ca51e41fd8f0481fb0ce4059801724723b92059c017067232e407e81bf1b8a3a9c7e78f45038e02cc16b8e45025e3b540f2824481670ce42c7813f00ce0ea488880fd066e0f1402184490166042413c40b3802e06fc6e28ea701fa00bc19c8cb91f9e136409f8f45038e0ea42928ed503ca02cc7e68139225102ce3bb87750efe1d840c1800f016506fe07e8017037e0b5c1748def04ee35b2174c0fd005e0ce42c7813f00ce0ea4888843324e5098e09788ab00ee29ea122c23920561f3c00780130ec240549e541bf827e0ea407e80170a4a3b5408d81bf1ada39fc754813922521ddc3fa9416837f005c09f8ed502360ea419c858f00ce4444219927701f904fe07e8017067232e40df813f1d4e34b47e78e4509b2511209fc1bf01fa005c19c8cb9027e39cc6988e49054a00bca7192b8827f06fc07e8017027e00b408c82751bde081621b9272827f06fc07e8017027e333a0dfc0fd002e0ce465c81bf1d4e34b47e782390fb244dc10241bf81fa005c19c8cb9037e504c69841bf81fa005c12281bf109e333a122c01702363b520dfc0fd09b2479c07e84d9037e0ce400b80430fee099476a8339002e0f1435c8d370de648f416041bf81fa005c0df8ccf2d523aa20dfc0fd066e005c26c81bf06a2327a0dfc0fd002e0ce41e28043037e04646978139086a0994ad283bf0b1e1d843da8085091e081c370923d0c0906fe07e84d923ce03f4017801724a634ba07ec017067232e42c7808f00ce0ea4afa847922223cb47c88e931b563e3421981c701fa38bc76a810f19723e440e381e5061e06fc7c7826300fe12ac7cb41bf821e04bc1df8591296503f679683a90a4a3b547c7811b03ca0c3c09c81670ef643a411940ef80d6010c1d095bb0af6471200bc3391972023c03380ef002e09146a685211b0a03f41748d711a9e359c1d881be85d300bc26c918f038e4fe43eb82e91db1091600b80ef0672023c65c82451ba232e4739802f0b1e0ea403391110866368c08d9272848b0ce404780ef002e163c1d48067222210cc12294af07b235bc6a787e7021e4992122c3a90a4a03f412294af1ae109161d883d72cce1f9c3f78d671ade1fd43be830f0236115c8a6816a81fb35941228d94802f03bc19c808f00ce32e41da80fd1a9a14840a984e51ce62efc00b83f70b1516463bb87750ede1d8498a458b80ce14846a68cb91cb23b642b5d36529510fde017852127f2133c0bc831306460fda00bcd4d1c363d5400b8ebc89cb)))) (q (q (ReplayFast.packedGroup 6 0xcb61e2836110a50b7e85593d9156d04162c784b914b21bcc043834e8207040c082814305ee4d3a152cb1316221c3c57441c1805a42a20a3c29f1dc1038622294ec804f010c07080270252023c07cc1472c89009e0708017004e27ec30480f9099a0e6412783c50086081417c832d104e145ca53808e81c3009c30480f91072038405a80af097e070214fcb652a6a2ee43858b6083830c8c1898b5116c210ac4ea40e1878a010c10280270c1203e441c8017049a46944fd81c1078a023c07080692446025c16f42058ce651ba0e0c58f002e27ec8d282a5104e182412689fb011e07040e983fc8383021c126804313f60a7c01180972a0e09cc10281c0853f12fc034824d13f6458c14f944700b20e0a152c24d00d602648b183f704e62804a6140f981f20e6407c82a506b604a2152c0f9004e0a9400b860906b6209c17c8301234a0c8c047805b00ae529c9ae80b7018212ec9778023034616ec155c2b701ad0a960218017078a06940d085bd0046007c8f180b705560a921adc147011d03e62c7801707ee010c8d280270c120c8c4fd840f021204a4035809904ca458c1a280b1086603e425d845703120bdc1ad90470cb23f2ca2a947688af0fb48d281a5208e078c2dd8fcb08ad10ce01389fb002e163c1fb840f025201ac04c9163182644442de81a503b20ff602d829e87ef0f147b9826e865b02648da810481f312fc025c56908e1009e1e2858f07ee010c00b8027078a163c5e184cd009608ec127824d015202d40578433106204a4847808f2ae6550207bcebd1db24d8c1fe404b802e010c0138109078a163c5e1812900d6026413295e922c60d141f6832d01ee03e402591e30ca62ac434381a5052a023c04381e30b8a052452c845788a60ade15b969b16810ade22b82c3056e2ce222bcb2905622cb2196c12900d657a404c91a5078a163c5e184cd208e0914196404b804e04a403580f923c6005c07b95e9078a163c5e1809922c6010c132834507da4694084808f0286571417b81a503c617140258453166a115c2a38ad515560adc5564457966e2f1c15b8b4688a73b5476c83b126c6575c683404b80963e4469894631f9d0cb6aa094770cb20cb2219c5c70b920e2400d43fd823e341a1aed4fb0436180213fc7490dda46aa089cffd21dd009e1e2858f07ee009a025c04b10923e7c9b18f9a8097350c9b18d3a804f023c00b8433047609341e2858f1786012c011809704e6488c17b8533004d012e03480170866093411d83c50b1e2f0c089804b099a006c16f827f010e209c52c8a5a82270f142c78bc3099a0e848cf81130b8e0ff41ae908b0c0110ce219858f08a30f141fb4433802e0f142c78bc3081f46941fd81d303b2564cb2580dd808603721fdd4cf0342008c0b780b7298247e21fbc3610733010cb22808e8707295452e8429135d0d8618082fd0c010d7632c906c81bb025c94780e528ca03721add47301b90d465db8bb30e1a2d7a06bc0d71dc10d3e1e285fb06b612ca19cc9a913da10ac4fa42dfa2c609cc9479328859b0cec89687d485670ce457082df165e0acc59e42bf869e0b1c59982bf16c50b1e16682c716590d3e56f8b1305862ba21a2cc83270e450219bcbc307da411c122954102560ce419b83b12bfa0f4219bc33702cd0ce61828b2b15c10cde3bb877d0fa2439c19d8f9885d30264b3d80be854b01641b1429fa88e012c877427f813201ac127824d236a126c92a804b0a3e17220e8d34303a109ee09c8d7e84f3079476842758c1209ea122d0ab27b23f2a11cc58f0c1220b48a8413f827e2aca102d4a71ee60f1429985ed0635079e2e5908728e906fe09093fa83730b4c136841d2a1505f6aca8ed482ef46d48f1413f95961c2c566411387420d3c2e340fd876250b2077c409091503a61da87610f6a314c99840b3879a1804a309600802f005c04680b3002e01a4089828b0a4203f4077817701d237bc09f8ea926be1d6c3bc8c23081e3ab2074c01700d2044c29080b31e0603f40bb80ef23c21d6c3bc875920a600b400b8113051603a465c80b323ae3924611854b1fc105de0598ec2822702cc07780fd005a05dc0be8ea7022637ba0bec0fd016603a4077817702fa32e40dc91d71f9d06e607780fd016603a40bb817d23c21d6c81b8cb9023206e49358e48837304640f383fa82fb00b47a28e1500a608120bbc0fd01de03a4059801702ee05f4753838328c505f601e826502da32e40f391e10eba1e0c80f8f0482ef03bc07e80e9197202cc7a48e7f04ea3d1207ec0b319c903be07480b3002e0f340348ee52bd205da074c0a11de602ce00b808d0166005c03480a101d203f4077817d051614840dc81bf1be6443c9af41bf805a0ec496880e3178106e60348521051632ac66983b1026615ac664417d816603f400b80ef198a45e4457916e81df01a4077828b2bde14841cc8ccb1bd63a5c1d8810b037e0f5a077c241079a01a407781771d2903be03480ef04820f340be83611cd105f60be8119037237ac9cf8e96837f4b443f380050ede48320dcc24102ed05f61208ccb19560e84a018361021e0fb49b18cd281df0f342c780ef1cd103f605080b31cd503a60348e7d198e03a46f380fd1cf605f42908e8302164c1c1eb417d9cf600b46f381131d0103f612083cd00d205da074c3cd0b1e0a2c0778e8122f2) (ReplayFast.packedGroup 6 0x5c03a966300ea005c06b808f0372449406b81e300ea023c191807083730e94295843f09e2140c2db939680e3028401382bf05160e942958335054a09fc18884bd16be0adc0388839053d03de41c837320964114b0c40d780ea0e9401380170142163c2e784f10a060a140474075804e005c050858f00ea0bbc04684cf0a0a03dc19180d681ef3ecc7c58fc51b865ad4a2c40d780ea005c2c782ef0a0a12ec013904106e62dfc5a4870f16f901d601380170142163c0dc808f09760c8c03a83a1233e171c038940f053e09d203ac0d7011e06e4050802703c6005c15f8075054a12ec16f831116be03dc2de8071053d03de41c80f720e20ada16fcf611daa34148bc8f6a854b3ce467a86b31e5504fe687811d1f0103de188867501ee070c173879b21d21ffc3f687170d720f647d440f79072068426584b7027e2d742a18b5a81af0c8c05080270372163c2e783a1011e0b3425d8017007a172407b85f120120c04381862101ae0b6c15240f7859a12ec07b829e85b70b7c76941b9802e13c4013858f05b606e42e185b7011e01a41e68b23018906e616d9071002e140c28284f1099e009c050858f0372023c1e6803d09760b341968b2307f20c9480e81d9197d0cb62da807085cb41cc17240bba642017c14480ba85bf0b7c76042e58b1e0e042da82d285bf07ac671421b971217f41e6821a85b7009c00b850506e6009c00b85050142410425d823b059b3ecc7de8d2b22f23e2a13acd2b166209d20edc3e703b50b162c783810b6a2e2215fcfb31a563e2caa48fc4850b14ac6108d3480eb34947db8fbf1f0a01d47b6427f9daa341476c95491ec109d67d98fbd1a563f14770811d0762575a12bc219008908ee5c08b7f0e122df20dcc1b902f9076e06d8422837320e452382b282fb3b546828ed91ec200b49fc4027802e009c0be89fb078a14a49ee869b0c0e163c8498bc309f213340dc82850de6393c2bb91c30c9e48045a286368373181c1e2858f0a52424c9ee8bc309f2444c26692e105b6293c38f953104fe076c72784172b9505f601386070b1e005c27c937b09ee171c1d281b9048258445ee817d18ed06e601386070b1e005c27c85c707120f1429493dd21262f0c26681b9050a1bcc37b8e4f0aee470c9a7920106d2104c8b1867c8373009c303858f002e13e42e3838925920f1429493dd21262f0c26681b90dda08ec1698245aa1643748b1423b8a520f1402481d506d243740c485770cfe19ec13984170c6d06e61e2852921261c0c318862103720f142949093009207541b4916521ba09740c49604804f009c11d90c10a4108ee4fd823a847b07e4047423ba182005c1e28043040a009c1d2858f099a2bcc888843f087a4e0c0bc85cf1a6a08ec0c4805b06e908ee21f8043040a10f49c1823b049e100c331423b887e010c102843d270620e444b940f0342096c12c8344844f4d644e441e783ce36bc0978e3283cf04e40998d5683370f940c9c3e113b905de5af8b0f04562b220a3c3610dfa12ca082c443169903de41c904b0349035e41c90bd0349011e5db8bb50e162d7a013c017099a0f142c7802700ce0ea40fc91e3008657d410280d7008e110c2bc81e7270618dc177824f0cb20a7402b936881af009c00b808d2bea010c1d4806723c607e48f283c5037e0cd40a980f701ae4b8c99f839914460c8c25d810500b60fdc0a3851f057d04161e28043040a4e3c02690ff0bda0c0c8fc809681af0f14021820523c6137c06b9383032605dc1f2805921dd03de0fc83a900ce163c17782750b9503862f8822681bb096434340d7878a010c10295e900520cbc8f14097878a010c102805f21de063406d82f6804f025c00b802701ae0f14126858f104a0c72013c097004e035e3048322804f025c18283c50086081400b80270a06141426784cd0b1e20948a18b9702120c8c18e8129011e095c12d90ff052a099404c840f236a041411a81910b7e1cfc1f683550de603dc0958337059a3b9204bc0d7002e009c021819304ca08ec04b81290b6a18241e28043040a005c413808f00aa145a04bc027002e010c06b858f078a064c13282df012e16fc06e9087217e137a06ec017004e010c06b858f078a081411d819304ca0b7c04b86c72706026c85f8028812f09340cd823b078a08142c792e328ea0e2428f809b012e4e0c07086ad21ba1be424a40d781ae005c0138503099a03742da840f025105de02185030a0a026c05e83e128e615441b1801f00b6067206ec01701ba4e2406b8109078a010c10280270a061414266858f0252023c132840f09fa0cb41a285bf07da51cc8238377048a0acc07b40dd81ae010c00b802703220b9206bc017004e140c06e86090b6e1b9c3418017099a140c1e28043040a16d44fd81770b6e1824047882700d214ac02a8399066a12ec16280d681bb009c00b850508a64e2437380dd047a0904228c2c51da9037606e83c5008608142c7845104e5114e1e28043040a005c28185050322170c5cb8059011e4e3c9ae806909fa01541af44338e9211543a0440f878a010c102806b2bd205da1fec6870e810fde05494aa82ef01ac0bb439980860f142f5846f06d10a762dd85b9053a06921c1d4fb214618021bad0dd21dd03de76a80f708a50d6e2c78bc30d9a1b1c8da82452aed089e5a4822716410d3e4d683751475)) (q (ReplayFast.packedGroup 6 0x154c290918a81d7038400b80c90742467c8d181050142009c038805501d6148423580f112fd03ae00b80e101920e841e480a1004e468c082807100aa03ac078c5bb00b6051a075c58f060e18bc34d8b2306b9038606480a1004e01c402a80e10a420b6c1b988eb0b762552070c0c907920414050802700e2015400b858f011e01a401e80eb29463be40bc80e10b72154c295844303a60764038805b036603c40ca41b398a2319c1ab917917b5065618d86370a7653fa070c0eb00b603820bcc3c9053a2b3c10a84cb062a067a0a3c3c90b1e06940cf865b04de007c0b880650b5d03c62dd862321420b6c57b8afd0a822be2075c83920de193c0d286d90b8a154a070c833213e188c31786d88193005c0a381f92582005c0a380c900b60284013807100aa1abc8f281090b1e04140bb817901e212ec0fc906f01d6038457a41799f663f141438fbc828f005c0a380c900b6468a0a3c0a1004e01c402a80c920de163c0a3808f00d20f342308eff02f216ec0c6835082f30284013807100aa0b6c034858f079a1184050802704fe0e5415241478976023c06480a1004e01c402a8eff031a0284013807100aa41bc075c05b16fa2d243868b808193041400b80c9224a0b2c00b80a1004e01c402a81470b760324b0b801f020a069441c80eb05b609d42f784b7103d0326050802700e201540a385bb01924b0400b81050142009c0388055028e16ec06491e50d5e019c08484bb053a17cc078811103662a8c1148ad882232aa41238ab281e33ce479e82871e75032600b81050142009c0388055028e16ec07891bf0b72163c0bc8069079a54fc16d829d04fe0a2c064846115e628345ed8111180105e600b81050142009c0388055028e16ec0d28839033e132c16d82bf04fe05e4552819506220a920cacaeb0a862a820a3c1050142009c0388055002e163c0a383cd17860634a7d92830bf6095c29c418da5c20c0417f9600828f163c00b810502ee051c08280a1004e01c402a80171dfe467ca078659224a1b6425b869b06a105de1d4965e828f051c0828027002e02840bb81e3057e09fc0bc82a506222d9c5b58547156905e67d68f851a4a104486b41778b1e46642e591bf01e20e24168803905a5051e050802700e24f8402a41058b1e0284013807100aa16cc2df801709e2140c082831700d208f2082c0a1004e01c402a85bf0b66005c0a3810520de0634047806723ca014402d805708da03dc0ed847313b10416050802700e2015400b85030b8216cc2c781050b7e051c0bb92c1011d05de36c84bb0d360d440bb8ece828f163c1e6852b05522e22082d09720ea096c12c92e1043503de25d8b7a80eb026c9c140718482319202ac027002e163c03883c900aa01d430486f3178620945c494fb0bf614e41ae8c7f008901d6191805580e20f2401380170b1e015430486f30e8a1d045c494fb0bf612d49e793250b8e14e41c4862304a2277c4f2935080ab01c400b858f00aa0bbc03a81b900d200f429094a3097e041482580f70a4a173c2a9852b054e06541a98129104e0aaa07bc017020a074c0ec8071037201a429084bf007a528c03a858f00aa0bbc1e4802701420e8488180f70be20c6a082c071037201a429084bf007a005c03a858f00aa0bbc01380a102f214942a9852b06a604a441380f7233e04140a3959d18e503de25f8373059a03dc11d417980e206e40348521097e00f4a51801700ea01541e4802701420e842de910306e603dc16881a500be05e4146831a8373005c2c7805505de023a0a3d53f22bd0416056934e80eb005c2c7805500e20f245e185c70b920e24082803d29461284013858f00aa171c1d08373002e163c2e383a50742009c0508074820b028401380170b1e01542e383a10b9201c41e48bc307120e9408286fd06e6093403ac0f7263e01d2082c58f0b8e0e141e4802729f617ec1ae853904d2051c319912280ab01c40138017014204140dc85b5184201520dcc071020a01a429080170a0614142788027014206e41669041097e0fe2082c071050a16d40478525002e140c27883c9004e02842c780670a420e742bc8443020a2fbc28d8c66850b005c28184f100e208f604781b98b1e019c1d4831682f314ec55c8ef880eb3f247b68fb70d722e4a038c58f00e218240dc85c70742009c1b9817900e2163c304801700ea06e42e38381104a2f0c1c4824d002e453c8a1961882f301c4304858f0372171c1d0802706e605e20c7d34f0cc60a120bcc01700e206e403a823d0c12163c416803d0b8e0e045e18389094208f40388609037205e4219803d002e017c03886090b1e06e42e3838900ea0a3c0c7853c851f00f400b805f278a01c4304858f0372171c1c08bc3105a06840b78344850b54fc913424d83b2438c25041b9802e01d40388609004e163c27885030322170c11e8069079a00f41d7852b00522f0c0dc8b88847b005c11e807483731a948da83e9089905f66928fb728c63e1203ac0710c12009c00b858f2c2a172499f947518220e241d482c5178600ec376938302fa01d418e825b051241cca5581b90bfe5afc0439477298106e69c482e482fb07640c6840505ed01d600b802700e218242e4933f058a42ac2c78c1117861bb49c1803b07520e2426794d9014205f4159809b049a01d206bc28f013601d6871851e80e3) (q (ReplayFast.packedGroup 6 0x7640d1421b841e54ba10ac1e925b24bc43f387ed0fca137486690e9106a36bc62b8a0929e507661b786e483ab4bc475b41d383da3b620ded2f11e35012607d8ee91e0606640d183a3078e0dac02483650a4e0af4613419983323b1a0cdccb91eb106667818199011e001c7e08d4501f63e843e68ff70766001c7e095e52cd23ad20ccc1990336023a0dcc033036743a441a8a088347001c77b419b81f63ba20cccf030332066c047419d805615ca0cdc19b08ea0684003819c83430e7c1b8931709d611d4613419d90423a84af28d22833709043e6800718d60ffa0ccc08f1e0606641b89669042506660038fb51a4606560f78193a21e4ed20c7d3af1db106369c8835e82fb1b74557850722b505e6759811919b1011e0038cf52b6239f200cc707176a00640238709209e2eca0bbc505289100663838bb72a1a424400c40478e0e011c00cc01907f1049609291e5011103be25e80ee82bf3dcc637414b8e0e12ec0774147874a00b49a292f903c604242e49475068104fe38384bd0e0e03ba081c15b268903de9808f1281df0c8c1898b5e81430f1c02486e307621f9405085e30f6a081c28a90e109220da2061c66725a102861e38049077a1b8c3f687e50bc620d43da851521fa0da41be80ee812b001c7954075805e4bf469f4071802e3b3202ad10925b1014610f8a20809750a47a94027896e0d4200cc7050dfe09643108682802f163c00b80270032028430384ed00e2014403483cd00aa012c37980c30d9a0cfc2ab87350186005c00c84ed00a201a42c78607004e0284038805500961b3419f85c5070a01d4418937b05b61bccb0383cd17860254043855703ba51dc3968a6b06b601644138a0502be279a061c0a1004e006400b84f90c0e01c4028805500964dec1e686f30582163cb038075178602540ea93250186450c1908b8b010e12cc857823481871bcc0ea83cd075a1d04139855d0ab60ee4990404b80aa00640288027014201c4303858f079a2f0c04a801726f60c8c18984bf009604a44138a36809705240254075879a086416e40558032014401380a100e2181c2c783cd1786005c27684f900aa209403a80c30d9a1b1c39a872f0c6e0c748a18291051206942e2819b0a55030e00c8017004e0284038805126f613e403a82db0c0e163c1e68055104a0c145e1809503aa01a4992831d064231fc8a78295240212e411c90ab0dda54c4045815502065a7c0c7810907da030c3bb868e81871d5c3fa80731a46464469040758646015600c8051004e028403886070b1e0f345e18095002e13b427c805501ee1b343638637007a077425c813f0f7254c4535808b00b248c403a85c5032614aa03ac01900a2009c05080710c0e163c1e68bc3012a005c9bd80550d5e13e407b82db09da01a42d8803d03ba04fc3dc953100ea022c91886cd0d8e18dc96591bf01860faa09fc01900a2009c05080710c0e163c1e68bc3012a005c0ee80f7097220b416092830e8e19fc2ad932101ca06f207bc0550032014401380a100e2181c2c783cd1786025400b81d500d24dec27c81dd09760634941821905b60c4c57485c5062a137c0d0918b0689015600b801909da01441e6858f004e028403880690c0e2f0c04a81d526f613e496485c7070a0154416803d03ba10cc25c867f0cf61d1498c82730dda18dc04f801b01ca58642ad85ff010e51dc1fd4055802e014400c860701ee4b240f184ed079a163c01380a100e201a45e180950b624dec01e84bb0626175438186310c42411c02a841b16a22d541fc86850532109c4ea40f7802e006430392c903c613b402883cd0b1e009c050807100d22f0c04a85b126f603dc5b7805481ef01441e6801927ba156c303858f004e02840388bc301ee025604a83f0820b11141c940f187960dda075c67304850116221804481c3018c3d640dd83d6186206bc0192c650326035814a81870fb48568ce280eb3e046878f611f0604fc19e807280ab3ef469594631f15014600b801926f6023a022c09f08290066050802700e2015406486d10c12005c0288199002e0144050802700e20324304858f079a2f0c00c8045105a01a40bb82db06e6093457d404580320284013807100aa03243688609002e01140288199002e0324304858f0142009c038805502ee0b6c36386cd0da205f456784cb044a067a028c0170192182400c858f02ee023a022c0190142009c03880550192182400b858f0cda1c64022801700320284013807100aa032438c86090d9a4f3c34381a104b6096426586ee808b0f3441694fb0bf6011429c40198142009c038805501921b1c36886090d5e005c2c7831f01c2019c8f2810900320374028807508d9006600b80e100ce009c0648609014201c402a85050d8e006406b8373018503766338c6b050e31a206bc01701c20284013807100aa032430486d10b1e0c7c8f281090d5e3eb47df82871f6d006600b8505004e0dcc01380c9014201c402a80170d8e19b49c180670b821b3406e866d01ae0674343801921fd038601380170a0a0dcc050802700e2015406486090b820b6c57d40c39706030c55e93830136031a064c323019102ee80e80ba8193032407083a90792019c050802700e2015403285212316005c08281f920fa068c01192490349038606480a1004e01c402a801701c20e848cf80eb00d2) (ReplayFast.packedGroup 6 0x81c14281dd0446054c54b8a7504961cec394873515362a7c5088a9c850b0f5c3f7877d04463b6ca598e0884f700cc0a081572c86000413d828519724b9c73b4285800e4b9c735427baaae4fe20a0c03301c2050407d88911daa088c13d858d1c0509fe0ee8c24849344ac24d94c302b1084e1d3960c81c300140708eed01c23c44019821301c20fcc5cf936282af055c96c42139e0e038600282131dce084c070800500660ec41244275800e3b8a074c58101d1095e0468cb91b69084e070803301f6084c12b8d81000e3bd41eb8cb90fca3c4c3b096a284af36041d88f0f04a35a04b214225a50e37da109c22501c1050607d8d7e81c3050407041c986de373c9c7923d0a8903860708ce704260724112d4f10065038610981c901c200ca109c00519c20724019800504a23b9a070c3b1005a4cea063c0c701c1072600288911dc9004e0038fb8800b075400280130373001c77d40ab808602ac0588224806312c4942923a800b001401881cf2a0506861878168806307540028013006200ca0c6c1ed055900c61eb87e7219a1fd40038ef500623b4a004c7e7219a1fd42b781b88007000c004930a818f3f0c24392568063549c4028596800b004c0028243011e01a4018836d0426031a018c013011e59a41b682411ee607240594005802600cc1d881ef000e063401883d7283e579499d87e71d3e00143b7920d22e237b2018c08f03de06340188257073e0684b1e425786da58240198013031a07bc128804328a61d5c8f080730216159c6f8425183de0ec4a0f418d802600cc0c683d70fce1d5c15a81b9800e3b4a0c6c08f2cd20db40f78013048201a40108f732c1206e41af832909720632126c1c709ae5972063c36d0086031a123d35d2a5a4382121c00719c508f609091b50d3908ee02183e307be0b8c014418d961e06340c8834a8027004c78340bfa1ba545c05f411d823a08ea063d63d07020d8c87d90dd018e08f41ef8235069508f67fe846684774e1416c4239881a27845d7842b173908d63129660806307fc47c4013802600c491c8141897208ec11c8f008063004c0a08033011a00c49ff8401097208d45d38257048d00c60468031047a090c0468f2300b2016c91d81cf049a071c5538077137a030455a82892891093674e8add1ad908f625c824d047208ee1218b0e847301dc76a811b14b5004e0099239047106361b68043161e25fc0478021031a41741ef90dd009a4c740c484688473004c059c36d0dc9004e11c84010026023a018cfad15ba3722009c239028200cc009823b1a3e103401e8069269a00c41a6825104ea2c2c0c88265196e1e7440040319a620e7c1a38ccf038e07fc2c4401384720e7c1a3934d028200cc0098ba100b2278c215842717662e9c328868704ba1082009c9ff073e00c425e81ef269a02cc6338013069a13cc69a823d0812470431b86c90e9a38ec09993031daa41fca54423d869a00f4034934d04a209d4585819104ca3b543ce823d1c75004e8b88e9d002638ea059c39f068e00c425e81ef007a01a49a683b7081a48a4059834d04a209d402c89e11daa10ac1878baf0e762d5a059d1711bde4b6c81f8c75170e1d541038e4d06fa16043da80b280633eb420692291c9245c488a8123246200c452b4275ab56108412e80db0d0e064458d842b139509465828b9d03224374014423da96641fc0394013805606cc00990b4847300cc11e8238849b3ea456e8dc4847b12e49ff823d2b5a347a11ed3ff046a10d41f681ef23ed08e625c8141006608e468f840d17422e9cad5841b0842278c312825d08561a1c5d9423983de080458741d3886a47da0a0c03306e2074c88b824d0472050422786e4828332e488b8141077e447425c8ea71fa604e40f48583041e2a5c11e921d164909361b881d300660234126825104af202477942519e46113c25c93ff048e2dda126c2811e01091e2068db6848707b476a4235897208d211ec20f06e230940e1822d141e1e643cb800f00021dfc3f081830aea177a11cc37104724c7411e905d1b9e557c1c0854e847b500c1a58381228e43ea11cc04306e2416c2ae9107262d074e0e98371295a12e411c423b83de339211cc37116f508d6ad68fa883a70a040e9421584da05ca0e9c1d309720bd20e9c1e903de333a019c0331d8d072619481b8838b48f41af403380663c620dec12f295100ce0de82151e0600cc04681d31db20c3c77484d507b2442c3f387ed0fca07240e290cd0fa243a43b0903b0b560cec3b683790b0e161435d8d83185a30c41f7820b272a3eaa10ac2151e050896236931c842b068c0eac36d03a900ce0198f16837b06f478c41d596f648e425c41bd9e0633a41ec87e70eae0ad476c41b9811e06361b6806900420f1c0c69608836707bc0e38780833341741a540498fda06e43f240339e0606640198049036601f40038f3d06de3b640938223148a043470c41b3811a3652024c00703b23cf2019cf191e0608d41128049033206f40e98cb906de075410a8f1b041e00cc0ee8ed90eda1e643cb90cd0fc248bc878952e80670ed4604803307a61fb40d987e4842b32e40e981bd03aa0dbc6ee8d71047207742678ed9184a2dec2bf830f0cf60abc5a541d5842a4b9c7d141bd83a632e41d39117262e133c0ea81e9037908e69788dda846b068c78142259e06))))) (q (q (q (ReplayFast.packedGroup 6 0x166c1b690051e460b1426783ed001a1c1c25d83d525e20f7c3f381e9219a556c3578019222e3abc0ab8d6e87c302c404783bf016202542cd836d200a3c8c26783ed058a003478983dfa30a1ad41ea81e30fce12c43fa9658858b0db4791900500861844162854d00be4174aaf419986da582401080430c2254dc0cc4247a0ba017a0ccc54d0332017a058c08d077e02c458c819528e102c61b6808d077e091c0f7836d077e0234123859b283e02c478680312bca003473796690c2102c61df836d011a091caf280b12cd25292123cce72c1214541ea87ed0fca20d43da8cef0b06177c1238ce8877f029c1df83b319de065478943dd840e51340a783aa877f029c1e190fb0a2a010c1df81ef19ce33bc1ea85830fda20d410d85df192a081ca2684590256527465643bf814e023c24183d50fce1fb43ab87f5106a0efc6388072877f029c1e190fb0a2a010c1b68ce719de160c97885df099e081c1a5845907da528465640b199b2507c75940a786da010c1e190fb00ce40147918fff00be02c4053925d0961031e3f687e5106a1d840634049aace01221dbc1ed076d0ee60f4901087330e6456c43b7ac52046c20f43afac523b4a1d6c3d71f450e6690d8ae883ab36141078f1e804f075438384b7004e4b841fc4395a98a4b621c9ccdf23c2399a123c207048d04ee09d83d887230ed41424389a8523fc21c0c0072a1236e2177d4b305dd0dee1d9961b00024bea1bbc20f2caa018c00383b306564b64b0d949f2aca1fb40008035106a303497d8fc309b613449bf83dd2971048e220806b0246026424d9163273a42ec36f8272860f0c1c1eb4375805a4b645dd93aa854b00b4152436b802e3bf21b3d29d20750d86220812309450d7621d835b83620e721abd2bd025641da1aac2e7255107ce0f9956086a704e41eb866725fd0d3607d8d768363049c0d892c086830ecc1d88f58867f0f241e18dc0867b3c4419bc0171e250cd61da83b31ba90cbe0fb8c1e865b33ac1068cc4850b4bf46734253859e0612056c0172a0502a6018800c814b10041cf8441024647b2050c673050900c605092d88037006c05480a5015a00c200dc01b0a3e094a18bcd01014233ea15ec3b505790a5622383c90c990a1e08d828705290b9e3b0813905ce4e4c9984307a14a0c1a18ad2d922ea5702188ce7123463c620fbc109021e4a04660411d83ee0472143c6b5050d0c3600b81b8860f0ec4a1842ff800e3bf217ac0171b0d0bbe6b080171abd0bae6e080171b7d0b9e21a967085cb005c77742e3824259ea16fcad700ee286216ed62b041e20bc3af876c85b31c1c305800c843b00f40a495c504ca0874a2642d387860dbc9c780430acd0b3608d813917965a8a164c0071a410b162ac856521f60e04a12411da1ee0df408e42c18d7a1d743ad90df206e116c43242bf8d6e1ae47a842bd8766366a0f8c1f11cc90ade1f7861c812b0ec404a42af83d629e2015c75700550ab601482ab8c6605ca154c0071f010a960f593aa8547083c677429fa2723b740f78d04853b476c4ed80b8851b185c00b861484bf07ac41d8072808f33d423e8046847b001c6be41d98cee3db20bdc0071de903f6164841f06fa0dea07ac007199903a61078f128097012c79b40b381be09fa015c02b10cd02561da958e809700b40258d9a801b00140068eca8067019c11e401182460922006c00d011a0752006c00d000a00cc008809524720a3a04acd9115ba48e479c4011851a001400680b3051d00360ea808d012a00140748f2f006607547618d8d0446054c7088127087204e403183d72c8603f43f387e5001a00444f9876f263603d2074c033000a075404a8ec301d203ec0bd8d77065604e4077822302a607641b78a8e83b304e40318e1b07ae590c21c87e70fca0034a4f80fd0ede20fc07ac0f5021a180a0bdcd9301de07647a740e9851e3cb47a280fb053a10e41118e14812b001412f8033000a025422784b9086a3b0ca788d8d00c605ec79b83c50272018c21a932f2c861f9400880e92615025614f80fb012a3cb214fc435053a001c79596b71b1d0a7679c92631b210a561df843526e60a543f985832ce10a5609c843526e6046c3f987fd0ec21ed4b38877d23ea4e54042848f0b0e059c01a92ed05d60c320eac005051a0a540ea828e852b097c047400382320ec4a0f92d1050e167c001428f800e3b02146c0051d850a16338836684a30e4426190fa83eb44948b88401024602640fa40ef87620942070cf4f19723d4a002c00501de0384776417b9302527a070c17b011a0a1401980ef000a03841eb87ef0efa3b44a598dfe81c30384111817a830f3dcc628417b82f60a1401983b101de03840028f67011e061c1ea87e70fde1d5c3be828d1a0652cc659428dabbe01ca0c3c0690482001c1d8844107aa1f9c3ab81871ee6048c88a80990936050c145d4c12a8d05ee0bd808d050a03bc0028033076233840f3d5e51cd1061e0c38d0e82f703bc00282a302f6054c0f381fd14f905ee047817b01c10a160028ee501df03ec0778d8701de03ec0708033050a2242144c2231cbd0a1676e81390b1a05061118e0a81df03bc0a0889101c200cc07d827b87ae1fbc3be82231aa235e4b4994a88497088c38d40ef81de00cc07080fb028222441d8827b02ea04e41eb96430fca00043b093412662) (ReplayFast.packedGroup 6 0x54056836d0086013487780a10832032c09bd4a32915032e001801b0012005c91c8dd2815b001c00480030159005605480030012005c0658cb9002a3d442528eb08197001c0018009002e3d042528ea28153000c1208009002e001c05480ab019602340758d3c819702a40018009002e349c0e78fb88157000c00d82410012005c2e98ca5012e0baa054c0030012005c03780a5197200540468d3c814b0234693406f8006006c00485d301520baa001c06f0196000c0f781370012005c12080a5015603ac03483c521f6010c1b690ef09720d7c86e8af50312064418b931c80df002405280ab026e064a001c137019601bc0018ec683270f1487d804306da43bc03481c480df04dc00480170482029405580eb01963d341d8806e826f0294004824100860db487784190142013405594a304e643fc06581371cf2064a0cacb8706f2579209bc241014a010c1b6800921de1064050804d0156528c13990ff014a002400b8241015603ac065813707b21f9c3ab91e1056a3a3209bc241014a010c1b6800921de1064050804d0156528c13980cb002e03ac2e980e12c1643fc74040cb8012005c12080a5015603ac06584b9011a04dc1e290fb0a5e010c1b690ef081232e45bd853721c204ac1838ce8819702940558009048206540654137814a02ac0468009002e09040758ce6819700240528cb9078a43ec28a80ab011a04dc00b824101d606641ec87e70fea43348ac8d090012029465c83c521f61454055808d002e0904075813703320f643f390cd0fea45643f6874f21d2032c664419999a234ec0e384d70fe20f620cac04306da43bc050804d2946063620c948a826f02ac0468cdc81d7010c1b680a119720ca400a40ab81560296067828f032a001c05283d90fce1d5c15a8f6a814b03ac067828f000e0f643f38757056a4c0c0528e2281d7006c067800707b21f9c3ab82b51b3d033e067824281c746146e1860b0009032e003801b0012174c0f484d7038e0ee4885822d0a92161418480ca819f023400d823c819706b406785228037006c120807d015200240478097878a43ec297804306da43bc65c80670746401479180eb047615e482e93c1012d02b600b8efa8037006c1868008803701f41c5801a80df01bc75e401b801202b41e290fb0a5e01f4054804306da43bc120801b2c0502b61da80ad04860f4c3f390cd0fea001c1da8ed301c658a406540e3800e073c77a40ad848602b400383b5075e3b02065c56f1d7902b600380ad209a3bd2056c007076a0dc41e887e70fda43343bf90e9015a3cec74f8f6b031a3eda056c0ad001102ae0548009078a43ec297804306da43bc120808f0037019c1d190051e4603ac2bc80ab21ba417400d80b6815300241e290fb0a5e32e41b6801704c20e8c0474053a642131c0654047a50e02c2004c0a905fe001c1d9800900a6477c12080a9034e46b4071804707b21fb487495e51a4a04dc68240e39cfa33340718e8a80a702a477d800900a6073c0548199048e0a7c978424799ea59449784199a7fa0022029c0a9037202a4004828102964b643f390cd00a639aa0a5c2831cfa07b4745413f827e0032054d239001100561cf94252c7a09448c04009800e005477a8007002a3bf400383b3002a00240a58ce2801302340044019811a338a004c01502f600640048015047a0ecc00380a900da052e16d941e81530ecc00383d50fda43a494380a90486052c0cc820f061e08bc0f182cb037e37b20ccc2cb1cf9052e1658e8a8153001c019cec100663b4a03bcf3f1eda00ce10793ae801300540038efd000e00541d980091e8236fc96c81572c5a1f9c3f28fc11c7e1d5c3b09257204a04ac00092b9257a349a004c0150066002496c40538b06404477c40338766001c00a82432ca2507a00cc2ff002b0db4029801923be52940198015067a014c01980771e1a055c6c0407780663b1200cc0190067014c1b6803300ee01b4029808f0332052a03bc05306da02a4019d1df294a0db41d083490a0213bcb4283ed234a014c02180a1011e01dc04a91df04820f543f387ed0fea43a4a50803326c63d6475b8ff5038e4e9c76c4033823600cc7154077ad0a0fb4029809507aa1f9c3fa94a106da0e841a4808f048e0b1403b85b7096204249b181bf1c0d01de10f8b2500ee046c75e820f1af101de22e8a5b0d5e01dc60842c580a612e2054c0151e42014c00a82c5011a06640548d44858b014c04782c50297052c006424786da3c8c802804321f60d8c7ff824680a700541df8f11002a0efc0298f2087c310dc09785912715014e1df805307660f7e832941e80a7014c1dfc36d00860f0c1b184130482029c05083a1291a023c034806480a7029c00a8cec80333c4400ac01500a6025400c859b07aa1f9c3fa90cd011e0b1400683bf0e0e3d4c7a68d9309761b8c09c8a97268e2eda1dfc59b058a00341b68f2307da0efc8a98f58877f166c1b69005058a133cae1800c862f010c1b6917e816348f41328de480a7029c04780158032166c0468015068206641ea800d062e014c7ac80031ea5014e1ea87e70b36003486695cf1d79005600c801507663b3200ac01901623b142c1836d2c121454046804325b21fb43f288350bbe081ca26845902560efc02980151bf50efea4e8cae81633b3400cc0b1011e02c41f083bf012a)) (q (ReplayFast.packedGroup 6 0xed41ea87ef0efa1f9c3bf90cd2c86000400780070092029400a814b010202ec16c831302ce042410940bb9d4a3dc47a184dd2252094c2d54081800e0ed406392f109ba39f200ac003057600541da83d500fa000c65c81390fca1d841509330802b0ed403e8067000604e400a83d5000e03f43f78f2b03121df4a5991291c5a042422081cd2759006e00580490036020400581a2810332e41da83d30fce1f4481a8e83181630241bb8eb68093002c02480fb010202ec0678d850016012404080bb01f6033c07594f11e1d03ae07d80bb07ae1f943f7877d01d63b6c0de82231c1103ae07d8ebd044606a470d40cf81de033c6bc83d70fce1fd407793731b01033e07780cf1af213541eb87e7074e1f4419d83ed0fde1df407783b103da52cc1ac86af29323542067c0ef1aed02ee78b80fb1b060ed4ab783d300021f943b092ab01763b641da83d30fce43343fa84d5019e58a478640cf89123d3205dc4d507a61f9c3e8833b07da0e9c76c80bb03da0d6435794991c0d02ee1118e1881032244024c00b015a01bc076808d003605d41eb87ef0efa000ca5982231bfd011e3bf824c8037000c774400b8016020407d80bb003604ec02483c31b9e1024023827f01be03ac1ec404787860dbc021836519720cac00192e7008e033ca6f82d30e35012600383d90fce1fd486691591b3e0f643f387f5219a456494390770256012200dc0bb0036002c04080fb02f6010c1e18cb906de0d9419a85151b020f4c3f6883504363c4a05dc01b0016020407d8ec50276069c65c80bb080e366c18a8ebc81770f0c6e78409017609fc06f80eb265d02ee07d8cb9057a0cac05d94df265a0b4c6f341a7800e363c83b967509fd04ee005889101030664040808f0012010c1e18cb906de0d9428a813b0323000c2fc413b80060ed41ea87ed106a086c77740818006001c7958043078632e41b783651e6e145496c87ed106a0882024c007257a388a005c1910092020407d800b02760f643f387f5219a45641f994a11b4641dc09592bd1c4d002e001813b001609dc83b96751c3502060c8804907b21f9c3fa90cd0fa202048ac842d1a1102062168cfc8093006c0c880fb00923c3c26a83d928b21f9400087611b020ed404092ab0a110666046806e8323006c05680ed81da0f643f387f5219a45640ba418d800635ea07ec6bd023603f20c4c003055105d60018ed0826f000c73440ed80063b9a075c7e90fc602a61f9842e8093339c00dc049003603b407d8067074e13042c0824101520d3409b8cb91af236140f680eb07b104de03383a70982160421d83c90af2024c0038bf1074e019c19383d28153019c1d384c10b0210ec1e48579048204dc0218205015104de03383a70982160421d83c90af2001c1d38067184202a2076c067074e13042c0843b079215e41208009008608141d38067064e0f62055c0030c4d02a6193932e803701241e4824100de03ec00d89fd0486010c1028c9519720ed41e987e70fda1f943e890e90ec24e540548bcf17a633ac26a965506ce0ae419d820b041216142c387b307ea0ada054c3b507a61f943b087e70fa233f426a934106760004054401b80de001c00d80f525ce33d200dc06f01f6012465c93350036324c9738c9680370ed460683d3000200bc00d87e48093029402480ab01f603b46c483a700ce10ec1e1839d0b0253e41da83a707a61f9c76f90cd0b4e1abc35b8127251a3c92076c04905fd03ae8b9903a819f4b9c6ba40cb83d207b474840bb81f63a1c15e932c8157000c7774049aa0605d402480fb0176032c1e194f90156033c29f827f06de373c06f938f081214542c183b325b255943f387ed0fd2433487488350fc635e4a7995010bba284421840cfa5b24bc43f684d521d2368c0ea876c8157083cb2a80ab0a2a19a49c7836f18660dda065c0bb009203ec0038d7d015619a40038c1d06ed02eea818049051e53e405d83a700ce10ec1e1839d04fe0dbc6e7938f0992166431084df1ede12d424b86131d9e0c8ca108b6e81774bc426a8ec88093000c04680ad0092367496c87ed21d20a843b64049809202b41e18003041e072c05d4049800e000c71e804881770ecc00180ab0a2a4e3c1b792f1298e150c77540ad80063afa055c3b3043620d494d40499ec2001c0018c4f1e5602346d492d9140e0122054c3ed2556048c65740a5912201be0018ce080371d8404092ab01d9005600180071ec1002613a80038006002400b801b015201bc1d882af283d000e05280ad06da00540ba80030621029605280ad001200540c940a98012005c05280030482174c05680eb067901be052801b000e005400182410012005c7a08f5701d60ec41ef8f5080370054001801b0482002400b80a9089e032c037803d079a033c1b68cb921de028487d808d1a9610246a2830707620f5c09587ed21c2214c87482070bda02ac0068707063214d425d823103c616b40e180ba8157335c0e38e8f045901be00380ab00dd032e67f808d1b31005600a80ad06da010c120800921de1064050804d026e0296004800300360bd200ac01500120294036801707b21f9c3ab863e814b000c1208009002e001c06580ab007a528c052836d009a43bc050818c8197001c0048003002e01bc0528cb9011a352c67f8cd7038e0f643f690e9274e3b7200ac2410012) (q (ReplayFast.packedGroup 6 0xfd41f787e70fda160401a84d3106a0dfc3df85df0bc21a549bf8c2b22d500ce00583a9041e00bc1da92fd079e1fb43f290e90ec24ebc92b812f0066506c71240e980360024052802f072102ae01783b525fa3b12052c4830012006c03b94d306f501de7408cc7250e1ccc83b40098036002403b800302ae3ba203bc3b500063cbc1aa8f308013006c09b80ad0012000c03b8ee7250e0b4c6ff4077800609e41078003072a071c775401b80fa0e2c00d80a500ee580c055803306de00bc1da80e383920e3c070c00b181a133c19884bd042102ae1da83d50fda43a405580c7841e055c0c740ab841a3b2203bc0a50036002c1d28241087601dcb0180670066010c1e1836f01420d6a019c00725b21fb4874803280ef10ec106800b074a0904675806700ee010c1e1820506b501de1068007076a2e6c03b40a5818e029402180ab06de028400583a5048210ec1e180cb802a580a055c0ab018f39940ab8e7081570294021800b074a090421d83c3040a0054196801a814b001c1da80f51cfa0f3c1078e8b0fda0c3c96090e929e9006e00d8081810201f4005801700060f643f690e905423b449d78ebe8103000c665800b048204d203ac02d0016005c96881171d21015601694952a99012600182e50015006e0018e692b52583a00ac06706b5004e005801700ea3362005c0150036002c00a80fb1b0e012405280cb0156002c76e805501020c3c1da800b07aa1fbc3be801304fe037c0b58169023604e47f4401380160204003801304aa3f02055c08100163b741da801501f603841d38067002a03ec120843b024e031c021836f04fe32e41e180cf0142039410f8dcf271e0e7435483ab0826149c2cc827d0df612d4a7383230605029602480a501c601540058edd027e18442e9800b1e320cf408d80aa81c7020402a800b1dba0ed400a80fb01c30f543f7877d037a050202ac0c700163b7412080cf01024cbc3f7877d037a0152067c043078608140338121257a0264223849b028a0a2a02ac00b1c150126024800b00061aaa024c00b1dba031c1da801501f60204065805507aa1fb43f790e90efa06f40248cb901c2033c01793af041e0e22070c0e1275e083c1118e62809300540058049002a03ec00580e12b2e0a22070c2231be901560058edd018e005404080e11972038c067802f0712083c02a93ae81c7031c1e180e10196019c0058edd074e10ec1ce858107860dbc9c78515076a002c040932f0fda1fbc41a877d037a120465c82d31cc5038606580150016540c024c0cf2b2e01247f640cf8016012475840cb91220052063c00b037102ae04083d70272390c894408180163b2a024c01500164a1ca149077005e04ac09c866519ad00560018eed0017002c00a801b80da224200ad10f001602b41c58003000e061c00d8049002a07bc03682b526064ed40398109048201a40018f691c423d8c1009281222a1b9c1228dc68093001c00181ab07b1005600a800a8037000c00480491972006c7774049801602b402484a51ce5012600580ad00060654734401b876602b4005800303cd005600192d90fce1d5c15a8ed08017002c0528015003602346c180031b0253c46bd401b802a002c052801b011a09ec6c1401b814a00541a680aa802b0124005807d0102001c00a80c7019604e41eb87e50ec24cc40678cb901d253c400d40cf800e0024a788ef4818f055c78683b71db1005604080150016029402480c7019604e41eb87ef0efa033c65c827f1dbe037c0d040cf8272001c03e8ed30b1a088c70040cb800e3bdc65c8f1a818f02041da800b041e055c76c8b9b0ed9020600580490a7e001c063808101960a3c65c80e1188a30d41438ebc81030ed41ea87e501023b1a063c0070092031c7608cb91d99032e0cd8f3c818f0294056832b00c601f40058ec7293e10e41118dfa802b02940248015018e064407d80cb07ae1f9c86680eb01de002c02480a5002a033c0638191000e03ec06583d70fce433407580ed09ba07a41d88db901c63702075c0fb214e358a067c015014a012400380cf01d603ec6be80ef99723622076d5791ae903ae003800304ae02346d440cf8016029400a80c70006160c0c8832b01f6032c1eb87e70fca4334a3690a70495032e00580a5002a064407d8d82818f01240528015018e032c05580fb297e4b1435840cb814a0a0c00580030406160c05584dd26e1031e001872681770894759408185ce3b1200dc003054232e4771401580360ed400580a5009200540408cb9017604e4b2183d5001e00043f387e50fde43343bf87d10ec21ed43be9331019e031c06580eb1d660edc74840cf876a0f543f390cd0fca160c0ab82e71d7a07cc74040bb8092020465c800b014a006c00a83b500fa04e4b2183d5001e00043f387e50fde43343bf87d10ec21ed43be93310176031c06580cf01d71374a47818324da0df4114848d084e05a2067ce912952088c6fb40c79d0e3af426e8283030a16ac16782c302cd02ee00583b500360f543f390cd0092029400a858302ae3af40f98e648103002c02480a5003600541da83d5000e1f9c3fa90cd010202ec06382d906460c4c25d86db16c6033c0758e8b1ed63b8426e8283230903ae8ac86b71f79033e75e82bf1d9d031e7dd8f71076e3d0a05dc7e5000e0ed406382e71e75020600d81390016) (ReplayFast.packedGroup 6 0x541d980628047005400180551d7d007e1c580148037002c1d28019048207ec0c04015802a023400d8015003e12e400c800b04860dbc5bd860d19d200c4678401f803600541d9801f07aa1f9c3fa80190016005c0118083043a0b4a011c3d50fce1fd4003800b002e0b241f994a12ae232d410e8ccc803f066400a401b802a023400a83b30032006c121836f078e373cb0484090a5a0f543f287b5000e01dc01e8019048233a4a4990e5296232b200dc00b074a005403483cb08760e742c0824300320dbcb0485150796373c20c800700ee0ecc12092d90fda20d41ee85de802b008c00a801f011e12e400c800b00360dbc5bd860d042100ce0048d7680370ecc1e887e70fea006a00fc0150046023c00483b300320f443f387e90fea1f8c00d804306de0f0c6e78365081236046bc83f301520454ab880df04fe02c200dc0070012002c1c0801b005e04848f28d6a802b008c00a801f00160ecc00c800904820f443f7877d0066010c1b780a10092360c11192c1036235440fc80e1296600bc6b340499b2a3af411181271aa6054c9aa401580160e9400c8241087600cc021836f01420f0c00a801e8067001c0048d7c8033006403780330092002c00b91791e25012600c800b002e01bc0198049010a0f643f387570205021600580170682018a024c0490032002c00b806f006610ec538828d07b21f9c3ab87d125f24d149af81470212056c9028e1e8103002c00b808d19b101d61b5800a80df00640058017009201960468cee8097023468040498032002400580171b1100ce0248019876600cc0258019005a0194969811f27550196032803d076600cc0258019000e00b4036800b04820a941ba92d92756303497d86d127c21f9c0f184cf07da0a3418983231dc22dac3ab919903b24d7c1c98205024637f2032c38b0033012c00c806f00ca01d4040408399ce4c246564081811a337a03ac3b3011a4b643f387f50016005c67383f3022a046c8c88cad043a33a2032c06f0032012c1d9800900160f543f387f5003e479408481212afe354200dcdb92612356200cc075003200cc037808d25b21fbc3be87ed21d2002c1d283c706c2001c03b803d00d2090466f8cad061e40b48948645296604ac06f8ce921c210ec0328207073a006c1178231025a0e6c0f181c324224e0c8df4019800e006403a40779ee62f6a03ac06f0016598c00f406f80de0234196804a80df012c0048d85041a358a025c0330096015696c87e70eae05d40f595f2809701bc046802280670ecc056806300aa02b41d98009001600cc66e808d23ca101c6c9810914d210dcb454033806602340254055815a0ecc02a8cdd00c700b4061405580aa598c0054055815a0ecc02a804b21ae07c475e4055811a00ca025c0ad19fa08346634033815a00246cb820d1ac9008e004818c803f002464a401b8786010c00583a50482005c011801f02e2144c032839d06d204b420980bd049e18da004c0090036002c00b804b00664cbc3f3875701ed012e00d8048806b04441cc4009803600240058017006a47940fc92c100964a1c30d404b80360cdc0054035806a006c1da800b002e000c68d83d90fca1d841518083010a0004095812f25fa0b8469f4035803600241da800b002e00d40fc932f0fce1f9496081bf0ede1d847a98ffb1c3d00d600580171a02006e03e838b003600cc01a92d90fca1d840259257025e586c000800b0012479408481f9037e307c702404b801600240fc8ec5250e06fc6fd40358066006c1da8cdd2c36000414240338012002cb319602803701f41c583b500fa002c00b800300364b643f2876100de06fc1508085025e37fa00dc0090016000c0fc8ce0802727a453b40098026006c00483b5097200cc01a804b005e565c03a83b500fa002c00b92fd1fde3fac1b781391ef22a3418787c11691012e004801b00260ed401980350016005c75996b71d6d00d6005801700063e747d183ad02721fbc3be938b1ed1004e009801b00120ed403e800b002e000c02580632bca00b49698eb28027006c00483b5006600d40098055005e565c03a83b507aa1fbc3be801b0012002c00b92fd1fde0b4c7bc81bd1cad01d6003800b002e4bf47dd40558036002400580171d660d5c05d403580120ed403e800b002e000c74d83d50fda43a47b482a1275d00ce005801700063d4c74394c91e6d006e019801b00120ed402a83b50016005c1a98f588067006c00483b500fa00d4019808100ea023c1da800900360f543f690e90016565c017807d002e01dc1b780e280ef3df40ea93ae80eb0ed4005801719b23adc09c8e910ad604946fb4035800e002c120801700063d0c6808e87188e3cdc01794af1eba06c41b780e0803700d400d8009076a0156031805500e9018e004800b002e000c0ce8e9a806b006c004800b002e000c74380551e6d006e004801b0876002c1d282410066010c1e18205019500ce00383b50016005c69483cf1ee21fbc092877d037a390200dc43b00160e940038241002e3d0c8608d01188e0f0c1ad400980fa0e2c00d83b5001200cc1ea87ed21d200d406380aa806b00241da801b00660f543f28761006a055c81280f31d5d00d600483b500360f543f28e8105ce01da019c0090036029405580e9041e0834017832b000e0ed403192fd28b60f3c019961b181a)))) (q (q (ReplayFast.packedGroup 6 0x32e4042803702a602cc25e828d000a02d618c8323150902ceb0180850e0e001407e8127016a3ddc03e95f5078a010c10280ab02a600dc65c83a700ce02cc05f90dd083a02e48ed826924b2453c22f89b5150a05844f740b3878a08141b493390bca444469a84030d9e030423d93cf0cbe1cf419c8095024605840868a870166135405e40b580860f141d3806701ca01649c790ef0bca107421e911081570e9c14a8222814f18ec18783092665029694484b2812f428c9f98106812b26dc4d884251365004e1d18097197258f2005c06500030254b018001001201b403e8012800300041f980a5010a002c05840a5812a580c2e9807d024a087c09d8009024204941d481230236287425c92bd093a032204ac0fd010a0254052820f07824b040f18123061e06149de40a58012021416e8122812b2244000407f8132048417194c105d2524413990e302de14f2011c11900a1004eb3180128003008c0009603010201b416581870012048c08d830f041e01fc166844f23be174c03a9027012a029c0ad80a4812b056c0554051861e097a005c12f2942490492b40018102580c011820f0782174c0008123061e002c0e780e90c9207b49de80490272029c071400b8246083c2e9807d023602d488b81210c220142000d60300da008c0c3800901e6412408780950eca1f7403a939b0002002a087c0f32092048425881e30246083c18782dd1686040a079c3711e460fb438080fd0782160c08780b0816b083c18782dd27a602b204ad0330296495a01bc12f02bd008e01b960301e602541658022812b051c07681d123be025475e811b02b6028421b812f181e0f042e9807d02ae1644053968514c605fc0b384b902a63b3c18288ab04c61b1c05a82c71531056e2e9807d0242087c09d815b143a029c25c4037ac0603cc01b814780da01f407781cf002500de07a858307460f042e9844f006e445c0918611012a046c35e817d028e0284a0183ed021d05f61d18121013229bc34f817c806f03d42c183c10046062404a9049028e000426b8121006e58c4532418986e23c8c1f6810f0e0202820c3c07d00250616095812f222a02c2087c10f025e56d4a504183879a155a0bcc12102f1033eafa80ce8303005c16c4097abea025a0bdc06b03e9007600e81da82f301ac0e64175847e0d120b8c3cb063505062ec848a8027004c0034089939e270c15889c08027022404281230276174c10f8141061e02c4097810d0026522416f415f827202aa0adc085204e020a0abc3c1028e083c0e381e5204e4a4c0a5c12f0149051e02393c30141000602380010205002e011902700c500060e381e900160004507400b838e083c0f4800a802311040084003800611420a0c003032d04fe00194688277000c2b8413780060b5a09ac0031fc504c60018c84825b000c63d412380063b5208fc0031a6504560018fde8223000c755410380063eba07ec0031e0d03de0018fd881eb000c7a540f380063cb2077c0031e8903b60018c3e81d7000c69640e980063f42071c0031f9903860018d2e8197000c7ee40c780063f6a061c0031e8d02f60018e488177000c61440b3800638ba058c0031c0502b60018e4a8157000c72340a980063912052c0031c7502860018e14812b000c7a4408f80063f5a042c0031d85020e0018ef28103000c772407780063c0a03ac0031e0901c60018f0a80df000c6bf406580063c22031c0031d3901560018fac8097000c68f404980063ea2023c0031e7100ce0018c668063000c7d9402f80063aa2011c0031cfd007e0018e6c8037000c6674019800633da00ac0031a61003e0018be08017283c116800f008e1e62004c0031e01001e67280038006018c01696b30016005c00d80151e25000e00d80150032002c00b8003000e0124004836f011a4d7469f83f3003e12e458c8d470c7a4bf49b1905d005e09fc0bc401f8016005c00a801900060024046801f000e012400d8d3f07e607dc19790e7005e1df4040827f043a037c66086451a1900260038003002a002c00b804a8007006c00a80190012002c00b859b000636d40198dd507e6001c1758da702360c3c60f90e7005e1df407680b302d5006e005801b0062008c00b801502b6018caa48f1a80370064032836f00aa5824296852726ba0f1c0188063002a002c00b8023000e057c01e8069048210ec20984e9003643948f8921f0212438497c85d102b6081c41d401b8016090402a83c7002a005c018800702be00641b796090a4e01a49ae841309d201b400d4065800e005403a40638006002c00b80151ddd01561c58031802a002c00b80650061012e0468d288093005400c80090016005c0018d1b04ae3e22018c0150012002c00b8ca7002a002c00b80091b4e008c2cd8031012a376c1e887ef0efa04941774031801600540048017000e019c5fc83a504820cfc1ae402380160054038401f802a002c00b804b0065005600a8023005a0ecc02492d302620054011802d00c656e400f803d07660064005805506de5824018804907ae4b44af287e7022e1d5c9a281e3016213e49e88ee080c7012400a802300aa018c1528ed880c700641b7801f2c12149c00a935d078e00f4050802300d2002c120841309d21b4c1ba4055802a001c011806d07660b6c86b401b803600640ee800b0c1a19ec53540498046) (q (ReplayFast.packedGroup 6 0x53c94c84b3098a46e489180290c62131c8cf85988057002c12c8267073e0d1c1b89403269a019c01e802b009612d421080332c8a00ec8cf850103c21a1c0188305008616dc02c806b00fa011a021c39f04d6579c9a684ef0a0234d412c834706e21a1c8e08042806309641cf834706e24d3402584b50056019c01e80332c8a00ec280868704ce467c0f086d1280641cc027803105e2023404581fb182100c625a807900621432027c39f068e0dc4015804b096a00cc12c934d00ce00f4b22803b0a021a1c133919f03c2500c39e850d00de00c601880468067012c25a802b02460e7ca01834706e24d34133907304b209ac03395e700d20bcc17e830105f2013c398803300760f340468605098a0804159865f061500ce39881770065013e00686d10a020ff2025c07100570e7c1a383710055002e1cf834706e2002c015c70706460c4c146936f16a62dac02c842b13ad002e033803d00e2002c015817b02a900ce2db873d056500ae1cf834706e2500c9a695e700d20f2c21d84b5254e013c94c847722021314367850b0c6e026c01e80690052147c0b78174801701c41cf9403269a019c034800b079610ec3e284b5254e013cadf9298801701c4091839f068e0dc4a01934d084201ec023830f0056002c036402b82460e7ca018067008e0c3c1a3837100664d34af3919f0da213bc280803100c634d40f2847f0212019c023808d0466012c015879880f70e7ca01842100e201ec03ec12300ce00f418780c3100605ec050407b873e0d1c1b89403269a01b40058017233e28bc037807922861cec18e829100ea01ec20680c3018e0ccc017407b9756146411c80c680f301e42068b5680f3023c063851916d101be8cf839f068e0dc439e873700b60164286806f081a030c04781c7005d01be5ac89d308562d3a005c371073e019c01e8069007600341e69009011a227439b85e900164a6402c8bb108c60d3a036c06d2286568c18e406d96a22d54212842716c24f544ea406b80d601b42138425137e08ac4e6406d80da10a4583822b158901b64dc822b138901ae035806d08562b0c1158b0080db2b1c1158b0c80d726ec11589c6802707b408d80130f8644ec3fd882b22b1019e000806e80c3000400b802280bb045c0e0405581d207bc2d1404f8c621114027850f0951013e22286a30739010e92186f10c8d01060f5808480771844006403782664be43aa875b0f6a1de4a4981651091008e03780090046023400340238246045c01b81230046047407a4023855e048c039875d0eaa1d6c86f8779206e4e2c095803b0126008c8ac8134804700ec187962b02060104011944c80831ed403080f704be10d4a04840d028100de0428123022e00dc0f580730eaa1f6c020808123be010c032808300ea47648ee840901e201da021c123022e07ac03980410eb61de428e812b061e010ca26820704bd010e03681290246045c039875b0ef205ac25c813f146e47dc190842708422952020c123022e00ee0f580730eb61de428e812b21c2008e1038022806f4754091403586e2509a009c30f0d7a0b52008cb8900760312005c06b08820e72002c55f073900060058017000201940088005010a00d4091960300ce004c01b812300ce004c09b808307760f8405840378152012409796270ece1de4a54403580220014042807d00d6580c1d18013024201ec091917d052a0c3c25c817908962abc01a811b146e297c3e086bd13de04e407b403580922b74071403180aa071c03140118022001400480b104ee0202008c005010a01f4035809900220f24223960302424af407f849b028a00dc0188041097e440403f81d7052a01e402180e7273a476c05b9695215e0c8c28891c3095254c401a4043a12a06ec01a4041a57a0f24379860b052a0e1c1c14031806e0dcc01884bf051a2dea018c12101fe1bcc14a8387257a05142238121093646cc1e4809900d609bc03f803104ca010485187d31f9500de04c80431972033c1328295070e00c6223923d01ae06dc04b4011800a021403e84b92c060484008803700620c6402783852256092424d92a524624254b09943716aa2d8421489d4809f01f401b81210972026403d8179053a016410840378022048407f84b9013201ac0c08373006e01ec1c2912b0492126c952862d05c650dc87181af00bd00de0088121013201ac0bc838d072e112c14e804f007200dca4396bf147e2a340ae8b48806f4874a1b86f50c090046090804304ca0044895824909365a54171821502b10046021809908920a7402c8112800b017400296af2c050016140912508024134042807d002200dc0a99603024e073c92d94c300b208d486e80c1279e2b6c19c8095097a058438380050e7a2a0c2158a8a80bb021403e960300ce049c1d380b300ba0f2421d85790982160405380ab02a201c4058812f016a3ddca9083a7024e019c3b9915d242e196c06040b586320e9c03380df009e05a427087770eea1dcc866876124d243b408140ab80fa02aa053c43b046d0176960844f010a000403e8223006e054c02e84bd016a00c60658add006101763838181000a0dcc54687070e6e1cc439e87251522017454980a7150102ceb0183a72582049c03395f5078a010c10280b3087615e426087730b2a484490b86370cae196c0fe94b5018102ce03e96030156) (ReplayFast.packedGroup 6 0x4c407687a90dba1af41878af080230f3401e964504320c04302805b0021006616882f728f609ca00ac013099e0d2c1b6800d000600d48cf80050016019caf3803d01de04b402a8049003202a4085880101c6528c00a40198006467c005801300ce03bc02a812d001a00d400295e7007a03e400ac2f7099e048c10080dd061e0694ac88547279e54ec5774013801600240428003233e03f4003811900261af4091401383de404c2d5400d8002002c011400380020054006800b00ce008c1e68013068e0d2c1c38003010e47fa001c00100260d1c1c380670016008c00b8f231d1e07fc1a583cd002a0034af3803d0032021c00186050c02064c010886b294e01341468499288e48b411382930049000e0008067001a002c0118013010e00f41a58019002e08d482c8f23068e0e1c74781ff079a00540028b8922462bd400d84b902922274a5182a7000500665c6865113be017a009c00b001a0014033836d0026052400c40138002019c0058371000a00340118017011a3a3c0ff836d010e0164009825b0032007411396990035007644b86870c4a1944891915b070a0e1c8c487372c0d004e000805900ce002c1b880050046005c0468e8f03fe0db401e80690026006c9e795ea8037006c4e38b0d08562c0200dc01b138a10a4583401b884e10944e6401580020034002800b00ce008c00a837106da006424f84a70de602340008023002e07fc7478b091606109c21289c9208a2c4200cc0010046005c03384b9084202340ff8e8f010648d403b40158002019c0058023002e02340ff8e8f002a002c25c8af4802b0004033800d0016008c33795e7010e0d1c1c38385002e02340ff834b0602001401e8149094e1bdc379900b0042005402f901d0816000e00b8067007a01a406b84c30996142c32f80a3000500560eb81b501ad0036000800b004600140058067007a01a400b83cd201202340ff82171d1e00348ad834b070a0dc41b6801323fa12e458782070be22f2400c4013a3720ab4891400d80ce023400b81ff1d1e00f48048217079a002c03484c70052004c1b8836d00b20d0c8dc9059001a0a342f485f1073a0bec23884ad27b61cc444e8123176204a45158089084e282a006c017001a019c1e6806923fa0e5c5c4831f09264104113401380ce00f40348029002640240469645079a005c002800b2bce0d1c02f8385002a1f3400d857d24460a4c14c91b923fa009a00dc067007a0f3480496450c1615842f884bf203a12bc00e8bc9162a2c44574870d019500561c28067007a0f348048207011a005c11a80150bda17c40528ffd003212e45e440198186023c070903f005d00561c3838500ce00f480483cd011a591400b8bc324460a4c14c8027003247f2009c067007a402410b83cd2c8a005c002800b2bce015c02d834706960e1c14b801303be0a4411a801500360036006870709762c3a00dc347070a019c01e83cd2012002c8fe8347069600140058019802e08d41c38067007a4a242fb84c3030648b421984be802b0d1c1c28067007a40241e68005001617b400a928923f9005625c8226802709cc0f0856517850016000800b00ce579c034825d04da09c40028023079a00640a6801303c2016c082834b0aaa47f2009c067003200140a6826d00d2004c263864a8027000403380050016008c009837100624c740158019011a005c0a681ff1d1e09c412e95e704d209b40b88207079a00f4034915b070a47f406a80db007205b400a801f0212530a00ac015023e56bc00d401f80e61d74874801f01ea04545f48110803f01d400f81b3010900ae00080670016008c00c814d079a0014136825d00d200ac00983710d0e188c328817322b6036c1c291fc8057416c02d834a8033000403380050016008c018826d04ba064c25c801913ba00ac82d913f03c100ae000800b00ce12e400280230326006401889dd00260dc4015403180b2015c009401984da01a406d82ab0835004e138826d04d20974af3806900a60d2a002c0010016008c138800b00ce579c1e68005029a011400991fd070a11149034013800a019caf3814d04e20974134826d02e2081c0468045006a467c005803d00d2035420c953f006200cc8ad83850026530ca3b82691f95004e1c3838500ce053404683cd0dee5a1cb6b828d0e621ab414d94c30212048c009811f00a203d2009c03b01d6004c00c403b823a0022019c3430aa64552018c0d101aa09c4134825d069611b4990402ba79e4e1a002c067000a0e140158143007e0274a4d8101270e09a40c58fcb015e4c7431893ee805700141d1800b0252530a008c4cb033d001619080352806456c03395e7233e141c00584b904ba1a1c0158397002209c490483cd007a00148759009011a0334069908c800b579c1389209072e456c01e8069000a0fa428f93868023019c1e68069051a0042015c067079a09c4134825d007a01a41ce915d013e0fac06c90090bd2138c0068707064a0d42005c00b04ba4d34033803d00d2058c9c3400b873e0d1c1b89403269a019caf3803d001609ac0188421005600cc383804300761b449b54043873e500c1a38371269a099c839826b2bce00f403483cd043217543028397098a11dc367830a80670e7c1a3837126de019c0159403007a4d34005803108420bb2018c26700d20f2ca51843b287a))) (q (ReplayFast.packedGroup 3 0x43a43bc813d016252cc03b83cb254e0f6c038400b80060204000802300ce03ec007809b0122002c01e806909c200141d280690176001c058802d216a01dc1e5843b073a47c48e9400f8002002c042800500ce02e406f8023001e03ec032800701624d7c085875b0ef24db403892a700ee0ef401b400f80060202005c00100ce000c011813d0015003600b800b81f60202002c08d00cd000e033808d000600d403a8013099e0d2c1b6915b070e00340018035233e001403395e70016003c033820100220062005c013099e0d2c1b6915b070e00340018035233e001400580672bce0054091820120ca004400c861f0c52) (q (ReplayFast.packedGroup 2 0xfb4005805d000d000e033808d000e0184042800b0006002400083ed276a074c006875b206e0c3c00083ed00ce00f412f82c1040e116495b80ac801b00041f682c101ed002e02080068007045c08d80ea8003000c033800d0002008c091800b02120214002800300ce00f40408007008203ec97c875d0eb6) (ReplayFast.packedGroup 0 0x123000600042008081000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36056 : (runProg 6 (evenMask 217) (s36056,get4 s36056 0) p36056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h56 h68 h72 h74 h80 h85 h88 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),Z5089,(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨(R u74 Z2161 74),Z6260,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2856,(R (R Z7323 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨(R Z322 u8 8),(R Z4096 u48 48),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1402 27),(R Z5258 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2381,(R Z6618 u104 104),Z2381,Z2381⟩,⟨(R Z3099 u108 108),(R Z7506 u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z666,Z4364,Z666,Z666⟩,⟨(R u91 Z1598 91),Z5473,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,(R Z6980 u88 88),Z2584,Z2584⟩,⟨Z3259,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z905,(R (R Z4659 u48 48) u56 56),Z905,Z905⟩,⟨(R u101 Z1889 101),(R (R Z5773 u36 36) u48 48),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2700,(R (R Z7101 u21 21) u85 85),Z2700,Z2700⟩,⟨Z3491,Z7735,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5111 u56 56),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),(R (R Z6416 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2931 121),(R Z7343 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1473 u21 21),Z5316,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2420,Z6896,Z2420,Z2420⟩,⟨(R u121 Z3138 121),Z7534,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4456 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5544 u36 36) u48 48),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2618,Z7003,Z2618,Z2618⟩,⟨Z3296,(R (R Z7630 u21 21) u85 85),Z3296,Z3296⟩⟩,⟨⟨(R Z933 u66 66),(R Z4720 u56 56),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1937 101),(R (R Z5798 u48 48) u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2771,(R Z7122 u94 94),Z2771,Z2771⟩,⟨Z3563,Z7760,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5151 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6472 u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2950 57),Z7368,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4240 u56 56),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1512,(R Z5381 u36 36),Z1512,Z1512⟩,⟨(R u57 Z2490 57),Z6930,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3180,(R (R (R Z7569 u21 21) u85 85) u88 88),Z3180,Z3180⟩⟩,⟨⟨Z750,Z4536,Z750,Z750⟩,⟨(R Z1737 u38 38),(R Z5691 u48 48),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2649,Z7026,Z2649,Z2649⟩,⟨Z3312,(R Z7657 u88 88),Z3312,Z3312⟩⟩,⟨⟨Z985,Z4954,Z985,Z985⟩,⟨(R u37 Z1974 37),(R Z5857 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2797,Z7143,Z2797,Z2797⟩,⟨Z3602,Z7788,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3883,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1383 91),(R Z5177 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2358,Z6562,Z2358,Z2358⟩,⟨(R u121 Z2982 121),Z7393,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4316,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u27 Z1560 27),Z5441,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2563,(R (R Z6961 u21 21) u85 85),Z2563,Z2563⟩,⟨Z3211,(R (R (R Z7587 u21 21) u85 85) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z789 16),(R Z4596 u48 48),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1812,(R Z5735 u48 48),Z1812,Z1812⟩,⟨Z2684,Z7066,Z2684,Z2684⟩,⟨Z3382,(R Z7688 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R Z1037 u88 88),(R Z5032 u56 56),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u121 Z2096 121),(R Z6072 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2830 u56 56),Z7168,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3661,(R Z7814 u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1154,Z5093,Z1154,Z1154⟩,⟨Z2170,Z6381,Z2170,Z2170⟩,⟨Z2887,(R (R Z7328 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨(R u72 Z335 72),Z4112,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1421 91),(R Z5264 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R Z6627 u104 104),Z2401,Z2401⟩,⟨(R Z3103 u108 108),(R Z7512 u94 94),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z671,Z4392,Z671,Z671⟩,⟨(R u16 Z1614 16),(R Z5481 u48 48),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2588,(R Z6988 u94 94),Z2588,Z2588⟩,⟨Z3265,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3265,Z3265⟩⟩,⟨⟨Z910,(R Z4672 u48 48),Z910,Z910⟩,⟨(R u101 Z1893 101),(R Z5778 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2712 37),(R (R Z7105 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3510,Z7739,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3813,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1206,(R Z5128 u36 36),Z1206,Z1206⟩,⟨(R u44 Z2233 44),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2935 121),(R Z7350 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4172,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5333 u48 48),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2429,Z6900,Z2429,Z2429⟩,⟨(R u121 Z3149 121),(R Z7541 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4476 u36 36),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1659,(R Z5591 u48 48),Z1659,Z1659⟩,⟨Z2626,Z7007,Z2626,Z2626⟩,⟨Z3300,(R (R Z7640 u88 88) u94 94),Z3300,Z3300⟩⟩,⟨⟨(R u27 Z941 27),Z4904,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1941 101),(R Z5820 u48 48),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2778 u38 38),Z7128,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3570,(R Z7770 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1330 u10 10),(R Z5155 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2320 101),(R Z6493 u94 94),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2954 57),(R Z7373 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4264,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1516,(R (R Z5399 u48 48) u56 56),Z1516,Z1516⟩,⟨(R u121 Z2525 121),(R Z6948 u94 94),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3187,(R (R (R Z7574 u21 21) u85 85) u88 88),Z3187,Z3187⟩⟩,⟨⟨Z765,Z4552,Z765,Z765⟩,⟨(R Z1761 u66 66),(R (R Z5710 u36 36) u48 48),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7030,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3316,(R (R Z7663 u88 88) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z1007,(R Z4959 u48 48),Z1007,Z1007⟩,⟨(R u101 Z1998 101),(R Z5870 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2801,(R Z7148 u104 104),Z2801,Z2801⟩,⟨Z3616,Z7793,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3890,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1388 91),Z5182,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2366,Z6580,Z2366,Z2366⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7491 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z618,Z4328,Z618,Z618⟩,⟨(R u27 Z1570 27),(R Z5457 u48 48),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2568,(R (R Z6966 u21 21) u85 85),Z2568,Z2568⟩,⟨Z3233,(R (R Z7592 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z4612,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1817,(R Z5743 u56 56),Z1817,Z1817⟩,⟨Z2688,Z7085,Z2688,Z2688⟩,⟨Z3390,(R Z7695 u94 94),Z3390,Z3390⟩⟩,⟨⟨Z1108,Z5059,Z1108,Z1108⟩,⟨(R u121 Z2109 121),(R (R Z6118 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2836,(R Z7309 u94 94),Z2836,Z2836⟩,⟨Z3691,Z7834,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1169 u21 21),(R Z5098 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2181,(R (R (R Z6405 u21 21) u85 85) u94 94),Z2181,Z2181⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7333 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,⟨(R u91 Z1425 91),(R Z5274 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2407 u48 48),Z6885,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R u57 Z3112 57),(R Z7520 u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z679,Z4412,Z679,Z679⟩,⟨Z1621,(R Z5491 u48 48),Z1621,Z1621⟩,⟨Z2592,(R Z6993 u104 104),Z2592,Z2592⟩,⟨(R (R Z3285 u48 48) u56 56),(R (R Z7620 u21 21) u85 85),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩,⟨⟨Z916,Z4688,Z916,Z916⟩,⟨(R u101 Z1897 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2732 101),(R (R Z7110 u88 88) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3539,(R Z7744 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5134 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R Z6431 u21 21) u85 85),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u121 Z2940 121),Z7356,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4180,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1504,Z5365,Z1504,Z1504⟩,⟨Z2433,(R Z6921 u94 94),Z2433,Z2433⟩,⟨Z3160,Z7554,Z3160,Z3160⟩⟩,⟨⟨(R u16 Z727 16),Z4506,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5616 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2633,(R Z7012 u104 104),Z2633,Z2633⟩,⟨Z3304,(R Z7647 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z967 91),Z4928,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1960 37),(R Z5841 u48 48),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2788,Z7133,Z2788,Z2788⟩,⟨Z3577,(R Z7774 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3868,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R Z1355 u94 94),Z5162,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2336,Z6536,Z2336,Z2336⟩,⟨(R u121 Z2974 121),Z7383,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4284,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1520,(R Z5408 u56 56),Z1520,Z1520⟩,⟨Z2547,Z6953,Z2547,Z2547⟩,⟨Z3198,(R (R (R Z7578 u21 21) u85 85) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R Z771 u80 80),(R Z4568 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1786 u36 36),(R Z5718 u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2676,(R (R Z7055 u21 21) u85 85),Z2676,Z2676⟩,⟨Z3339,(R Z7675 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z1015 u4 4),Z4988,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R Z6050 u21 21) u85 85),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2805,Z7159,Z2805,Z2805⟩,⟨Z3633,(R Z7805 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4052,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1392 91),(R Z5189 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2370,Z6598,Z2370,Z2370⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7496 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z642,Z4340,Z642,Z642⟩,⟨(R u91 Z1584 91),Z5462,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,(R (R Z6970 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3241,(R (R Z7596 u21 21) u85 85),Z3241,Z3241⟩⟩,⟨⟨(R u65 Z866 65),Z4628,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u68 Z1860 68),(R (R Z5754 u36 36) u48 48),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2692,Z7090,Z2692,Z2692⟩,⟨Z3452,(R Z7703 u94 94),Z3452,Z3452⟩⟩,⟨⟨Z1112,Z5067,Z1112,Z1112⟩,⟨Z2122,Z6136,Z2122,Z2122⟩,⟨Z2841,Z7314,Z2841,Z2841⟩,⟨Z3727,Z7840,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,Z5104,Z1194,Z1194⟩,⟨Z2214,(R (R Z6409 u21 21) u85 85),Z2214,Z2214⟩,⟨(R u57 Z2916 57),(R Z7338 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4144,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1430 91),(R Z5296 u48 48),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,(R Z6890 u94 94),Z2415,Z2415⟩,⟨(R u57 Z3123 57),Z7528,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4432 u36 36),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u16 Z1626 16),Z5496,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2600,Z6998,Z2600,Z2600⟩,⟨Z3291,(R (R Z7624 u21 21) u85 85),Z3291,Z3291⟩⟩,⟨⟨Z924,Z4704,Z924,Z924⟩,⟨(R u101 Z1902 101),(R Z5788 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2748 u85 85),(R Z7115 u88 88),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3546,Z7754,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5144 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6454 u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,Z7360,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4212,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1508,(R Z5376 u36 36),Z1508,Z1508⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6926,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3174,Z7560,Z3174,Z3174⟩⟩,⟨⟨(R u16 Z733 16),Z4520,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1732,(R Z5656 u48 48),Z1732,Z1732⟩,⟨Z2644,Z7022,Z2644,Z2644⟩,⟨Z3308,(R (R Z7652 u88 88) u104 104),Z3308,Z3308⟩⟩,⟨⟨(R u91 Z977 91),Z4943,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),(R Z5850 u48 48),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2793,Z7139,Z2793,Z2793⟩,⟨Z3591,Z7784,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3879,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u91 Z1379 91),(R Z5172 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6550,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 Z2978 121),Z7388,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4300 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1553,(R Z5424 u48 48),Z1553,Z1553⟩,⟨Z2557,Z6957,Z2557,Z2557⟩,⟨(R Z3207 u94 94),(R (R (R Z7583 u21 21) u85 85) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4580 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1797,Z5729,Z1797,Z1797⟩,⟨Z2680,Z7059,Z2680,Z2680⟩,⟨Z3375,(R Z7680 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1029 68),(R (R Z5014 u36 36) u48 48),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R Z6060 u94 94),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2821,Z7164,Z2821,Z2821⟩,⟨Z3641,(R Z7809 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4080,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u27 Z1398 27),Z5211,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2377,(R Z6607 u104 104),Z2377,Z2377⟩,⟨Z3074,(R (R Z7501 u88 88) u94 94),Z3074,Z3074⟩⟩,⟨⟨Z648,(R Z4354 u56 56),Z648,Z648⟩,⟨(R u91 Z1591 91),(R Z5468 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2580,(R Z6976 u88 88),Z2580,Z2580⟩,⟨Z3252,(R (R Z7601 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z894,Z4644,Z894,Z894⟩,⟨(R u37 Z1880 37),(R Z5767 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2696,(R (R (R Z7096 u21 21) u85 85) u94 94),Z2696,Z2696⟩,⟨Z3472,(R Z7721 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z1140,(R Z5078 u36 36),Z1140,Z1140⟩,⟨Z2148,Z6164,Z2148,Z2148⟩,⟨Z2852,Z7319,Z2852,Z2852⟩,⟨Z3746,Z7849,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3753,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5090,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u74 Z2162 74),(R (R Z6352 u21 21) u85 85),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2857,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R Z323 u8 8),Z4100,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1403 27),Z5259,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,(R Z6619 u104 104),Z2382,Z2382⟩,⟨Z3100,(R Z7507 u88 88),Z3100,Z3100⟩⟩,⟨⟨Z668,Z4368,Z668,Z668⟩,⟨Z1603,(R Z5474 u48 48),Z1603,Z1603⟩,⟨Z2585,(R Z6982 u94 94),Z2585,Z2585⟩,⟨Z3260,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3260,Z3260⟩⟩,⟨⟨Z906,(R (R Z4660 u48 48) u56 56),Z906,Z906⟩,⟨(R u101 Z1890 101),(R Z5774 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2703 37),(R (R Z7102 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3495,Z7736,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1199 u88 88),Z5115,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2222,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2222,Z2222⟩,⟨(R u121 Z2932 121),(R Z7344 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4160,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5320 u48 48),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2421,Z6897,Z2421,Z2421⟩,⟨(R u121 Z3142 121),Z7536,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4460,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R Z5550 u36 36),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨Z2620,Z7004,Z2620,Z2620⟩,⟨Z3297,(R (R Z7631 u21 21) u85 85),Z3297,Z3297⟩⟩,⟨⟨(R Z934 u66 66),Z4724,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1938 101),(R Z5799 u48 48),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7124 u94 94),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3564,Z7761,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1307,(R Z5152 u36 36),Z1307,Z1307⟩,⟨(R u101 Z2313 101),(R Z6480 u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),Z7369,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,Z4244,Z512,Z512⟩,⟨Z1513,Z5382,Z1513,Z1513⟩,⟨(R u121 Z2516 121),Z6931,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3181,(R (R (R (R Z7570 u21 21) u85 85) u88 88) u104 104),Z3181,Z3181⟩⟩,⟨⟨Z761,(R Z4540 u56 56),Z761,Z761⟩,⟨Z1750,(R Z5694 u56 56),Z1750,Z1750⟩,⟨Z2651,Z7027,Z2651,Z2651⟩,⟨Z3313,(R Z7658 u88 88),Z3313,Z3313⟩⟩,⟨⟨Z989,Z4955,Z989,Z989⟩,⟨(R u101 Z1995 101),(R Z5858 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2798,Z7144,Z2798,Z2798⟩,⟨Z3603,Z7789,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3884,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1384 91),(R Z5179 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2359,Z6564,Z2359,Z2359⟩,⟨Z2998,Z7395,Z2998,Z2998⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4320,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u27 Z1564 27),Z5443,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2564,(R (R Z6962 u21 21) u85 85),Z2564,Z2564⟩,⟨Z3219,(R (R Z7588 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4600,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1813,(R Z5736 u48 48),Z1813,Z1813⟩,⟨Z2685,(R (R Z7082 u21 21) u85 85),Z2685,Z2685⟩,⟨Z3384,(R Z7691 u94 94),Z3384,Z3384⟩⟩,⟨⟨Z1095,(R (R Z5038 u48 48) u56 56),Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z6086,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2831 u56 56),Z7170,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3663,(R Z7815 u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1156,Z5094,Z1156,Z1156⟩,⟨(R u44 Z2172 44),Z6383,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2890,(R (R Z7329 u21 21) u85 85),Z2890,Z2890⟩⟩,⟨⟨Z352,Z4116,Z352,Z352⟩,⟨(R u91 Z1422 91),Z5265,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2403 u48 48),Z6660,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3105,(R Z7513 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z673 16),Z4400,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1617,(R Z5484 u56 56),Z1617,Z1617⟩,⟨Z2589,(R Z6989 u94 94),Z2589,Z2589⟩,⟨Z3268,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3268,Z3268⟩⟩,⟨⟨Z911,Z4676,Z911,Z911⟩,⟨(R u101 Z1894 101),(R (R Z5779 u36 36) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),(R (R Z7106 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3512,Z7740,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1212,Z5129,Z1212,Z1212⟩,⟨(R u44 Z2239 44),(R (R Z6425 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2936 121),(R Z7351 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4174 u56 56),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1501,(R Z5348 u56 56),Z1501,Z1501⟩,⟨Z2430,Z6918,Z2430,Z2430⟩,⟨(R u121 Z3150 121),(R Z7543 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,Z4496,Z724,Z724⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5596,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2627,Z7008,Z2627,Z2627⟩,⟨Z3301,(R Z7643 u88 88),Z3301,Z3301⟩⟩,⟨⟨(R u27 Z945 27),Z4906,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1957 u104 104),(R Z5828 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7129 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3572,(R Z7771 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1331 u10 10),(R Z5156 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2322 101),(R Z6495 u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2955 57),(R Z7374 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4272,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1517,(R Z5401 u48 48),Z1517,Z1517⟩,⟨(R u121 Z2529 121),Z6949,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3192,(R (R (R Z7575 u21 21) u85 85) u88 88),Z3192,Z3192⟩⟩,⟨⟨Z766,(R Z4556 u36 36),Z766,Z766⟩,⟨(R Z1762 u66 66),(R (R Z5713 u36 36) u56 56),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7031,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3317,(R (R Z7664 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z1011,(R Z4962 u56 56),Z1011,Z1011⟩,⟨(R u101 Z1999 101),(R Z5871 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2802,(R Z7149 u104 104),Z2802,Z2802⟩,⟨Z3619,Z7796,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3891,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1389 91),(R Z5183 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,Z6584,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7492 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z621,(R Z4330 u36 36),Z621,Z621⟩,⟨(R u27 Z1571 27),Z5459,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2570,(R (R Z6967 u21 21) u85 85),Z2570,Z2570⟩,⟨Z3234,(R (R Z7593 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z4616,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1847,(R Z5747 u56 56),Z1847,Z1847⟩,⟨Z2689,Z7086,Z2689,Z2689⟩,⟨Z3403,(R Z7699 u94 94),Z3403,Z3403⟩⟩,⟨⟨Z1109,(R Z5063 u36 36),Z1109,Z1109⟩,⟨Z2112,(R (R Z6119 u21 21) u85 85),Z2112,Z2112⟩,⟨Z2837,Z7310,Z2837,Z2837⟩,⟨Z3692,Z7835,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1170 u21 21),Z5099,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2207,(R (R (R Z6406 u21 21) u85 85) u94 94),Z2207,Z2207⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7334 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1426 91),(R Z5275 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,Z6887,Z2411,Z2411⟩,⟨(R u57 Z3116 57),(R Z7523 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z680,Z4416,Z680,Z680⟩,⟨(R u16 Z1622 16),(R Z5492 u48 48),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2593,Z6995,Z2593,Z2593⟩,⟨(R (R Z3288 u48 48) u56 56),(R (R Z7621 u21 21) u85 85),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨Z918,Z4692,Z918,Z918⟩,⟨(R u101 Z1898 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2734 101),(R Z7112 u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3540,(R Z7745 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5138 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2276,(R (R Z6433 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7357,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4182,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1505,(R Z5366 u48 48),Z1505,Z1505⟩,⟨Z2434,Z6922,Z2434,Z2434⟩,⟨Z3167,Z7555,Z3167,Z3167⟩⟩,⟨⟨(R u16 Z728 16),Z4508,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5636 u48 48),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,(R Z7013 u104 104),Z2639,Z2639⟩,⟨Z3305,(R Z7648 u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u91 Z970 91),Z4929,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1961 37),(R (R Z5847 u48 48) u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2790,Z7134,Z2790,Z2790⟩,⟨Z3579,(R Z7775 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3873,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u27 Z1364 27),Z5163,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2348,(R Z6538 u104 104),Z2348,Z2348⟩,⟨(R u121 Z2975 121),Z7384,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4288 u48 48),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1521,(R Z5412 u56 56),Z1521,Z1521⟩,⟨Z2551,Z6954,Z2551,Z2551⟩,⟨Z3201,(R (R (R Z7579 u21 21) u85 85) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R Z772 u80 80),(R Z4572 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1787 u36 36),(R Z5721 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,(R Z7056 u88 88),Z2677,Z2677⟩,⟨Z3341,(R Z7676 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1018 68),Z5004,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6051 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2806,Z7160,Z2806,Z2806⟩,⟨Z3635,(R Z7806 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4060,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1393 91),Z5190,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2371,Z6600,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7497 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z643,(R Z4341 u48 48),Z643,Z643⟩,⟨(R u91 Z1585 91),Z5463,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2577,(R Z6972 u88 88),Z2577,Z2577⟩,⟨Z3245,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R Z878 u85 85),Z4632,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5757 u36 36) u56 56),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2693,Z7092,Z2693,Z2693⟩,⟨Z3465,(R Z7718 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1113,(R Z5069 u56 56),Z1113,Z1113⟩,⟨(R u44 Z2128 44),(R Z6140 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2842,Z7315,Z2842,Z2842⟩,⟨Z3742,Z7843,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5105 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),(R (R Z6410 u21 21) u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2923 57),(R Z7339 u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4148,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1447,(R Z5307 u56 56),Z1447,Z1447⟩,⟨Z2416,Z6891,Z2416,Z2416⟩,⟨(R u121 Z3132 121),Z7529,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z687 16),(R Z4444 u48 48),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1628,(R Z5503 u56 56),Z1628,Z1628⟩,⟨Z2604,Z6999,Z2604,Z2604⟩,⟨Z3292,(R (R Z7625 u21 21) u85 85),Z3292,Z3292⟩⟩,⟨⟨Z927,Z4708,Z927,Z927⟩,⟨(R u101 Z1903 101),(R Z5789 u48 48),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2753,(R Z7116 u88 88),Z2753,Z2753⟩,⟨Z3548,Z7755,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5145,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6456 u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),(R Z7362 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4216 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1509,(R Z5377 u36 36),Z1509,Z1509⟩,⟨(R (R Z2485 u80 80) u104 104),Z6927,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3176,Z7564,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z734 16),Z4524,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5659 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2645,Z7023,Z2645,Z2645⟩,⟨Z3309,(R Z7654 u88 88),Z3309,Z3309⟩⟩,⟨⟨(R u91 Z979 91),Z4944,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1971 37),(R Z5851 u48 48),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2794,Z7140,Z2794,Z2794⟩,⟨Z3593,Z7785,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z3880,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u91 Z1380 91),(R (R Z5174 u48 48) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),Z6552,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2979 121),Z7389,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4304,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1554 27),Z5431,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2558,Z6958,Z2558,Z2558⟩,⟨(R Z3208 u94 94),(R (R (R Z7584 u21 21) u85 85) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4584 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1799,(R Z5732 u48 48),Z1799,Z1799⟩,⟨Z2681,Z7063,Z2681,Z2681⟩,⟨Z3376,(R Z7682 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z1030,(R Z5020 u36 36),Z1030,Z1030⟩,⟨(R u57 Z2067 57),Z6068,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2824,Z7165,Z2824,Z2824⟩,⟨Z3642,(R Z7810 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4084 u36 36),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u27 Z1399 27),(R Z5215 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2378,(R Z6608 u104 104),Z2378,Z2378⟩,⟨Z3089,(R Z7502 u88 88),Z3089,Z3089⟩⟩,⟨⟨Z656,(R Z4356 u56 56),Z656,Z656⟩,⟨(R u91 Z1592 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2581,(R Z6977 u88 88),Z2581,Z2581⟩,⟨Z3253,(R (R Z7602 u21 21) u85 85),Z3253,Z3253⟩⟩,⟨⟨Z896,(R Z4652 u48 48),Z896,Z896⟩,⟨(R u37 Z1881 37),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2697,(R (R Z7097 u21 21) u85 85),Z2697,Z2697⟩,⟨Z3473,(R Z7724 u94 94),Z3473,Z3473⟩⟩,⟨⟨(R (R (R Z1142 u85 85) u88 88) u94 94),(R Z5081 u48 48),(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨(R u74 Z2150 74),(R (R Z6242 u21 21) u85 85),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2853,(R (R (R Z7320 u21 21) u85 85) u88 88),Z2853,Z2853⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5091,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u74 Z2163 74),(R Z6356 u88 88),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2858,(R (R Z7326 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z324 u8 8),Z4104,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1404 27),(R Z5261 u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2394,(R Z6620 u104 104),Z2394,Z2394⟩,⟨(R Z3101 u108 108),(R Z7509 u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z669,Z4380,Z669,Z669⟩,⟨Z1606,(R Z5477 u56 56),Z1606,Z1606⟩,⟨Z2586,(R Z6983 u94 94),Z2586,Z2586⟩,⟨Z3262,(R (R (R Z7608 u21 21) u85 85) u104 104),Z3262,Z3262⟩⟩,⟨⟨Z908,(R Z4664 u48 48),Z908,Z908⟩,⟨(R u101 Z1891 101),(R (R Z5775 u36 36) u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2706 37),(R (R Z7103 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3508,Z7737,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1202,Z5116,Z1202,Z1202⟩,⟨(R u44 Z2226 44),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2933 121),(R Z7347 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4164 u48 48),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5321,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2424,Z6898,Z2424,Z2424⟩,⟨(R u121 Z3143 121),Z7537,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z706,Z4464,Z706,Z706⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5568 u48 48) u56 56),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2621,Z7005,Z2621,Z2621⟩,⟨Z3298,(R (R Z7632 u21 21) u85 85),Z3298,Z3298⟩⟩,⟨⟨(R Z935 u66 66),Z4728,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1939 101),(R Z5817 u48 48),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7125 u94 94),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3566,Z7763,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1318,(R (R Z5153 u36 36) u56 56),Z1318,Z1318⟩,⟨(R u101 Z2316 101),(R Z6487 u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),(R Z7371 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4256,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1514,Z5387,Z1514,Z1514⟩,⟨(R u121 Z2519 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3183,(R (R (R Z7572 u21 21) u85 85) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z763,Z4544,Z763,Z763⟩,⟨Z1752,Z5696,Z1752,Z1752⟩,⟨Z2656,Z7028,Z2656,Z2656⟩,⟨Z3314,(R (R Z7661 u88 88) u104 104),Z3314,Z3314⟩⟩,⟨⟨Z996,Z4957,Z996,Z996⟩,⟨(R u101 Z1996 101),(R Z5863 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2799,(R Z7146 u104 104),Z2799,Z2799⟩,⟨Z3613,Z7790,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3885,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1385 91),Z5180,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2362,(R Z6570 u104 104),Z2362,Z2362⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7489 u21 21) u85 85) u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 (R u68 Z593 68) 74),Z4322,(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,⟨(R u27 Z1565 27),Z5452,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2565,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2565,Z2565⟩,⟨Z3221,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4604,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1814,(R Z5737 u48 48),Z1814,Z1814⟩,⟨Z2686,(R Z7083 u88 88),Z2686,Z2686⟩,⟨Z3385,(R Z7693 u94 94),Z3385,Z3385⟩⟩,⟨⟨Z1106,(R Z5039 u48 48),Z1106,Z1106⟩,⟨(R u121 Z2102 121),Z6088,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2833,(R (R Z7307 u21 21) u85 85),Z2833,Z2833⟩,⟨Z3689,(R Z7817 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1157,(R Z5095 u48 48),Z1157,Z1157⟩,⟨(R u44 Z2175 44),(R (R (R Z6401 u21 21) u85 85) u88 88),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2896,(R (R Z7330 u21 21) u85 85),Z2896,Z2896⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4120,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u91 Z1423 91),(R (R Z5270 u36 36) u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2404 u48 48),Z6662,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨(R u57 Z3106 57),(R Z7516 u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4404,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u16 Z1618 16),Z5485,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2590,(R Z6990 u94 94),Z2590,Z2590⟩,⟨Z3271,(R (R Z7618 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨Z913,(R Z4680 u56 56),Z913,Z913⟩,⟨(R u101 Z1895 101),(R Z5780 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2722 u21 21),(R Z7108 u88 88),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3515,(R Z7742 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5131 u48 48),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R Z6429 u21 21) u85 85),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R u121 Z2937 121),Z7353,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4176 u56 56),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1502,(R Z5359 u56 56),Z1502,Z1502⟩,⟨Z2431,(R (R Z6919 u21 21) u85 85),Z2431,Z2431⟩,⟨Z3155,(R Z7545 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z725 16),(R Z4500 u56 56),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5601 u48 48),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2630,(R Z7010 u104 104),Z2630,Z2630⟩,⟨Z3302,(R (R Z7644 u88 88) u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u27 Z954 27),Z4910,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1958,Z5829,Z1958,Z1958⟩,⟨Z2781,Z7131,Z2781,Z2781⟩,⟨Z3574,(R Z7772 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u74 Z1347 74),(R Z5158 u48 48),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2325,(R Z6520 u94 94),Z2325,Z2325⟩,⟨(R u57 Z2956 57),(R Z7375 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4276 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1518,(R Z5402 u48 48),Z1518,Z1518⟩,⟨Z2537,Z6950,Z2537,Z2537⟩,⟨Z3195,(R (R (R Z7576 u21 21) u85 85) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z768,(R Z4560 u36 36),Z768,Z768⟩,⟨(R Z1763 u66 66),(R Z5716 u36 36),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2674,Z7032,Z2674,Z2674⟩,⟨Z3322,(R Z7673 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z1012 u4 4),Z4963,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z2000 101),Z6040,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2803,(R Z7150 u104 104),Z2803,Z2803⟩,⟨Z3620,(R Z7803 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3930,Z247,Z247⟩,⟨(R u91 Z1390 91),(R Z5187 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,Z6588,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z634,(R Z4332 u36 36),Z634,Z634⟩,⟨(R u27 Z1572 27),(R Z5460 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2571,(R (R Z6968 u21 21) u85 85),Z2571,Z2571⟩,⟨Z3239,(R (R Z7594 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨Z830,Z4620,Z830,Z830⟩,⟨(R u68 Z1848 68),(R Z5748 u56 56),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R Z7087 u104 104),Z2690,Z2690⟩,⟨Z3441,(R Z7701 u94 94),Z3441,Z3441⟩⟩,⟨⟨Z1110,Z5064,Z1110,Z1110⟩,⟨Z2117,(R (R Z6120 u21 21) u85 85),Z2117,Z2117⟩,⟨Z2839,Z7311,Z2839,Z2839⟩,⟨Z3694,Z7837,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1174 u21 21),Z5100,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2209,(R (R (R Z6407 u21 21) u85 85) u94 94),Z2209,Z2209⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7335 u88 88) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z429 u10 10),Z4140,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1427 91),(R Z5276 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2413,(R (R Z6888 u21 21) u85 85),Z2413,Z2413⟩,⟨(R u57 Z3117 57),Z7525,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z681,Z4424,Z681,Z681⟩,⟨(R u16 Z1623 16),(R Z5493 u48 48),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2594,Z6996,Z2594,Z2594⟩,⟨(R (R Z3289 u48 48) u56 56),(R (R Z7622 u21 21) u85 85),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩,⟨⟨Z920,(R Z4696 u56 56),Z920,Z920⟩,⟨(R u101 Z1899 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),(R Z7113 u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3543,(R Z7746 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5140,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R (R Z6441 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2944 121),Z7358,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4184,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1506,(R Z5369 u56 56),Z1506,Z1506⟩,⟨Z2464,Z6923,Z2464,Z2464⟩,⟨Z3172,Z7558,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z729 16),Z4512,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5639 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2641,(R Z7014 u104 104),Z2641,Z2641⟩,⟨Z3306,(R Z7649 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u91 Z971 91),(R Z4930 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1962 37),(R (R Z5848 u48 48) u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2791,Z7135,Z2791,Z2791⟩,⟨Z3587,Z7782,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3874,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u27 Z1377 27),(R Z5165 u48 48),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z6540 u104 104),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u121 Z2976 121),Z7385,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4292,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1524,(R Z5413 u56 56),Z1524,Z1524⟩,⟨Z2553,Z6955,Z2553,Z2553⟩,⟨Z3205,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4574 u36 36) u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1788 u36 36),(R Z5725 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2678,(R Z7057 u94 94),Z2678,Z2678⟩,⟨Z3372,(R Z7678 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z1019,(R Z5005 u48 48),Z1019,Z1019⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R Z6052 u21 21) u85 85),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2817,Z7161,Z2817,Z2817⟩,⟨Z3637,(R Z7807 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4064,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1395 27),(R Z5204 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,(R Z6605 u104 104),Z2374,Z2374⟩,⟨Z3052,(R (R Z7498 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z644,Z4348,Z644,Z644⟩,⟨(R u91 Z1586 91),(R (R Z5466 u36 36) u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2578,(R Z6973 u88 88),Z2578,Z2578⟩,⟨Z3246,(R (R Z7599 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨Z883,(R Z4636 u56 56),Z883,Z883⟩,⟨(R u37 Z1878 37),(R Z5760 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2694,Z7093,Z2694,Z2694⟩,⟨Z3469,(R Z7719 u94 94),Z3469,Z3469⟩⟩,⟨⟨Z1114,Z5070,Z1114,Z1114⟩,⟨(R u44 Z2131 44),Z6156,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2847,Z7317,Z2847,Z2847⟩,⟨Z3743,Z7844,Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5108 u48 48),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),(R (R Z6413 u21 21) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2929 57),(R Z7340 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4150 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1469 u21 21),(R Z5308 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2417,Z6892,Z2417,Z2417⟩,⟨(R u121 Z3136 121),(R Z7531 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z691,Z4448,Z691,Z691⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z5529,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨Z2613,Z7000,Z2613,Z2613⟩,⟨Z3293,(R (R Z7627 u21 21) u85 85),Z3293,Z3293⟩⟩,⟨⟨(R Z930 u66 66),(R Z4712 u56 56),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1904 101),(R Z5792 u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2758,(R Z7118 u94 94),Z2758,Z2758⟩,⟨Z3550,Z7757,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3839,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5149 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6460 u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),Z7366,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4228 u48 48),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1510,(R (R Z5378 u36 36) u56 56),Z1510,Z1510⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6928,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3178,(R (R (R (R Z7567 u21 21) u85 85) u88 88) u94 94),Z3178,Z3178⟩⟩,⟨⟨Z737,(R Z4528 u48 48),Z737,Z737⟩,⟨(R (R Z1734 u36 36) u38 38),Z5661,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2646,Z7024,Z2646,Z2646⟩,⟨Z3310,(R Z7655 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z980 91),(R Z4948 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),(R Z5852 u48 48),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2795,Z7141,Z2795,Z2795⟩,⟨Z3594,Z7786,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3881,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u91 Z1381 91),(R Z5175 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6554,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z2980 121),Z7390,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z560,Z4308,Z560,Z560⟩,⟨(R u27 Z1558 27),Z5432,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2560,(R (R (R Z6959 u21 21) u85 85) u88 88),Z2560,Z2560⟩,⟨(R Z3209 u94 94),(R (R (R Z7585 u21 21) u85 85) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4586 u36 36),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1801,(R Z5733 u48 48),Z1801,Z1801⟩,⟨Z2682,Z7064,Z2682,Z2682⟩,⟨Z3378,(R Z7683 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z1031 68),(R Z5022 u48 48),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u57 Z2070 57),(R Z6070 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2827 u56 56),Z7166,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3645,(R Z7811 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z300,Z4088,Z300,Z300⟩,⟨(R u27 Z1400 27),(R Z5218 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2379,(R Z6616 u104 104),Z2379,Z2379⟩,⟨Z3093,(R Z7503 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z657,Z4360,Z657,Z657⟩,⟨(R u91 Z1596 91),(R Z5470 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2582,(R Z6978 u88 88),Z2582,Z2582⟩,⟨Z3257,(R (R Z7603 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z898,(R Z4656 u48 48),Z898,Z898⟩,⟨(R u37 Z1885 37),(R (R Z5771 u36 36) u48 48),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2698,(R (R Z7098 u21 21) u85 85),Z2698,Z2698⟩,⟨Z3475,(R Z7728 u94 94),Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z1143 u85 85) u88 88) u94 94),Z5082,(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨(R u74 Z2152 74),(R (R Z6244 u21 21) u85 85),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2854,(R (R (R Z7321 u21 21) u85 85) u94 94),Z2854,Z2854⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1148,(R Z5092 u36 36),Z1148,Z1148⟩,⟨(R Z2164 u108 108),Z6364,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2886,(R (R Z7327 u21 21) u85 85),Z2886,Z2886⟩⟩,⟨⟨(R u72 Z334 72),(R Z4108 u56 56),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1420,Z5262,Z1420,Z1420⟩,⟨Z2398,(R Z6625 u104 104),Z2398,Z2398⟩,⟨(R Z3102 u108 108),(R Z7510 u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z670,(R Z4384 u36 36),Z670,Z670⟩,⟨Z1608,Z5478,Z1608,Z1608⟩,⟨Z2587,(R Z6986 u94 94),Z2587,Z2587⟩,⟨Z3264,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z909,(R Z4668 u48 48),Z909,Z909⟩,⟨(R u101 Z1892 101),(R Z5776 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2708 37),(R (R Z7104 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3509,Z7738,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3811,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1203,Z5127,Z1203,Z1203⟩,⟨(R u44 Z2227 44),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2934 121),(R Z7349 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4170,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1496 u94 94),(R Z5323 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2427,Z6899,Z2427,Z2427⟩,⟨(R u121 Z3144 121),(R Z7540 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4472,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z5587,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨Z2623,Z7006,Z2623,Z2623⟩,⟨Z3299,(R (R Z7633 u88 88) u94 94),Z3299,Z3299⟩⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨(R u101 Z1940 101),(R (R Z5819 u48 48) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7126 u94 94),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3568,Z7766,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1329,(R Z5154 u36 36),Z1329,Z1329⟩,⟨(R u101 Z2317 101),(R Z6488 u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2953 57),(R Z7372 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4260,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1515,Z5394,Z1515,Z1515⟩,⟨(R u121 Z2523 121),(R Z6947 u88 88),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3186,(R (R (R Z7573 u21 21) u85 85) u88 88),Z3186,Z3186⟩⟩,⟨⟨Z764,Z4548,Z764,Z764⟩,⟨(R Z1760 u66 66),(R Z5702 u56 56),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2662,Z7029,Z2662,Z2662⟩,⟨Z3315,(R (R Z7662 u88 88) u104 104),Z3315,Z3315⟩⟩,⟨⟨Z1002,Z4958,Z1002,Z1002⟩,⟨(R u101 Z1997 101),(R Z5869 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2800,(R Z7147 u104 104),Z2800,Z2800⟩,⟨Z3615,Z7791,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3886,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1387 91),Z5181,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,(R Z6572 u104 104),Z2365,Z2365⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7490 u21 21) u85 85) u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z4324,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u27 Z1566 27),(R Z5454 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2567,(R (R Z6965 u21 21) u85 85),Z2567,Z2567⟩,⟨Z3232,(R (R Z7591 u21 21) u85 85),Z3232,Z3232⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R Z4608 u56 56),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1815,(R Z5739 u56 56),Z1815,Z1815⟩,⟨Z2687,(R Z7084 u94 94),Z2687,Z2687⟩,⟨Z3386,(R Z7694 u94 94),Z3386,Z3386⟩⟩,⟨⟨Z1107,Z5058,Z1107,Z1107⟩,⟨(R u121 Z2106 121),(R (R Z6117 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2834,(R Z7308 u88 88),Z2834,Z2834⟩,⟨Z3690,Z7833,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3776,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1158,Z5096,Z1158,Z1158⟩,⟨(R u44 Z2179 44),(R (R (R Z6402 u21 21) u85 85) u88 88),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R Z2906 u104 104),(R (R Z7331 u21 21) u85 85),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4124,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1424 91),(R (R Z5273 u36 36) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2406 u48 48),Z6704,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨(R u57 Z3111 57),(R Z7519 u94 94),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z675 16),(R Z4408 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u16 Z1620 16),(R (R Z5490 u48 48) u56 56),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2591,Z6992,Z2591,Z2591⟩,⟨Z3277,(R (R Z7619 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z914,Z4684,Z914,Z914⟩,⟨(R u101 Z1896 101),(R Z5782 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2729 101),(R Z7109 u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3538,(R Z7743 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5132,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z6430 u21 21) u85 85),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u121 Z2939 121),(R Z7354 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4178,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1503,Z5364,Z1503,Z1503⟩,⟨Z2432,(R Z6920 u88 88),Z2432,Z2432⟩,⟨Z3158,Z7552,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z726 16),Z4504,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5606,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2632,(R Z7011 u104 104),Z2632,Z2632⟩,⟨Z3303,(R Z7646 u88 88),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z964 91),(R Z4914 u48 48),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1959 37),(R Z5832 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2784,Z7132,Z2784,Z2784⟩,⟨Z3575,(R Z7773 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3866,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u74 Z1353 74),Z5159,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2329,Z6533,Z2329,Z2329⟩,⟨(R u121 Z2973 121),(R Z7376 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4280,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1519,(R Z5404 u56 56),Z1519,Z1519⟩,⟨Z2541,(R Z6951 u104 104),Z2541,Z2541⟩,⟨Z3196,(R (R (R Z7577 u21 21) u85 85) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z770,(R (R Z4564 u36 36) u48 48),Z770,Z770⟩,⟨Z1765,Z5717,Z1765,Z1765⟩,⟨Z2675,Z7054,Z2675,Z2675⟩,⟨Z3326,(R Z7674 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z1013 u4 4),Z4964,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z6049 u21 21) u85 85),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2804,(R Z7151 u104 104),Z2804,Z2804⟩,⟨Z3632,(R Z7804 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z3934 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1391 91),(R Z5188 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2369,Z6596,Z2369,Z2369⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7495 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z640,Z4336,Z640,Z640⟩,⟨(R u91 Z1580 91),Z5461,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2573,(R (R Z6969 u21 21) u85 85),Z2573,Z2573⟩,⟨Z3240,(R (R Z7595 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨(R u65 Z859 65),(R Z4624 u48 48),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u68 Z1854 68),(R Z5749 u56 56),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2691,Z7089,Z2691,Z2691⟩,⟨Z3443,(R Z7702 u94 94),Z3443,Z3443⟩⟩,⟨⟨Z1111,(R Z5066 u48 48),Z1111,Z1111⟩,⟨(R u44 Z2119 44),Z6134,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2840,(R Z7312 u104 104),Z2840,Z2840⟩,⟨Z3696,Z7838,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1193,Z5101,Z1193,Z1193⟩,⟨Z2211,(R (R (R Z6408 u21 21) u85 85) u94 94),Z2211,Z2211⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7337 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4142,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1429 91),(R (R Z5294 u48 48) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,(R Z6889 u88 88),Z2414,Z2414⟩,⟨(R u57 Z3118 57),Z7526,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z685 16),Z4428,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1624,Z5494,Z1624,Z1624⟩,⟨Z2597,Z6997,Z2597,Z2597⟩,⟨(R (R Z3290 u48 48) u56 56),(R (R Z7623 u21 21) u85 85),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨Z922,Z4700,Z922,Z922⟩,⟨(R u101 Z1901 101),(R Z5787 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),(R Z7114 u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3545,(R Z7747 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5141 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z6444 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2945 121),Z7359,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4188,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1507,Z5370,Z1507,Z1507⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6924 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3173,Z7559,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z732 16),(R Z4516 u36 36),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1712,(R Z5647 u56 56),Z1712,Z1712⟩,⟨Z2642,(R Z7015 u104 104),Z2642,Z2642⟩,⟨Z3307,(R Z7650 u88 88),Z3307,Z3307⟩⟩,⟨⟨(R u91 Z973 91),Z4934,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),(R (R Z5849 u48 48) u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2792,(R Z7137 u104 104),Z2792,Z2792⟩,⟨Z3589,Z7783,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z3875,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u91 Z1378 91),(R Z5168 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6549,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 Z2977 121),Z7386,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4296,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1526,Z5420,Z1526,Z1526⟩,⟨Z2554,Z6956,Z2554,Z2554⟩,⟨(R Z3206 u94 94),(R (R (R Z7582 u21 21) u85 85) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4576 u36 36) u56 56),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1789 u36 36),(R Z5728 u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2679,Z7058,Z2679,Z2679⟩,⟨Z3373,(R Z7679 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1025 68),(R Z5008 u56 56),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R Z6056 u88 88),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨Z2819,Z7163,Z2819,Z2819⟩,⟨Z3639,(R Z7808 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4068,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1396 27),Z5208,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2376,(R Z6606 u104 104),Z2376,Z2376⟩,⟨(R u44 Z3069 44),(R (R Z7499 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z647,Z4352,Z647,Z647⟩,⟨(R u91 Z1590 91),(R Z5467 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2579,(R (R Z6974 u88 88) u104 104),Z2579,Z2579⟩,⟨Z3251,(R (R Z7600 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z887,Z4640,Z887,Z887⟩,⟨(R u37 Z1879 37),(R (R Z5761 u36 36) u48 48),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2695,(R (R (R Z7095 u21 21) u85 85) u88 88),Z2695,Z2695⟩,⟨Z3470,(R Z7720 u94 94),Z3470,Z3470⟩⟩,⟨⟨Z1115,Z5073,Z1115,Z1115⟩,⟨Z2134,Z6160,Z2134,Z2134⟩,⟨Z2850,Z7318,Z2850,Z2850⟩,⟨Z3745,Z7846,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5109,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),(R (R Z6414 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2930 121),(R Z7341 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4152 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,(R Z5309 u56 56),Z1470,Z1470⟩,⟨Z2418,(R Z6893 u104 104),Z2418,Z2418⟩,⟨(R u121 Z3137 121),Z7533,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z696 u10 10),Z4452,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5535 u48 48),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2616,(R Z7001 u104 104),Z2616,Z2616⟩,⟨Z3294,(R (R Z7628 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨(R Z932 u66 66),(R Z4716 u56 56),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1936 101),(R Z5796 u48 48),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2762,(R Z7119 u94 94),Z2762,Z2762⟩,⟨Z3551,Z7759,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5150 u36 36) u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6464 u88 88) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),Z7367,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4236,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1511,(R Z5379 u36 36),Z1511,Z1511⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6929,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3179,(R (R (R Z7568 u21 21) u85 85) u88 88),Z3179,Z3179⟩⟩,⟨⟨Z739,Z4532,Z739,Z739⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5671 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,Z7025,Z2647,Z2647⟩,⟨Z3311,(R Z7656 u88 88),Z3311,Z3311⟩⟩,⟨⟨(R u91 Z982 91),Z4949,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1973 37),(R Z5853 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2796,Z7142,Z2796,Z2796⟩,⟨Z3596,Z7787,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3882,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u91 Z1382 91),(R Z5176 u48 48),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2356,Z6556,Z2356,Z2356⟩,⟨(R u121 Z2981 121),Z7392,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z565,Z4312,Z565,Z565⟩,⟨(R u27 Z1559 27),(R Z5436 u48 48),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2562,(R (R (R Z6960 u21 21) u85 85) u94 94),Z2562,Z2562⟩,⟨(R Z3210 u94 94),(R (R (R Z7586 u21 21) u85 85) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4588 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1811,(R (R Z5734 u48 48) u56 56),Z1811,Z1811⟩,⟨Z2683,Z7065,Z2683,Z2683⟩,⟨Z3380,(R Z7685 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z1035 68),(R Z5029 u48 48),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u121 Z2093 121),(R Z6071 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2829 u56 56),Z7167,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3651,(R Z7812 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4092,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1401 27),(R Z5231 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2380,(R Z6617 u104 104),Z2380,Z2380⟩,⟨Z3096,(R (R Z7504 u88 88) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z665,Z4362,Z665,Z665⟩,⟨(R u91 Z1597 91),(R Z5472 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2583,(R Z6979 u88 88),Z2583,Z2583⟩,⟨Z3258,(R (R Z7604 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z901,(R (R Z4658 u48 48) u56 56),Z901,Z901⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5772 u36 36) u48 48),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2699,(R (R (R Z7099 u21 21) u85 85) u104 104),Z2699,Z2699⟩,⟨Z3489,(R Z7733 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z5084 u56 56),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2160,(R Z6252 u94 94),Z2160,Z2160⟩,⟨Z2855,(R (R Z7322 u21 21) u85 85),Z2855,Z2855⟩,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36056 ok36056)
