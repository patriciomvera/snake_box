import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s24756 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837765197531136046) (lf 57349) (lf 57349)) (node (lf 828759099802157192) (lf 9371810766343270563868) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832853147) (lf 1071955128611618852) (lf 14832853147) (lf 14832853147)) (node (lf 70927023726687) (lf 882802288551755824) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1155211) (lf 1008923973604081750) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491191848) (lf 9150611973642008690728) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 2105569) (lf 9445372551661757775880) (lf 2105569) (lf 2105569)) (node (lf 3195149) (lf 9445804943405474496604) (lf 3195149) (lf 3195149))) (node (node (lf 1515673) (lf 138549069316126) (lf 1515673) (lf 1515673)) (node (lf 1531963) (lf 9150620984139798331438) (lf 1531963) (lf 1531963)) (node (lf 139104396091627) (lf 8117360102938608271372) (lf 139104396091627) (lf 139104396091627)) (lf 3342685)) (node (node (lf 123158188507288) (lf 131955623329876) (lf 123158188507288) (lf 123158188507288)) (node (lf 954873085387358340) (lf 806222407751811080) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859795) (lf 9445723835731228196878) (lf 1859795) (lf 1859795)) (lf 16644137080))) (node (node (node (lf 1204359) (lf 1144021519816441908) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 9372080982320913285148) (lf 7315234829) (lf 7315234829)) (node (lf 123709890978005) (lf 1466428) (lf 123709890978005) (lf 123709890978005)) (node (lf 70927023808625) (lf 140749300564016) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 9961593105864873598982) (lf 1144037463741677664) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1080969475564880044) (lf 9371729710346070769708) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134706081079493) (lf 8117360100739585015816) (lf 134706081079493) (lf 134706081079493)) (lf 3522845)) (node (node (lf 8043618172539877081226) (lf 139649252048936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860061) (lf 9371954901322555981888) (lf 68723570860061) (lf 68723570860061)) (node (lf 69826438324327) (lf 120955675049996) (lf 69826438324327) (lf 69826438324327)) (lf 3309935)) (node (node (lf 125905424130211) (lf 136354743648356) (lf 125905424130211) (lf 125905424130211)) (node (lf 128657491771530) (lf 806222408020246540) (lf 128657491771530) (lf 128657491771530)) (node (lf 16443416757) (lf 10335256602) (lf 16443416757) (lf 16443416757)) (lf 774704902311346204))) (node (node (node (lf 9463472261) (lf 1008911878976176192) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 8264925063722461151272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 69825498701915) (lf 16577839214) (lf 69825498701915) (lf 69825498701915)) (node (lf 116061638510497148122693696) (lf 17180917820) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 14295474323) (lf 1144046259834699888) (lf 14295474323) (lf 14295474323)) (node (lf 93696104730989123072213014) (lf 1117002670294368300) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108016365720846502) (lf 122054918258696) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375413)) (node (node (lf 17044242358287) (lf 136351119769646) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575611) (lf 1117024662405972080) (lf 12953575611) (lf 12953575611)) (node (lf 1974385) (lf 8191048001141289992206) (lf 1974385) (lf 1974385)) (lf 3309953)) (node (node (lf 8412526040113757855876) (lf 1080973871933161496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1744981) (lf 1071955127001006092) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 8781641055673546145818) (lf 2056315) (lf 2056315)) (lf 1134993976845107230))) (node (node (node (lf 11208302727) (lf 131954818244720) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 1117002670025932840) (lf 131403384938639) (lf 131403384938639)) (node (lf 1144037465621479582) (lf 6493884492663606050824) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224555201) (lf 9445732872617296904260) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5838675991) (lf 136349643374616) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 9298276000423524368428) (lf 1515577) (lf 1515577)) (node (lf 7449960547) (lf 8117206980551277395980) (lf 7449960547) (lf 7449960547)) (lf 3178821)) (node (node (lf 122606218043535) (lf 117660629778496) (lf 122606218043535) (lf 122606218043535)) (node (lf 17248559295) (lf 9372063005305799114848) (lf 17248559295) (lf 17248559295)) (node (lf 16175177905) (lf 882783596854083598) (lf 16175177905) (lf 16175177905)) (lf 13087752250)) (node (node (lf 26940786647049) (lf 8486258964412544385052) (lf 26940786647049) (lf 26940786647049)) (node (lf 8120885333) (lf 1112485875318915098) (lf 8120885333) (lf 8120885333)) (node (lf 70926889361469) (lf 107763145932836) (lf 70926889361469) (lf 70926889361469)) (lf 1144021519011135528)))) (node (node (node (node (lf 155655) (lf 1008913530592428078) (lf 155655) (lf 155655)) (node (lf 1342130966965370924) (lf 8486457122796149047324) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698569883) (lf 882803945067020336) (lf 14698569883) (lf 14698569883)) (node (lf 141304358756543) (lf 1062946276330930224) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 147336437276676) (lf 1117010368419266646) (lf 147336437276676) (lf 147336437276676)) (node (lf 11216124835161333661736) (lf 9150666016837537234984) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15369789603) (lf 8117261021547782684680) (lf 15369789603) (lf 15369789603)) (lf 3326221)) (node (node (lf 32437673631771) (lf 98967321215016) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705688242) (lf 9297996781644673400884) (lf 137451705688242) (lf 137451705688242)) (node (lf 139104127639725) (lf 9445525676248111906828) (lf 139104127639725) (lf 139104127639725)) (lf 3211625)) (node (node (lf 15235063971) (lf 123159664394326) (lf 15235063971) (lf 15235063971)) (node (lf 13490487432) (lf 806241099449761800) (lf 13490487432) (lf 13490487432)) (node (lf 8389599349) (lf 9445804900524521013262) (lf 8389599349) (lf 8389599349)) (lf 17046790270))) (node (node (node (lf 1335435) (lf 954865384912748602) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 9371720695450234617886) (lf 33538393350157) (lf 33538393350157)) (node (lf 139103053766813) (lf 13154803780) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023743041) (lf 9445723854422925869104) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 95667109314694) (lf 1135032463510175844) (lf 95667109314694) (lf 95667109314694)) (node (lf 483379) (lf 7084387488397454164012) (lf 483379) (lf 483379)) (node (lf 1099008066820260036) (lf 882780298319200264) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309861)) (node (node (lf 51131384569883) (lf 13423181868) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 1080980472224153684) (lf 68723839311917) (lf 68723839311917)) (node (lf 140203907735787) (lf 140746884644876) (lf 140203907735787) (lf 140203907735787)) (lf 3449251)) (node (node (lf 99517413531813) (lf 136355548954736) (lf 99517413531813) (lf 99517413531813)) (node (lf 16175079625) (lf 806241099718197260) (lf 16175079625) (lf 16175079625)) (node (lf 2040055) (lf 107762474844186) (lf 2040055) (lf 2040055)) (lf 954848892238331932))) (node (node (node (lf 1155205) (lf 1080969473014235200) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 9371729708147047514152) (lf 1433647) (lf 1433647)) (node (lf 69825364451415) (lf 1062970470351863900) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304359002353) (lf 1071986461069115452) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14295474329) (lf 1144050654123114616) (lf 14295474329) (lf 14295474329)) (node (lf 1515671) (lf 8265105209906579554348) (lf 1515671) (lf 1515671)) (node (lf 8121098343) (lf 8191345235418162102280) (lf 8121098343) (lf 8121098343)) (lf 3424567)) (node (node (lf 52231030431759) (lf 105565196386356) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325103) (lf 9150548947436481200212) (lf 12819325103) (lf 12819325103)) (node (lf 8657969263) (lf 738668408241160206) (lf 8657969263) (lf 8657969263)) (lf 13087506460)) (node (node (lf 6912598055) (lf 9150539907251877609496) (lf 6912598055) (lf 6912598055)) (node (lf 14295916741) (lf 806241099852414990) (lf 14295916741) (lf 14295916741)) (node (lf 16980599019) (lf 9445795899922336022554) (lf 16980599019) (lf 16980599019)) (lf 878300894658461736))) (node (node (node (lf 1122313) (lf 138551888011388) (lf 1122313) (lf 1122313)) (node (lf 1071953480082833550) (lf 8265096200508301541416) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510338141) (lf 8117197971152999383048) (lf 6510338141) (lf 6510338141)) (node (lf 9482770506747171569856) (lf 122060555403356) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 14429659287) (lf 117658213859356) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 9297969756748374245422) (lf 8120705081) (lf 8120705081)) (node (lf 15906726115) (lf 8191048000041778364428) (lf 15906726115) (lf 15906726115)) (lf 3293509)) (node (node (lf 12953313437) (lf 138551351017536) (lf 12953313437) (lf 12953313437)) (node (lf 1153027620231119024) (lf 9150666049822886068324) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2023669) (lf 1071934784022216718) (lf 2023669) (lf 2023669)) (lf 1638595)) (node (node (lf 97318121824421) (lf 8412490002516081475612) (lf 97318121824421) (lf 97318121824421)) (node (lf 8120885273) (lf 1112511164086730778) (lf 8120885273) (lf 8120885273)) (node (lf 141304224768221) (lf 9445615761434799013924) (lf 141304224768221) (lf 141304224768221)) (lf 963864887586111532)))) (node (node (node (node (lf 548883) (lf 1116999921649516590) (lf 548883) (lf 548883)) (node (lf 4094042157) (lf 8486511165991677591580) (lf 4094042157) (lf 4094042157)) (node (lf 68725987057749) (lf 990890336124108848) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445881521099733975230) (lf 8191237171017337569328) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 774704907278172292) (lf 1080987063388209219) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132503030849705) (lf 9372080988917983051816) (lf 132503030849705) (lf 132503030849705)) (node (lf 1876069) (lf 738665109706276872) (lf 1876069) (lf 1876069)) (lf 3293455)) (node (node (lf 10404369013426366930962) (lf 116559507521576) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026797) (lf 8486457139288823463994) (lf 35738222026797) (lf 35738222026797)) (node (lf 139104127590573) (lf 1062926485121630220) (lf 139104127590573) (lf 139104127590573)) (lf 3195245)) (node (node (lf 29140078370853) (lf 139652339056726) (lf 29140078370853) (lf 29140078370853)) (node (lf 876611) (lf 16577003528) (lf 876611) (lf 876611)) (node (lf 16712114405) (lf 792718200839471130) (lf 16712114405) (lf 16712114405)) (lf 109964250251288))) (node (node (node (lf 1597603) (lf 1080966174479351866) (lf 1597603) (lf 1597603)) (node (lf 59927477723173) (lf 900814494748737576) (lf 59927477723173) (lf 59927477723173)) (node (lf 139103053717661) (lf 1071964475467087940) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889590849) (lf 990899676335603772) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1269907) (lf 1135033563021803622) (lf 1269907) (lf 1269907)) (node (lf 1466531) (lf 9297996777246626889772) (lf 1466531) (lf 1466531)) (node (lf 9003074083391570215076) (lf 1071931485487333384) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260715)) (node (node (lf 1286299) (lf 131952938975276) (lf 1286299) (lf 1286299)) (node (lf 95507501207548606221221916) (lf 1117010368754810966) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140203907735727) (lf 9445723834631716569100) (lf 140203907735727) (lf 140203907735727)) (lf 3391869)) (node (node (lf 99517413499013) (lf 139654620758136) (lf 99517413499013) (lf 99517413499013)) (node (lf 1966304) (lf 882803942651101196) (lf 1966304) (lf 1966304)) (node (lf 991349) (lf 9445615755937240875034) (lf 991349) (lf 991349)) (lf 1134992877333479452))) (node (node (node (lf 1613957) (lf 1135012668542779456) (lf 1613957) (lf 1613957)) (node (lf 61026184060943) (lf 8265006128515753967656) (lf 61026184060943) (lf 61026184060943)) (node (lf 123710025195735) (lf 1112518865231642718) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358969537) (lf 130855037943876) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 14295670941) (lf 1144052852273938499) (lf 14295670941) (lf 14295670941)) (node (lf 1466519) (lf 9150593961442522431532) (lf 1466519) (lf 1466519)) (node (lf 7584129065) (lf 8707863076682223829000) (lf 7584129065) (lf 7584129065)) (lf 3309885)) (node (node (lf 12819095707) (lf 123157785346106) (lf 12819095707) (lf 12819095707)) (node (lf 17114325167) (lf 9150593984532266614870) (lf 17114325167) (lf 17114325167)) (node (lf 7584194609) (lf 8707601871202370748430) (lf 7584194609) (lf 7584194609)) (lf 13087604776)) (node (node (lf 15503532199) (lf 7895918118056491204636) (lf 15503532199) (lf 15503532199)) (node (lf 16443416773) (lf 9529876494) (lf 16443416773) (lf 16443416773)) (node (lf 17114816731) (lf 96768029491236) (lf 17114816731) (lf 17114816731)) (lf 1008898684836642856))) (node (node (node (lf 1188972293469052932) (lf 963886881576763476) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1450033) (lf 9150548923247225389096) (lf 1450033) (lf 1450033)) (node (lf 15101321437) (lf 9445363544462503018504) (lf 15101321437) (lf 15101321437)) (node (lf 3252619) (lf 129757271130206) (lf 3252619) (lf 3252619))) (node (node (lf 14429708439) (lf 138548935098396) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 9150449847353957941294) (lf 16711622837) (lf 16711622837)) (node (lf 1126030764565946594) (lf 7231862344203410636812) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244363)) (node (node (lf 15101075615) (lf 15302459492) (lf 15101075615) (lf 15101075615)) (node (lf 1859779) (lf 9150666050922397696102) (lf 1859779) (lf 1859779)) (node (lf 2007219) (lf 8707745986390446866446) (lf 2007219) (lf 2007219)) (lf 15033524320)) (node (node (lf 97318121808009) (lf 7822257242551085383708) (lf 97318121808009) (lf 97318121808009)) (node (lf 8120967193) (lf 882803944261713956) (lf 8120967193) (lf 8120967193)) (node (lf 139104664527069) (lf 130852890460196) (lf 139104664527069) (lf 139104664527069)) (lf 1035935128222482476)))) (node (node (node (node (lf 1204357) (lf 1026927929504596020) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 9298185919634883772444) (lf 3020201997) (lf 3020201997)) (node (lf 12839492374438441861204) (lf 1153018270220443696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023841401) (lf 120958090969136) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1215997190170861574) (lf 1135030260728823904) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 132504104607917) (lf 8412499018511429255212) (lf 132504104607917) (lf 132504104607917)) (node (lf 59930162274341) (lf 8707601867903835865096) (lf 59930162274341) (lf 59930162274341)) (lf 3293467)) (node (node (lf 6862900449933387776138) (lf 126455112319016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504349) (lf 9298194943326812946490) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135037413930598572) (lf 8191237151226128269324) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342701)) (node (node (lf 88253503491431971867082756) (lf 138553498501216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1925315) (lf 1071955126732570632) (lf 1925315) (lf 1925315)) (node (lf 16980549845) (lf 8191147086930162090010) (lf 16980549845) (lf 16980549845)) (lf 1008913529116033048))) (node (node (node (lf 4630585349) (lf 1144021520219095098) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 9150359772062875484200) (lf 130304007577765) (lf 130304007577765)) (node (lf 1135028616763703452) (lf 14899634270) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926621089857) (lf 14764703804) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 10537345171) (lf 1135039056821846128) (lf 10537345171) (lf 10537345171)) (node (lf 11363716799950966136882) (lf 9298023798844391161900) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135255904018658) (lf 8707745983091911983112) (lf 135255904018658) (lf 135255904018658)) (lf 3211569)) (node (node (lf 1810589) (lf 102266258800686) (lf 1810589) (lf 1810589)) (node (lf 4362592287) (lf 1080989268317175908) (lf 4362592287) (lf 4362592287)) (node (lf 1080995317913796782) (lf 6493947546356924235790) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3383707)) (node (node (lf 8412526040113757855906) (lf 7895981166252251250712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698586323) (lf 1112510063635562508) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284664) (lf 130852219371546) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 963857191004717086))) (node (node (node (lf 1543577607) (lf 116561655914580) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221927) (lf 1008916278968844328) (lf 131403519221927) (lf 131403519221927)) (node (lf 140202833862815) (lf 1153052358504087662) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224751841) (lf 8781641078763290329156) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 954862087250788484) (lf 116558433779736) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1368215) (lf 9150611975841031946284) (lf 1368215) (lf 1368215)) (node (lf 1621361844068057128) (lf 9445795890026731372552) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3408193)) (node (node (lf 12819095695) (lf 138550948364346) (lf 12819095695) (lf 12819095695)) (node (lf 11806208975238779568176) (lf 9298194964217533874272) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 132507192107185) (lf 8117360104038119899150) (lf 132507192107185) (lf 132507192107185)) (lf 13087653934)) (node (node (lf 15503581351) (lf 6862945485923151052828) (lf 15503581351) (lf 15503581351)) (node (lf 1108007568553951382) (lf 1062947927880466446) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372081034554964132026) (lf 882795691481989156) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1080971124227833896))) (node (node (node (lf 900803497552822404) (lf 1080980471888609364) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446959) (lf 9150593959243499175976) (lf 62126769446959) (lf 62126769446959)) (node (lf 17248821471) (lf 8117206978352254140424) (lf 17248821471) (lf 17248821471)) (node (lf 3211529) (lf 140753327095916) (lf 3211529) (lf 3211529))) (node (node (lf 1253527) (lf 117658348077086) (lf 1253527) (lf 1253527)) (node (lf 12416524441) (lf 1117002670428586030) (lf 12416524441) (lf 12416524441)) (node (lf 13429734148749317144620) (lf 8781388846397831544844) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178845)) (node (node (lf 15101075609) (lf 16913072252) (lf 15101075609) (lf 15101075609)) (node (lf 1459221259480481796) (lf 9372063014101892137072) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2023603) (lf 129751902421006) (lf 2023603) (lf 2023603)) (lf 15436177510)) (node (node (lf 828759099802173604) (lf 9371783744745506291740) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6376087579) (lf 990890335318802468) (lf 6376087579) (lf 6376087579)) (node (lf 1153060609606910172) (lf 8781641061171104284708) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 1135001673426501676))))) (node (node (node (node (node (lf 155653) (lf 864786795295408174) (lf 155653) (lf 155653)) (node (lf 3959808045) (lf 1035937875927810076) (lf 3959808045) (lf 3959808045)) (node (lf 14967070931) (lf 1153019921904435236) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634747966) (lf 11811651632) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1171595) (lf 1008923977362178134) (lf 1171595) (lf 1171595)) (node (lf 11216124826914795126824) (lf 8855473075661373751336) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6913040483) (lf 6493947543058389352456) (lf 6913040483) (lf 6913040483)) (node (lf 3244301) (lf 8781713150650979549278) (lf 3244301) (lf 3244301))) (node (node (lf 12416393353) (lf 139648580960286) (lf 12416393353) (lf 12416393353)) (node (lf 4094124059) (lf 9371981913024715604014) (lf 4094124059) (lf 4094124059)) (node (lf 132507057873069) (lf 8191147079233580695564) (lf 132507057873069) (lf 132507057873069)) (lf 3162463)) (node (node (lf 123158188490904) (lf 136353669906516) (lf 123158188490904) (lf 123158188490904)) (node (lf 1026930679425286276) (lf 1112467182413004808) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859763) (lf 8707863079980758712334) (lf 1859763) (lf 1859763)) (lf 16644595832))) (node (node (node (lf 1335431) (lf 864793392365174842) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 7822176178857304195102) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709890977949) (lf 120958292295740) (lf 123709890977949) (lf 123709890977949)) (node (lf 70927023808609) (lf 8191345257408394657840) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 96217938911367) (lf 1035953271707844708) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475564880040) (lf 6862999537914772619308) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 134706081079461) (lf 8191147077034557440008) (lf 134706081079461) (lf 134706081079461)) (lf 3359007)) (node (node (lf 1286173) (lf 95669054717996) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 9150666030031676768320) (lf 35738221977645) (lf 35738221977645)) (node (lf 69826438291503) (lf 122055186694156) (lf 69826438291503) (lf 69826438291503)) (lf 3342703)) (node (node (lf 99517413499043) (lf 139653278580836) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449862223) (lf 806229005090111500) (lf 7449862223) (lf 7449862223)) (node (lf 1040503) (lf 990876586591354906) (lf 1040503) (lf 1040503)) (lf 783712106397941788))) (node (node (node (lf 1122437) (lf 1008913531800387648) (lf 1122437) (lf 1122437)) (node (lf 129754184654988) (lf 8412499016312405999656) (lf 129754184654988) (lf 129754184654988)) (node (lf 69825498701911) (lf 17181335680) (lf 69825498701911) (lf 69825498701911)) (node (lf 116061638510494949099438144) (lf 1062970465587003452) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 14295670931) (lf 1135043454868357240) (lf 14295670931) (lf 14295670931)) (node (lf 1515699) (lf 7896161321232462676012) (lf 1515699) (lf 1515699)) (node (lf 7584145509) (lf 129751499767816) (lf 7584145509) (lf 7584145509)) (lf 3391797)) (node (node (lf 34636696870927) (lf 138550143057966) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575599) (lf 1135043458961997944) (lf 12953575599) (lf 12953575599)) (node (lf 7584211053) (lf 8707556835206096961550) (lf 7584211053) (lf 7584211053)) (lf 10201686040)) (node (node (lf 1368103) (lf 1117002668952191000) (lf 1368103) (lf 1368103)) (node (lf 6241820741) (lf 1112519959240359948) (lf 6241820741) (lf 6241820741)) (node (lf 8523849851) (lf 9445723842328297963546) (lf 8523849851) (lf 8523849851)) (lf 1144001176099864606))) (node (node (node (lf 10134610055) (lf 131954818703472) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 1135017068535447592) (lf 131404458745999) (lf 131404458745999)) (node (lf 1144037465621446814) (lf 630578718649188360) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141303956250849) (lf 8781713136357328388164) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 5838725143) (lf 94568469331996) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 9372062976718496792620) (lf 4362543157) (lf 4362543157)) (node (lf 8255299691) (lf 6493947545257412608012) (lf 8255299691) (lf 8255299691)) (lf 3195205)) (node (node (lf 122608365592719) (lf 123158187999296) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526449) (lf 9372081019704308629600) (lf 12953526449) (lf 12953526449)) (node (lf 17248952497) (lf 9529950222) (lf 17248952497) (lf 17248952497)) (lf 12886040640)) (node (node (lf 3288670245) (lf 9150341751067296202780) (lf 3288670245) (lf 3288670245)) (node (lf 5839167513) (lf 135800021286938) (lf 5839167513) (lf 5839167513)) (node (lf 68726792364093) (lf 8117450188125295378468) (lf 68726792364093) (lf 68726792364093)) (lf 783720902490964012)))) (node (node (node (node (lf 286727) (lf 1080959577409585198) (lf 286727) (lf 286727)) (node (lf 1342130966965354530) (lf 9150539909450900865052) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 16846119067) (lf 1112496871911751728) (lf 16846119067) (lf 16846119067)) (node (lf 140203773386943) (lf 1153018270220517424) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 147337511018500) (lf 1144031962425442390) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318524526761) (lf 9372026945722454507560) (lf 97318524526761) (lf 97318524526761)) (node (lf 15504007331) (lf 8191047997842755108872) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 10404224882845128286226) (lf 102265856147496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998078618) (lf 9298023803242437673012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139104396091621) (lf 882782497342455820) (lf 139104396091621) (lf 139104396091621)) (lf 3228009)) (node (node (lf 15235080355) (lf 126458199326806) (lf 15235080355) (lf 15235080355)) (node (lf 745551) (lf 98415417982984) (lf 745551) (lf 745551)) (node (lf 8389566549) (lf 6493992588950267789338) (lf 8389566549) (lf 8389566549)) (lf 17047249022))) (node (node (node (lf 1597579) (lf 954870335869190202) (lf 1597579) (lf 1597579)) (node (lf 59927477755949) (lf 9150539910550412492830) (lf 59927477755949) (lf 59927477755949)) (node (lf 139103322218709) (lf 16577495108) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023611969) (lf 8707863098672456384560) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 95668115988618) (lf 1144039662764933220) (lf 95668115988618) (lf 95668115988618)) (node (lf 417827) (lf 8264979109117012951084) (lf 417827) (lf 417827)) (node (lf 1099008066820260004) (lf 9127297032) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326245)) (node (node (lf 51131384569869) (lf 117659287601196) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 1117009269243183188) (lf 68723839311901) (lf 68723839311901)) (node (lf 132507192090799) (lf 8191345237617185357836) (lf 132507192090799) (lf 132507192090799)) (lf 3187075)) (node (node (lf 95119098552453) (lf 138554572243056) (lf 95119098552453) (lf 95119098552453)) (node (lf 16107962568) (lf 1112485874379390988) (lf 16107962568) (lf 16107962568)) (node (lf 2089207) (lf 8117450182627737239578) (lf 2089207) (lf 2089207)) (lf 963856091493089308))) (node (node (node (lf 11074117765) (lf 1080971125838446656) (lf 11074117765) (lf 11074117765)) (node (lf 3288719375) (lf 900822191330246696) (lf 3288719375) (lf 3288719375)) (node (lf 69825364418591) (lf 1071977669606621276) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002337) (lf 120959433146436) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12147957893) (lf 1144050653250650179) (lf 12147957893) (lf 12147957893)) (node (lf 2023609) (lf 9150548925446248644652) (lf 2023609) (lf 2023609)) (node (lf 7584145449) (lf 8707854069482969071624) (lf 7584145449) (lf 7584145449)) (lf 3506487)) (node (node (lf 10551960982613777367054) (lf 138550545711156) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325087) (lf 8486511196778003169364) (lf 12819325087) (lf 12819325087)) (node (lf 7584210993) (lf 7231862345302922264590) (lf 7584210993) (lf 7584210993)) (lf 10604339230)) (node (node (lf 11342766243) (lf 8265105198911463276568) (lf 11342766243) (lf 11342766243)) (node (lf 134705007206597) (lf 98415820636174) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599003) (lf 9445804907121590779930) (lf 16980599003) (lf 16980599003)) (lf 878307491728326696))) (node (node (node (lf 1188963496369373188) (lf 138551887888451) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071961176731410574) (lf 8855392010868080934952) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 70925010329693) (lf 8190984947447971807240) (lf 70925010329693) (lf 70925010329693)) (node (lf 9482770506746634698944) (lf 129757136912476) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 10671546515) (lf 123155772080156) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 7084387489496965791790) (lf 12953526453) (lf 12953526453)) (node (lf 16846266603) (lf 9445426597056309575692) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 15100797085) (lf 139650862661696) (lf 15100797085) (lf 15100797085)) (node (lf 565315) (lf 9298240002412830916708) (lf 565315) (lf 565315)) (node (lf 2056437) (lf 107761669537806) (lf 2056437) (lf 2056437)) (lf 14228217940)) (node (node (lf 92919941079177) (lf 9150359765465805717532) (lf 92919941079177) (lf 92919941079177)) (node (lf 8120967253) (lf 1153019921233346586) (lf 8120967253) (lf 8120967253)) (node (lf 139105067180253) (lf 120957285662756) (lf 139105067180253) (lf 139105067180253)) (lf 1008900883859898412)))) (node (node (node (node (lf 548899) (lf 1135002772938129454) (lf 548899) (lf 548899)) (node (lf 3288702989) (lf 9150593952646429409308) (lf 3288702989) (lf 3288702989)) (node (lf 53332555767837) (lf 1112511165563125808) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445881518900173848766) (lf 8707746005082144538672) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 85771370446980) (lf 1080987068958376032) (lf 85771370446980) (lf 85771370446980)) (node (lf 132504104607919) (lf 7084333445201925619756) (lf 132504104607919) (lf 132504104607919)) (node (lf 7315693637) (lf 7231862342004387381256) (lf 7315693637) (lf 7315693637)) (lf 3162395)) (node (node (lf 10404369013426501148690) (lf 117659019165736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026781) (lf 9150539925943575281722) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135039063399416036) (lf 1071933684510588940) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244397)) (node (node (lf 55528357437477) (lf 125359358771296) (lf 55528357437477) (lf 55528357437477)) (node (lf 876635) (lf 1112510063367127048) (lf 876635) (lf 876635)) (node (lf 16712114389) (lf 7231916395095520575514) (lf 16712114389) (lf 16712114389)) (lf 954870333587488792))) (node (node (node (lf 7158066364012550996100) (lf 1080971125435793466) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 8264916056523206393896) (lf 59926403915789) (lf 59926403915789)) (node (lf 1135030266232520916) (lf 1153029268759904324) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889525313) (lf 1062957271447273532) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1728659) (lf 1144040762276560998) (lf 1728659) (lf 1728659)) (node (lf 1466515) (lf 8265006130714777223212) (lf 1466515) (lf 1466515)) (node (lf 1099008066820014244) (lf 107761266884616) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3309867)) (node (node (lf 14832345243) (lf 136350985551916) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899919622172) (lf 1080987069293920352) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140203773485231) (lf 8781650055176219508748) (lf 140203773485231) (lf 140203773485231)) (lf 3416479)) (node (node (lf 125906229502117) (lf 139654889193596) (lf 125906229502117) (lf 125906229502117)) (node (lf 16107962568) (lf 12013633548) (lf 16107962568) (lf 16107962568)) (node (lf 1056889) (lf 120956614574106) (lf 1056889) (lf 1056889)) (lf 1135014318951071772))) (node (node (node (lf 13221798021) (lf 1135014321366990912) (lf 13221798021) (lf 13221798021)) (node (lf 3154436111) (lf 9150449844055423057960) (lf 3154436111) (lf 3154436111)) (node (lf 140202833862875) (lf 1071986465699643500) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358904001) (lf 140750642741316) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 810733705035399300) (lf 1144052856904466556) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564839) (lf 9298167914032467279916) (lf 1564839) (lf 1564839)) (node (lf 8120999977) (lf 8781650052977196253192) (lf 8120999977) (lf 8120999977)) (lf 3326269)) (node (node (lf 14966579355) (lf 125356808634426) (lf 14966579355) (lf 14966579355)) (node (lf 17114325151) (lf 9298194958719975735382) (lf 17114325151) (lf 17114325151)) (node (lf 70926084186161) (lf 792711603769704462) (lf 70926084186161) (lf 70926084186161)) (lf 11543863340)) (node (node (lf 11745419427) (lf 8264852999531353325596) (lf 11745419427) (lf 11745419427)) (node (lf 1098999269653364932) (lf 12013649934) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114816699) (lf 8117360116132747804708) (lf 17114816699) (lf 17114816699)) (lf 1008913530189774888))) (node (node (node (lf 110512261111943) (lf 1008922874092453972) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189365801) (lf 8412724196293774934056) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101321437) (lf 6051171642093026263048) (lf 15101321437) (lf 15101321437)) (node (lf 3318163) (lf 130856782774366) (lf 3318163) (lf 3318163))) (node (node (lf 14429642887) (lf 92369580261406) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 9298023799943902789678) (lf 12953526441) (lf 12953526441)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613)) (lf 3260747)) (node (node (lf 12953297049) (lf 15436677222) (lf 12953297049) (lf 12953297049)) (node (lf 1613893) (lf 9298276032309361573990) (lf 1613893) (lf 1613893)) (node (lf 2056439) (lf 8781532962685419290638) (lf 2056439) (lf 2056439)) (lf 15033983072)) (node (node (lf 101716168319113) (lf 8264979100320919928860) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794139) (lf 1112496871106445348) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 140748495257636) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1080971124496269356)))) (node (node (node (node (lf 1335429) (lf 1080971125033140276) (lf 1335429) (lf 1335429)) (node (lf 7315234853) (lf 9150620974244193681436) (lf 7315234853) (lf 7315234853)) (node (lf 12839366271999406669852) (lf 1153018270221000752) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023841393) (lf 122057602613296) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1216014782356905990) (lf 1135030259721961539) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 132504104607913) (lf 8855220876281263800364) (lf 132504104607913) (lf 132504104607913)) (node (lf 130307497681093) (lf 8781388844198808289288) (lf 130307497681093) (lf 130307497681093)) (lf 3326235)) (node (node (lf 8043492070650799079562) (lf 131952670539816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860085) (lf 8855446067257749012544) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135039063399366828) (lf 8707745985290935238668) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3162479)) (node (node (lf 88255274378863047984037892) (lf 139653010145376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925339) (lf 1112519958971924488) (lf 1925339) (lf 1925339)) (node (lf 16980549813) (lf 8707655920994969059354) (lf 16980549813) (lf 16980549813)) (lf 1080971123154092056))) (node (node (node (lf 2483134469) (lf 109964250579008) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 9297933724652820332584) (lf 130303739076749) (lf 130303739076749)) (node (lf 1135030266232471708) (lf 15839158380) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926620958785) (lf 14898937916) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 12147957907) (lf 1135039055815114819) (lf 12147957907) (lf 12147957907)) (node (lf 12416622757) (lf 9371810775139363586092) (lf 12416622757) (lf 12416622757)) (node (lf 1108016365720846502) (lf 8781532959386884407304) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244337)) (node (node (lf 14832345229) (lf 13423198254) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 1117018065336205412) (lf 8523358271) (lf 8523358271)) (node (lf 1144046262788374702) (lf 693632411967373326) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3408255)) (node (node (lf 8412490009117514285188) (lf 9150359763266782461976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698602707) (lf 1112511163147206668) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 140747824168986) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008893187278503966))) (node (node (node (lf 2617319431) (lf 117661167542358) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155279) (lf 1026930677478359080) (lf 105015240155279) (lf 105015240155279)) (node (lf 140202699612319) (lf 5239505895649074839560) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224751809) (lf 9445723865418042146884) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 954862087519223940) (lf 117657945423896) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 2023591) (lf 9371972904725949218860) (lf 2023591) (lf 2023591)) (node (lf 1925227) (lf 9445804897225986129928) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 14966579343) (lf 139650460008506) (lf 14966579343) (lf 14966579343)) (node (lf 11806492703664705601592) (lf 9150666047623862812768) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17248952559) (lf 8707655914397899292686) (lf 17248952559) (lf 17248952559)) (lf 12080734260)) (node (node (lf 15503515783) (lf 900812294920142876) (lf 15503515783) (lf 15503515783)) (node (lf 135254360342678) (lf 1112518859862933518) (lf 135254360342678) (lf 135254360342678)) (node (lf 2072701) (lf 11006345252) (lf 2072701) (lf 2072701)) (lf 1116985075893731368))) (node (node (node (lf 900812293645844612) (lf 1117009265149542484) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605737) (lf 9298167911833444024360) (lf 35737416605737) (lf 35737416605737)) (node (lf 17248821469) (lf 8190993954647226564616) (lf 17248821469) (lf 17248821469)) (node (lf 3227913) (lf 140753461313646) (lf 3227913) (lf 3227913))) (node (node (lf 10268893321) (lf 123155906297886) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 9150593962542034059310) (lf 16711622825) (lf 16711622825)) (node (lf 13429788193594314407980) (lf 792710504258076684) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244381)) (node (node (lf 105563720745112) (lf 17047289982) (lf 105563720745112) (lf 105563720745112)) (node (lf 11953940565910645915652) (lf 9372081028500401651824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056419) (lf 130851414065166) (lf 2056419) (lf 2056419)) (lf 15436636262)) (node (node (lf 792726454291169416) (lf 8265006121918684200988) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14967087323) (lf 999897534573559844) (lf 14967087323) (lf 14967087323)) (node (lf 1139548161054703836) (lf 9445723847825856102436) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1135014320024813612))))) (node (node (node (node (node (lf 286725) (lf 878307492130979886) (lf 286725) (lf 286725)) (node (lf 1342104577880981538) (lf 1117002669220626460) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16846151899) (lf 98418102337584) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711701987074490430) (lf 990888681219260464) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1269899) (lf 1080981571400237142) (lf 1269899) (lf 1269899)) (node (lf 11216124835161333678124) (lf 9150620980841263448104) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15504023779) (lf 7231817306008113594376) (lf 15504023779) (lf 15504023779)) (lf 3260685)) (node (node (lf 12416393353) (lf 94569274638376) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 9298276001523035996206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139104127639781) (lf 8707655913298387664908) (lf 139104127639781) (lf 139104127639781)) (lf 3318163)) (node (node (lf 303139) (lf 138552693194836) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 1112473779482869768) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1728691) (lf 8781713106670514438158) (lf 1728691) (lf 1728691)) (lf 16912572540))) (node (node (node (lf 1597575) (lf 878307492936286266) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 7895981169550786134046) (lf 26941055082509) (lf 26941055082509)) (node (lf 139103053766869) (lf 135804450734140) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023808577) (lf 8707854091473201627184) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 783713206178758790) (lf 1080989267981631588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564863656) (lf 7084360466799689891884) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 130307497435301) (lf 8707655911099364409352) (lf 130307497435301) (lf 130307497435301)) (lf 3195173)) (node (node (lf 33537051025421) (lf 102266124582956) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 9298239982621621616704) (lf 68723839311925) (lf 68723839311925)) (node (lf 110620845065368920025317422) (lf 129751768203276) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3391859)) (node (node (lf 125905692565667) (lf 131956831289446) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989263) (lf 1112473779751305228) (lf 6375989263) (lf 6375989263)) (node (lf 974951) (lf 1062934181703024666) (lf 974951) (lf 974951)) (lf 837755301926486044))) (node (node (node (lf 11074084997) (lf 1026927930309902400) (lf 11074084997) (lf 11074084997)) (node (lf 129753983254668) (lf 9150368779262130241576) (lf 129753983254668) (lf 129753983254668)) (node (lf 53332690001951) (lf 17181892736) (lf 53332690001951) (lf 53332690001951)) (node (lf 116061638501487749844697152) (lf 1071977664975962172) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 10537345157) (lf 1135043453861691459) (lf 10537345157) (lf 10537345157)) (node (lf 1564857) (lf 8486457131592242069548) (lf 1564857) (lf 1564857)) (node (lf 8121016421) (lf 130851011411976) (lf 8121016421) (lf 8121016421)) (lf 3359031)) (node (node (lf 52228882915343) (lf 139649654702126) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 1144050658216755320) (lf 12953575583) (lf 12953575583)) (node (lf 70926084202605) (lf 8781343811501069385742) (lf 70926084202605) (lf 70926084202605)) (lf 13087473688)) (node (node (lf 3154452519) (lf 7896161310237346398232) (lf 3154452519) (lf 3154452519)) (node (lf 121510330785989) (lf 1153019920293822476) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 8707863086577828479002) (lf 8389615675) (lf 8389615675)) (lf 1144021518340046878))) (node (node (node (lf 11208351879) (lf 136352864755832) (lf 11208351879) (lf 11208351879)) (node (lf 855780697969049742) (lf 1144024267790204968) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1144036915530088606) (lf 7231754255613330292744) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141303956250817) (lf 9445795923012080205892) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10268893331) (lf 102265050841116) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 9372080991117006307372) (lf 4362543145) (lf 4362543145)) (node (lf 909419) (lf 7231817308207136849932) (lf 909419) (lf 909419)) (lf 3227973)) (node (node (lf 8191210140077751713934) (lf 131954281152576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 8855473108646722584676) (lf 17248559289) (lf 17248559289)) (node (lf 1153054011731837104) (lf 990869989521588238) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 13087801408)) (node (node (lf 2751766537) (lf 9297915703657241051164) (lf 2751766537) (lf 2751766537)) (node (lf 8120967255) (lf 16577151002) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792889672658419772) (lf 8191237164420267802660) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 837764098019508268)))) (node (node (node (node (lf 548871) (lf 1080971124630487086) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 9224371956933029675162) (lf 12013928496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099734106334) (lf 107763951239216) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 147337511141389) (lf 1026943873429831776) (lf 147337511141389) (lf 147337511141389)) (node (lf 132503030849709) (lf 9298275998224501112872) (lf 132503030849709) (lf 132503030849709)) (node (lf 15772442787) (lf 8707556831907562078216) (lf 15772442787) (lf 15772442787)) (lf 3211535)) (node (node (lf 10404368998033204142098) (lf 105564391079976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 137451504287898) (lf 9298023806540972556346) (lf 137451504287898) (lf 137451504287898)) (node (lf 132507057823917) (lf 9395732492) (lf 132507057823917) (lf 132507057823917)) (lf 3309929)) (node (node (lf 1017911383462019235) (lf 131955757547606) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876623) (lf 882803942382665736) (lf 876623) (lf 876623)) (node (lf 8389566517) (lf 90170288537626) (lf 8389566517) (lf 8389566517)) (lf 702645114081869848))) (node (node (node (lf 1335443) (lf 1008908580441292858) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 9150666011339979096094) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709890928797) (lf 1062957276212330564) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889590897) (lf 9445732861622180626480) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 783713206178758790) (lf 1080990367493259366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482931) (lf 8855274919476792344620) (lf 1482931) (lf 1482931)) (node (lf 1062975421309026468) (lf 990866690986704904) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162411)) (node (node (lf 1279072875734867994) (lf 123156845821996) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 68723570810925) (lf 1008923977697722454) (lf 68723570810925) (lf 68723570810925)) (node (lf 140203907735783) (lf 8707854071681992327180) (lf 140203907735783) (lf 140203907735783)) (lf 3219847)) (node (node (lf 125905692598437) (lf 139654083887216) (lf 125905692598437) (lf 125905692598437)) (node (lf 1835208) (lf 98415686418444) (lf 1835208) (lf 1835208)) (node (lf 2023655) (lf 8191237158922709663770) (lf 2023655) (lf 2023655)) (lf 1116978478823964700))) (node (node (node (lf 13221601413) (lf 1116998270033264704) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 7822257249148155150376) (lf 7449485359) (lf 7449485359)) (node (lf 105785658228184424664186958) (lf 1153057309057876060) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304359002305) (lf 122058944790596) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14295441541) (lf 1144050657881211000) (lf 14295441541) (lf 14295441541)) (node (lf 1564851) (lf 9371909854331165917228) (lf 1564851) (lf 1564851)) (node (lf 8121016361) (lf 8781641045777941495816) (lf 8121016361) (lf 8121016361)) (lf 3359035)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (node (lf 17114325179) (lf 9150593983432754987092) (lf 17114325179) (lf 17114325179)) (node (lf 70926084202545) (lf 90169483231246) (lf 70926084202545) (lf 70926084202545)) (lf 13087522846)) (node (node (lf 11745435815) (lf 9150548914451132366872) (lf 11745435815) (lf 11745435815)) (node (lf 14832804037) (lf 135799215980558) (lf 14832804037) (lf 14832804037)) (node (lf 16980598971) (lf 792723698397610020) (lf 16980598971) (lf 16980598971)) (lf 109964250382376))) (node (node (node (lf 1188972292462395396) (lf 138551888470140) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8781505959783715618958) (lf 9150539916047970631720) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8657838175) (lf 8707493781512778776584) (lf 8657838175) (lf 8657838175)) (node (lf 9482770504547611443392) (lf 130856648556636) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 14429642899) (lf 131951865233436) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 9297996778346138517550) (lf 12416622761) (lf 12416622761)) (node (lf 16040943843) (lf 6493992581253686394892) (lf 16040943843) (lf 16040943843)) (lf 3162443)) (node (node (lf 12953313433) (lf 14362935382) (lf 12953313433) (lf 12953313433)) (node (lf 1614019) (lf 9298276031209849946212) (lf 1614019) (lf 1614019)) (node (lf 2007267) (lf 8117450176030667472910) (lf 2007267) (lf 2007267)) (lf 14228676692)) (node (node (lf 97318121824393) (lf 6862972507520915324956) (lf 97318121824393) (lf 97318121824393)) (node (lf 6510256153) (lf 1153057304628690970) (lf 6510256153) (lf 6510256153)) (node (lf 141304224719069) (lf 122056797306916) (lf 141304224719069) (lf 141304224719069)) (lf 1008913530458210348)))) (node (node (node (node (lf 1106053) (lf 1135014320159031342) (lf 1106053) (lf 1106053)) (node (lf 7315267629) (lf 9298167905236374257692) (lf 7315267629) (lf 7315267629)) (node (lf 68725987057693) (lf 1062947930162167856) (lf 68725987057693) (lf 68725987057693)) (node (lf 9408965512754617893054) (lf 8781532981377116962864) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 94567463469188) (lf 1117015862219309152) (lf 94567463469188) (lf 94567463469188)) (node (lf 106114751766697) (lf 900815594528817196) (lf 106114751766697) (lf 106114751766697)) (node (lf 7315693605) (lf 90169080578056) (lf 7315693605) (lf 7315693605)) (lf 3195163)) (node (node (lf 102815008792731) (lf 123156577386536) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 8486511182484352008250) (lf 68723839311931) (lf 68723839311931)) (node (lf 1080994218402152620) (lf 107761535320076) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3260781)) (node (node (lf 55528894308389) (lf 131956428636256) (lf 55528894308389) (lf 55528894308389)) (node (lf 1486246157188972610) (lf 1062947927477813256) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16712114357) (lf 96767358402586) (lf 16712114357) (lf 16712114357)) (lf 963877532842246168))) (node (node (node (lf 872488965) (lf 1116999922454822970) (lf 872488965) (lf 872488965)) (node (lf 59927477723149) (lf 8412490009113151242280) (lf 59927477723149) (lf 59927477723149)) (node (lf 1008927827197329564) (lf 1153057307447263300) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889394241) (lf 1071964470836232252) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10403111059) (lf 1117024658312331376) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8412580083304722071596) (lf 1482805) (lf 1482805)) (node (lf 1892455) (lf 8117450172732132589576) (lf 1892455) (lf 1892455)) (lf 3326251)) (node (node (lf 14832345243) (lf 138550008840236) (lf 14832345243) (lf 14832345243)) (node (lf 4362592315) (lf 1117015866312949856) (lf 4362592315) (lf 4362592315)) (node (lf 140203773452463) (lf 9445732841830971326476) (lf 140203773452463) (lf 140203773452463)) (lf 3539325)) (node (node (lf 125906229436549) (lf 8264898033328603856920) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839167571) (lf 16577036300) (lf 5839167571) (lf 5839167571)) (node (lf 991289) (lf 122056126218266) (lf 991289) (lf 991289)) (lf 864777999202385950))) (node (node (node (lf 1105927) (lf 1144019867797536832) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 9371810772940340330536) (lf 7449468943) (lf 7449468943)) (node (lf 140202833862871) (lf 1112519965682810988) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358772929) (lf 8191345268403510935620) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 954848893111255172) (lf 92369177608216) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1564823) (lf 9371954890327439704108) (lf 1564823) (lf 1564823)) (node (lf 8121098281) (lf 9445732839631948070920) (lf 8121098281) (lf 8121098281)) (lf 3350935)) (node (node (lf 10671546511) (lf 131953878499386) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 9150666042126304673878) (lf 1581121) (lf 1581121)) (node (lf 8657969201) (lf 7231916388498450808846) (lf 8657969201) (lf 8657969201)) (lf 13087637548)) (node (node (lf 15503515811) (lf 9371657643955939688476) (lf 15503515811) (lf 15503515811)) (node (lf 6376054867) (lf 9530433550) (lf 6376054867) (lf 6376054867)) (node (lf 16846250171) (lf 8191147092427720228900) (lf 16846250171) (lf 16846250171)) (lf 1026927928699289640))) (node (node (node (lf 110512261243017) (lf 1008922877850550356) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 8486511172588747358248) (lf 35737416622121) (lf 35737416622121)) (node (lf 17248821471) (lf 639585917903945736) (lf 17248821471) (lf 17248821471)) (node (lf 3383707) (lf 140752387571806) (lf 3383707) (lf 3383707))) (node (node (lf 7895918115861830975622) (lf 95668115193886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 1026930677881012270) (lf 12953526425) (lf 12953526425)) (node (lf 68726792429613) (lf 8117306059743079727116) (lf 68726792429613) (lf 68726792429613)) (lf 3293515)) (node (node (lf 15100780697) (lf 16107765872) (lf 15100780697) (lf 15100780697)) (node (lf 1459221260487139394) (lf 9372081023002843512934) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 2023651) (lf 120955809267726) (lf 2023651) (lf 2023651)) (lf 15301959780)) (node (node (lf 101716705222793) (lf 8412553052910864777244) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376104027) (lf 12013830180) (lf 6376104027) (lf 6376104027)) (node (lf 1153060609606975724) (lf 8191345250811324891172) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 1116987274916986924)))) (node (node (node (node (lf 1597573) (lf 1116999922052169780) (lf 1597573) (lf 1597573)) (node (lf 4094009357) (lf 9298275991627431346204) (lf 4094009357) (lf 4094009357)) (node (lf 12839492374438441861148) (lf 1153057306105086000) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023841377) (lf 129754184122416) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1216014783430647814) (lf 1135030264486920288) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 864788446912544936) (lf 9150368781461153497132) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130307497681061) (lf 7231916385199915925512) (lf 130307497681061) (lf 130307497681061)) (lf 3375389)) (node (node (lf 8043618172539944263818) (lf 136350717116456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064438813) (lf 9150593972437638709312) (lf 33539064438813) (lf 33539064438813)) (node (lf 1957999) (lf 8781532961585907662860) (lf 1957999) (lf 1957999)) (lf 3211631)) (node (node (lf 88255274414891845003001860) (lf 126459138850916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794187) (lf 1153019920025387016) (lf 1794187) (lf 1794187)) (node (lf 16443547861) (lf 9445525683944693301274) (lf 16443547861) (lf 16443547861)) (lf 1116999920173121560))) (node (node (node (lf 4630618117) (lf 954868683447631936) (lf 4630618117) (lf 4630618117)) (node (lf 96768634421388) (lf 9371720700947792756776) (lf 96768634421388) (lf 96768634421388)) (node (lf 1826911) (lf 16577822828) (lf 1826911) (lf 1826911)) (node (lf 70926084087873) (lf 15838576700) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 14295441555) (lf 1135039060579942512) (lf 14295441555) (lf 14295441555)) (node (lf 16443154597) (lf 1026930677746794540) (lf 16443154597) (lf 16443154597)) (node (lf 135255434215590) (lf 9445615746041636225032) (lf 135255434215590) (lf 135255434215590)) (lf 3309873)) (node (node (lf 14832345229) (lf 123156980039726) (lf 14832345229) (lf 14832345229)) (node (lf 4228341791) (lf 1080990367828803686) (lf 4228341791) (lf 4228341791)) (node (lf 1144046262788341934) (lf 7231817309306648477710) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3178881)) (node (node (lf 8412526037914533249156) (lf 963880281621315608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430134419) (lf 1062947927746248716) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437688) (lf 8191345245313766752282) (lf 136905708437688) (lf 136905708437688)) (lf 1080971123556745246))) (node (node (node (lf 9597689991) (lf 125357748936804) (lf 9597689991) (lf 9597689991)) (node (lf 131404458762415) (lf 1035937876733116456) (lf 131404458762415) (lf 131404458762415)) (node (lf 1144037465621479638) (lf 5682227753418909384712) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224686305) (lf 8707863109667572662340) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 954862087519273092) (lf 126454038577176) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 2023575) (lf 9150666019036560490540) (lf 2023575) (lf 2023575)) (node (lf 7449976939) (lf 6493893502061884063756) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 14966841503) (lf 13423345728) (lf 14966841503) (lf 14966841503)) (node (lf 11806492703664705568816) (lf 9298240000213807661152) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16175194289) (lf 8781442890692871716878) (lf 16175194289) (lf 16175194289)) (lf 13087703092)) (node (node (lf 8486285992611741450374) (lf 7822176177757792567324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135254830145686) (lf 1071955127135223822) (lf 135254830145686) (lf 135254830145686)) (node (lf 70926889492573) (lf 990882084149493796) (lf 70926889492573) (lf 70926889492573)) (lf 1116999921246863400))) (node (node (node (lf 900812294652502150) (lf 1117009268907638868) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62126769446957) (lf 8486529186987256873000) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843421) (lf 8707502788712033533960) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 8707863122861712195676) (lf 3326217) (lf 3326217))) (node (node (lf 10268893321) (lf 131951999451166) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 8486529190285791756334) (lf 16711622809) (lf 16711622809)) (node (lf 13429788191944845590572) (lf 7231916387398939181068) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277149)) (node (node (lf 123155906789528) (lf 117661971955796) (lf 123155906789528) (lf 123155906789528)) (node (lf 125908377215173) (lf 9372081032898448162936) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056403) (lf 140747018862606) (lf 2056403) (lf 2056403)) (lf 16107266160)) (node (node (lf 828755251310133384) (lf 9150449837458353291292) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832853203) (lf 1062947929356861476) (lf 14832853203) (lf 14832853203)) (node (lf 1153060609204256988) (lf 8707863092075386617892) (lf 1153060609204256988) (lf 1153060609204256988)) (lf 1144021519279570988))))) (node (node (node (node (node (lf 548869) (lf 963877534318641198) (lf 548869) (lf 548869)) (node (lf 1342130966160048162) (lf 8412670146501176623132) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14967070875) (lf 135801497681968) (lf 14967070875) (lf 14967070875)) (node (lf 141304358887647) (lf 999895880608219184) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1155085) (lf 1117010364661170262) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678120) (lf 9298194933431208296488) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15772459235) (lf 84671522357256) (lf 15772459235) (lf 15772459235)) (lf 3293453)) (node (node (lf 1269787) (lf 95668786282536) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 7084387492795500675124) (lf 104466155454618) (lf 104466155454618)) (node (lf 130307900350637) (lf 8781442889593360089100) (lf 130307900350637) (lf 130307900350637)) (lf 3514795)) (node (node (lf 11208532131) (lf 139652204838996) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 806234502379896840) (lf 13490495625) (lf 13490495625)) (node (lf 9224480056518695862450) (lf 9445795893325266255886) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 16913031292))) (node (node (node (lf 1204363) (lf 109964250529850) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 8264916051025648255006) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510733455517) (lf 130853897093180) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023743073) (lf 8781641067768174051376) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 86871016292486) (lf 1117018065000661092) (lf 86871016292486) (lf 86871016292486)) (node (lf 434227) (lf 9297969755648862617644) (lf 434227) (lf 434227)) (node (lf 134705543946405) (lf 8781442887394336833544) (lf 134705543946405) (lf 134705543946405)) (lf 3227941)) (node (node (lf 51129237069837) (lf 105564659515436) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 9298276011418640646208) (lf 35738221912093) (lf 35738221912093)) (node (lf 110621361578709332567638062) (lf 130851279847436) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3252619)) (node (node (lf 125906229436579) (lf 136354877866086) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731087) (lf 806234502648332300) (lf 7449731087) (lf 7449731087)) (node (lf 974935) (lf 1071941381091983386) (lf 974935) (lf 974935)) (lf 878307490923020316))) (node (node (node (lf 13221568645) (lf 1035935129564659776) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693858444) (lf 9297942731852075089960) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 69825498701855) (lf 1112511168515915868) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002361) (lf 1062971565098647612) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12147990681) (lf 1135043458626453624) (lf 12147990681) (lf 12147990681)) (node (lf 1515687) (lf 9150539918246993887276) (lf 1515687) (lf 1515687)) (node (lf 6913040425) (lf 140746616209416) (lf 6913040425) (lf 6913040425)) (lf 3408183)) (node (node (lf 52228882882575) (lf 102266661453876) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114341567) (lf 8265105231896812109908) (lf 17114341567) (lf 17114341567)) (node (lf 62129856946225) (lf 9445426598155821203470) (lf 62129856946225) (lf 62129856946225)) (lf 10470121500)) (node (node (lf 6912548903) (lf 8265096191712208519192) (lf 6912548903) (lf 6912548903)) (node (lf 14832804051) (lf 806234502782550030) (lf 14832804051) (lf 14832804051)) (node (lf 17114833147) (lf 8781713113267584204826) (lf 17114833147) (lf 17114833147)) (lf 878296496611885096))) (node (node (node (lf 747680011046158471) (lf 136352865214584) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1071961176731410598) (lf 7896161319033439420456) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (node (lf 9482770506747171700928) (lf 9445804930211334963268) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 10671562903) (lf 116558702215196) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 7084360467899201519662) (lf 4362543129) (lf 4362543129)) (node (lf 16040960235) (lf 84671790792716) (lf 16040960235) (lf 16040960235)) (lf 3260741)) (node (node (lf 10671595673) (lf 136352327729216) (lf 10671595673) (lf 10671595673)) (node (lf 17248559281) (lf 9150621013826612281444) (lf 17248559281) (lf 17248559281)) (node (lf 111830139851395718072385586) (lf 1062927584633257998) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1638539)) (node (node (lf 3288670217) (lf 6862963500321660567580) (lf 3288670217) (lf 3288670217)) (node (lf 6510272537) (lf 1112510064575086618) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792889672658288700) (lf 8707745998485074772004) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 109964250415148)))) (node (node (node (node (lf 286739) (lf 1116988374428614702) (lf 286739) (lf 286739)) (node (lf 3288703013) (lf 9371909845535072895004) (lf 3288703013) (lf 3288703013)) (node (lf 1810525) (lf 16577331248) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 8117450194722365145136) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1206988891270258692) (lf 1035951072684589152) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751783081) (lf 9372062974519473537064) (lf 106114751783081) (lf 106114751783081)) (node (lf 8634112179769926238370) (lf 6493992579054663139336) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244303)) (node (node (lf 10404369013426501156891) (lf 13423149096) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026805) (lf 1035937877941076026) (lf 35738222026805) (lf 35738222026805)) (node (lf 139104396091565) (lf 990868890009960460) (lf 139104396091565) (lf 139104396091565)) (lf 3178861)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (node (lf 745539) (lf 12013600776) (lf 745539) (lf 745539)) (node (lf 16980582645) (lf 8707601877799440515098) (lf 16980582645) (lf 16980582645)) (lf 774702708119928856))) (node (node (node (lf 1597587) (lf 1008913531397734458) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 6420241649148895789096) (lf 33538124849165) (lf 33538124849165)) (node (lf 139103322218653) (lf 1112518863486812228) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889590881) (lf 13153894460) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1237139) (lf 1117019164512288870) (lf 1237139) (lf 1237139)) (node (lf 1532083) (lf 9150422824656682041388) (lf 1532083) (lf 1532083)) (node (lf 1099004218327990436) (lf 1062924286098374664) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195179)) (node (node (lf 1279072875734867980) (lf 125355869110316) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 68723570745373) (lf 1080981571735781462) (lf 68723570745373) (lf 68723570745373)) (node (lf 132507192058031) (lf 8781641047976964751372) (lf 132507192058031) (lf 132507192058031)) (lf 3375485)) (node (node (lf 125906229469349) (lf 138555109113976) (lf 125906229469349) (lf 125906229469349)) (node (lf 1966280) (lf 135799081762828) (lf 1966280) (lf 1966280)) (node (lf 2023639) (lf 8707745992987516633114) (lf 2023639) (lf 2023639)) (lf 1116999920441557020))) (node (node (node (lf 1351813) (lf 1116999922857476160) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 9297996775047603634216) (lf 26941189316623) (lf 26941189316623)) (node (lf 105785658228184424664121374) (lf 1062971569863491678) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358969585) (lf 129755526299716) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 14295670937) (lf 1144052853146370172) (lf 14295670937) (lf 14295670937)) (node (lf 1466535) (lf 8855446056262632734764) (lf 1466535) (lf 1466535)) (node (lf 8121098341) (lf 9445723832432693313544) (lf 8121098341) (lf 8121098341)) (lf 3178813)) (node (node (lf 10671579279) (lf 116560715481146) (lf 10671579279) (lf 10671579279)) (node (lf 12819226783) (lf 9298194957620464107604) (lf 12819226783) (lf 12819226783)) (node (lf 8657969261) (lf 8117306060842591354894) (lf 8657969261) (lf 8657969261)) (lf 11275427880)) (node (node (lf 11342766215) (lf 9150593950447406153752) (lf 11342766215) (lf 11342766215)) (node (lf 16443482325) (lf 882803942785318926) (lf 16443482325) (lf 16443482325)) (node (lf 17114816747) (lf 7231916400593078714404) (lf 17114816747) (lf 17114816747)) (lf 954855489308098600))) (node (node (node (lf 1188972293469052934) (lf 139651400097918) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1071961176664227982) (lf 8265105207707556298792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8657838173) (lf 8781280757807751200776) (lf 8657838173) (lf 8657838173)) (node (lf 9482761497348356702400) (lf 140752253354076) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10671546503) (lf 136349911810076) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 8855301942174068244526) (lf 12416622745) (lf 12416622745)) (node (lf 16846282987) (lf 738667308729532428) (lf 16846282987) (lf 16846282987)) (lf 3195211)) (node (node (lf 15100797081) (lf 15034024032) (lf 15100797081) (lf 15100797081)) (node (lf 1728707) (lf 9372063007504822370404) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 8191237152325639897102) (lf 2007251) (lf 2007251)) (lf 14362894422)) (node (node (lf 101716705222821) (lf 7084333436405832597532) (lf 101716705222821) (lf 101716705222821)) (node (lf 8120868889) (lf 806241101328810020) (lf 8120868889) (lf 8120868889)) (node (lf 141304224653533) (lf 129753378816036) (lf 141304224653533) (lf 141304224653533)) (lf 1026927928967725100)))) (node (node (node (node (lf 1138821) (lf 1008913530995081268) (lf 1138821) (lf 1138821)) (node (lf 4094009381) (lf 9371954881531346681884) (lf 4094009381) (lf 4094009381)) (node (lf 68725718556701) (lf 1071955129416925232) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 9445615768031868780592) (lf 2105473) (lf 2105473))) (node (node (lf 1171471) (lf 1117015865977405536) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 8264925065921484406828) (lf 132503030833321) (lf 132503030833321)) (node (lf 6778560549) (lf 8117306057544056471560) (lf 6778560549) (lf 6778560549)) (lf 3277083)) (node (node (lf 120407194837147) (lf 125355600674856) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504365) (lf 9298185936127558189114) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135039063399415980) (lf 8117450174931155845132) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3309933)) (node (node (lf 55528894341157) (lf 136354475212896) (lf 55528894341157) (lf 55528894341157)) (node (lf 1794243) (lf 1112518859460280328) (lf 1794243) (lf 1794243)) (node (lf 16980549861) (lf 8117360110635189665818) (lf 16980549861) (lf 16980549861)) (lf 1008889888743620632))) (node (node (node (lf 2483101701) (lf 1135009370007896122) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 8486276985408123666472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1135030266232520860) (lf 14765416540) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926621089889) (lf 1153029265336860732) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 14161240211) (lf 1117024662070427760) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 9150449846254446313516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449927719) (lf 8191237149027105013768) (lf 7449927719) (lf 7449927719)) (lf 3178801)) (node (node (lf 1286285) (lf 139649520484396) (lf 1286285) (lf 1286285)) (node (lf 4362592303) (lf 1035953272043389028) (lf 4362592303) (lf 4362592303)) (node (lf 1144046262788374758) (lf 9445804899425009385484) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3359103)) (node (node (lf 6641602578041397330052) (lf 7822194189957278826520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430150867) (lf 990890333708189708) (lf 14430150867) (lf 14430150867)) (node (lf 140754200477940) (lf 129752707727386) (lf 140754200477940) (lf 140754200477940)) (lf 878307491057238046))) (node (node (node (lf 1006706695) (lf 1144021520621748288) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 954873083440300072) (lf 97318524477583) (lf 97318524477583)) (node (lf 123710025162911) (lf 1153051258992459884) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224751857) (lf 8707854102468317904964) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 954862087519273106) (lf 13423018008) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 2023615) (lf 8486529189186280128556) (lf 2023615) (lf 2023615)) (node (lf 1621357445350457384) (lf 8781713103371979554824) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3375425)) (node (node (lf 14966579351) (lf 136351925076026) (lf 14966579351) (lf 14966579351)) (node (lf 70922862567473) (lf 9150612004428334268512) (lf 70922862567473) (lf 70922862567473)) (node (lf 16175194349) (lf 96766553096206) (lf 16175194349) (lf 16175194349)) (lf 11678081070)) (node (node (lf 11745419399) (lf 6346436651858344083484) (lf 11745419399) (lf 11745419399)) (node (lf 135254830145746) (lf 16577052686) (lf 135254830145746) (lf 135254830145746)) (node (lf 16846119099) (lf 8707655926492527198244) (lf 16846119099) (lf 16846119099)) (lf 1035935127954047016))) (node (node (node (lf 756688309476966532) (lf 1026937276360065108) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62125695688745) (lf 8855446054063609479208) (lf 62125695688745) (lf 62125695688745)) (node (lf 1843423) (lf 78074452492296) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 130857722298476) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 116558836432926) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 1035937877135769646) (lf 16711688377) (lf 16711688377)) (node (lf 13429788193594314408036) (lf 8707601870102859120652) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342667)) (node (node (lf 15101075613) (lf 16644636792) (lf 15101075613) (lf 15101075613)) (node (lf 1459212463387459588) (lf 9298276037806919712880) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2023635) (lf 122055320911886) (lf 2023635) (lf 2023635)) (lf 15302418532)) (node (node (lf 6789194545579406164104) (lf 9150422815860589019164) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6241869851) (lf 16577232932) (lf 6241869851) (lf 6241869851)) (node (lf 1153060609606975708) (lf 8707854084876131860516) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1116999921515298860)))) (node (node (node (node (lf 1138823) (lf 1135014320561684532) (lf 1138823) (lf 1138823)) (node (lf 7315365933) (lf 9372062967922403770396) (lf 7315365933) (lf 7315365933)) (node (lf 12839492372788973043740) (lf 107764152565820) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023841345) (lf 130853695766576) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1216014783430770703) (lf 1144037459983581280) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1080961229026328744) (lf 9297942734051098345516) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 125909316706469) (lf 96766150443016) (lf 125909316706469) (lf 125909316706469)) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 138549740404776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 9298167925027583557696) (lf 68723570860077) (lf 68723570860077)) (node (lf 69826572574767) (lf 9445615748240659480588) (lf 69826572574767) (lf 69826572574767)) (lf 3285391)) (node (node (lf 95119098552483) (lf 131956697071716) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925259) (lf 1153057303420731400) (lf 1925259) (lf 1925259)) (node (lf 16443547829) (lf 882790193923850266) (lf 16443547829) (lf 16443547829)) (lf 774704907143184412))) (node (node (node (lf 4630814725) (lf 963877535526600768) (lf 4630814725) (lf 4630814725)) (node (lf 129754184655012) (lf 900815594260381736) (lf 129754184655012) (lf 129754184655012)) (node (lf 53332690034775) (lf 15973376110) (lf 53332690034775) (lf 53332690034775)) (node (lf 116061638510497148659695712) (lf 15972810812) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 12147990675) (lf 1144046255204073539) (lf 12147990675) (lf 12147990675)) (node (lf 1098979476296319140) (lf 1035937877001551916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135255904018598) (lf 120955406614536) (lf 135255904018598) (lf 135255904018598)) (lf 3326257)) (node (node (lf 1302559) (lf 131953073193006) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 1117019164847833190) (lf 8523341871) (lf 8523341871)) (node (lf 1144045712696983726) (lf 84671925010446) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211649)) (node (node (lf 8412526040113556504708) (lf 1008916277895102488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043744303020015894674) (lf 1112518859728715788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 8707854079378573721626) (lf 140754200477880) (lf 140754200477880)) (lf 1116999920575774750))) (node (node (node (lf 10134560903) (lf 126457260564582) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 1080973873006903336) (lf 131403519221903) (lf 131403519221903)) (node (lf 1008928926708973726) (lf 6051162634893771505672) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224686273) (lf 8781650085962545086532) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 2080579607) (lf 131951596797976) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 9372026947921477763116) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 893035) (lf 78074720927756) (lf 893035) (lf 893035)) (lf 3547567)) (node (node (lf 105014032031887) (lf 116561118134336) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575601) (lf 9298276029010826690656) (lf 12953575601) (lf 12953575601)) (node (lf 17248952557) (lf 9445525677347623534606) (lf 17248952557) (lf 17248952557)) (lf 12483387450)) (node (node (lf 1384489) (lf 8264898035527627112476) (lf 1384489) (lf 1384489)) (node (lf 6510272597) (lf 1153019920428040206) (lf 6510272597) (lf 6510272597)) (node (lf 70926889492541) (lf 1062939679261163556) (lf 70926889492541) (lf 70926889492541)) (lf 1135014319756378152))) (node (node (node (lf 900812294652502148) (lf 1135023663659057236) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446953) (lf 8855464068462118993960) (lf 62126769446953) (lf 62126769446953)) (node (lf 17248821469) (lf 8781289765007005958152) (lf 17248821469) (lf 17248821469)) (node (lf 3178765) (lf 9445795936206219739228) (lf 3178765) (lf 3178765))) (node (node (lf 1253513) (lf 136350046027806) (lf 1253513) (lf 1253513)) (node (lf 9150449853405299277976) (lf 9150611976940543574062) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 13429788193594314358828) (lf 96766418878476) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293533)) (node (node (lf 123158188507292) (lf 123159530176596) (lf 123158188507292) (lf 123158188507292)) (node (lf 125907571875973) (lf 806221308240166920) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056371) (lf 8707854072781503954958) (lf 2056371) (lf 2056371)) (lf 16107724912)) (node (node (lf 828759099802173576) (lf 9298023790048298139676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16846135515) (lf 1112518861339328548) (lf 16846135515) (lf 16846135515)) (node (lf 2089087) (lf 8781713118765142343716) (lf 2089087) (lf 2089087)) (lf 810743599766863918))))))
set_option maxRecDepth 524288 in
private def p24756 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18cc45a45bd8b5216f23e0c09b0f6b01ac345c68b0e5619da2dcc5b911323c0c44a478985920b140b2474b88e610da3a1c0570e53022c388c6810e5a19e403546f78dee0e520a0c123073a050438885bb88fa10da0a0c39d024602043948439086e1b3400b8027010611cc23f81410e86354c6038e07028a0f3c792874b0f0205bc2dd82f101a51d0e36680850102020c0928ba919ba340c18181450e860cac3e08307106d1d0e04287b510460c1e1a583068e531ca4094812719f51ca668081251c091c4604280810e851b363c287110e511a7636687390d3a04b2394c7850e5205043b8875b0c3a0bdc3c48c19868e0da23d2c303024a1e923cfc06d0ebf1c9c33d475b8f0218bc3b847578b523b8a3a3c5b30f0116fe2d485be8e873644671812b1b2d1cde39b87a5063e1e7a39bc321065e1f92394cf11073e02043c2875f0e221d0c0b4874b0e8e0c6c18f875b0ea608f412181b30a2619943c087370e511d1e3a58711073a02140418d911aa61cdc0a287811c0e194423047438ee21e141ce84370e8e10541908e048e6f1c443b88f110ebe04243a381731e811ca63c280850102364418d831f0eb61d4c11e81a903661d3c26987748e233c443af808502ee05c43a3874b064204246c846e384ca076429b46db802e007c17a82f300ed1b26396871081cb00ac0148017003e03a4072430585520424182460585520c122dcc89910990d762d482fb0b71094e1fc81450219070e79a808a828305043a58c1d1e7605ac3a341438e5a1b8a0a0c0851b3a020c6af81451c5a05040a18c1b0102342460c8e0b08e638a4093874702ea05dc3a1876305ce0d7436d86d70e521ce436487370582070c129875704d2099428e83510c0a1e22705c0851b3a020c6af81451c5a04fc1ce846116e21d7c1818e0a983b3cfc0b38c1c9e873a4c33f4c1d983a1dc43a183f107da1e043b585930b6d3cde1b5803d1e6e02227a0c3f10e853cfe79d87469e7b0edc1ed4f3b810a36740408d09024a382a79cc36b01163cde1bb8f358d121b54375478f8fd61fd41f8878e8dbb1b7436f87349e671ce43664f318b36036a0e8c1d109793cbe1a181cd051e0992796c5a90b713ab62d48eac9e5716a417d8eac9e5315f42fb4f1f86a214e278bc5971e2d3c660408f1894e30bcc1a3829b06d1210653888411e3d2dc61a68b7085730a9c15c4f278b56171c30648b98a1617e2424c8b90c6218b442448b9917218e44284f258f0a18c43b14b71810a0abc5b84f2381020a6412180810052005c14c850d037a08f2790c50f0bf13c7e42a863b113d3c762cb85f69083188c31288409e2302141578f109e37171c2fa4f198a1e090a78bc50b0be9226678b88990c62210278bc62f0c76214278ac5970a1612a42bd85f29e27166c2fb4f1186820c1a787c5a90b223c2c16385b89e1b16a42ca82f10b713c2e24284bc8d871ccc36146c58ba6184233ac6750d8a0b02784c1d90a5e12fa783c6d706b13a261578e889e0b0abc2d585d30b0d0afe15682be9193230c464861f10993c0e31a88c29e03088426f84fa84d7171c307426984d20b4c1354eff8272060a77ec9bb07d626da77dc18703b917f6200811a8bf317f42b585f89df316a42c889c894d315ec2554a55855e0c1a3edc5a91df11f462cc85fa8f9f1f443ed83eb0f9d294e2d48a68896716b40ea848b097512b6256856d0965294652a8a510c46294a77cc2fb0b2616f277bc2c505a607f2591cb2316ee187c5bc4ef582720f3421a4ef38b3a12a232ac655068e1842778c2f903fd3bbe0258ecc826f04dc776c0810092024a386c15d05bd135e37484d70ce719cc3864095810208ec02580949dd73b1c7648ee98e261b9639386e49dcf0b4c1b44ee5809204f609e80929dc70bdc2df49b594f216a44da8a6d14f13b7e2d48ede9dc3020402680949dbf0bec2df4a7191922254315884c94df0bcc17c81808e131364388872d0e11273e2b5857d07a5273611b80948403074425f41fb83f60b1c10049c985f616f2072c0e701ca117c1ce8032938f271c4e489cd07be273a536c2fd0b7d29a617e85bc94cf272c5388a7907be29b24e5c9cb14de0f8453449cb87ca0fac53349c7938a272c1f089c6938b0f941f589c49dbb020c0544edb83b2121425d4ed98b2216da76bc03b044a3b560458ed385063b46340872d0d713b3e2a88ec69d9b020404a4ecb8e561ab2764c36b092600e41bc467181161a0c33886e506f13b1e24984f89d8b1a14761c71f0df93b061b58499007e0de275fc03703ca01b2359c6730d653af627383a09d7703fc0694eb98ac20ec275bc6e90d531c143544eb58806161a759c55709ce1452357c72d0d5d3ac6128809c9d233a4435746a780761a9c0454eaf89ca09341034ead8b1e16ea755c07b00f20be40fc47258e661c92754c54709f13a9e26f84f89d4b0b0436087390d893a8e0f8807a9d431ab4395867e9d3f155c1d74e8d86a6171c7464e9d813a3a6e1c682069d3319fc74bc72b0d153a5607e82de9d271cac3494e918e5a1a32747c7170e0a1a1a353c19b0d061c9c3534e8d8b5611643258610818b02e406280329d1716b40e882de9d130d345b8c5d3061514d62d58535098307642604a859d122dc42688a849d13130c2638a889d0f130c5a04e8583a212ea0d5c0e907b1067e0cf81ab0065) (q (ReplayFast.packedGroup 6 0x1c9403b4ffd809a024a7fdc0571d613fe6268806c9fef04c47ec4ff584aa081a7f9c25b06113fc601e8fef87860dda7f6c3f7021d3fae1e485869fd30e4c20e49c5826227127f3c49f094e161a7f2c4071b39181e303866a81fb03f40f64fe38e4214927efce9307ee3f7c0864fe19d260fdc0888fdf80221b2a7edc0451fb53f7602b806a9fb707c403b4fd98162046a7dbc35f1f6d3f5e01a80889f3703fc7cd4fd580a20f347c14fd384be3b727e8c03d06ed3f3e26f86ca9f9b004c1034fcb80ae026a7cccfb700ed3e161168ed49ebb03e408082de9da3097c0554e8780ae095404e49cd80ae02724e2c0b101a91d061fe83ff093e161a39cc5d3069a0c22129c14504a6002404d41ed83da07d416f473380ae19fc74b809c8e63027400582068e5b092c04e472b855e3e62386c0e70e191c9e1b58f848ce30dac338471b81022732301c3f113890dde1b5837686f70dac1bd437586d60dd21bcc36b06f1168e2d186028e0f131474342b7854e0ada36fc1311da11b561578f5c8d431b7c35046d38daa1b4a35ac6d50d691aae36a86aa8d371b5434d46ef8e5a1bba352c72d0d491a7e383869e8e171ccc39846a38e721a8a382c7050e811b4638286d08e071c9c38546cb8e561b2a37ac72b0e351bce3958702872b1bcc1ca46f18de20e52377c6ef07291bb637a83948d971bb41ca42c18d960b027e4c04707053c2e332875683a316b40e848c3877a230a135c5ab04d53c262d68f089db716b47854a718ca629c232ac5ab0ca917f604285fc94db16a45364ed98b523b624e4c5a913913a162d68eda840316b4100411d810a047208cc0850231047e042811e8243021409040ad810602b2306c5ab0c190c36157830c8c2b16ac30a460f8b56183a08dc08502350efe1b783be8123020404845b78b5216da309c5ab0c2512f62d684bc898316b426044b98b5a12e2705c5ad1d0912ee2d684ba897f16b425f448f86e2123a1c1c36d07050636158818c8157020c05540a78106029a049c081012506ae2d781aa87af16bc1eb43d98b5e0f621eec5af07b90e161b683848af315e47054fc78b6613627e2c1430cf10e1602983cb094e0e127e1c60116f13ebe1ff8fae9f8316cc4d440a581fe3e740fa81ed119202940bd4ed181063b427dfc25705bd1c8638287209f7b18042934fbb84be14e2052c8c901060d7c14782df00c602927dcc13901fe060a367c0ff0d9d3ede1b187248ce300f411984990ce13ed633c868d00d6026c07b813f02f91c9602f87249f67088404548cf86be0974151472580c20b7a367c6cf01a904f6040813c8d9f008403b46c786f21ac677484f88cfb0db4467407f8daa19f203ec07d002a01fa2b3c5970be911ee23d83b084f3178c20e42618582159c39286c68383070413c86ce83830e2c35841b98382006c0dc40a98106019413080a89f630ee42064faf87fa161a7d6c00f02213eae01e86709f531acc34c46958e5a1a527d3c24303810e061b683809f4b079c0374fa38cf21a0639686809847308c61282de9f4306b40fd4f9f86de0e827bcc36d00a60e0a71bce310bba38da38fc84310ae188c42746fd8dfa1c7c3734f0387f610d26dec3ed083d34ae6de8d2b025233a26dec125025636f2768c14f1e052a462e88610951b178c27d4289806a079c0458ed105111a4e01a869294f72a3453d862315211ab67bc86ac9f3b01747cdc04300ed3e667ae843686170abc1a5830a90a311d44284f9792d6258c31189669f2b0abc1854f93800a081a35fc6d50d7d0bd60bf817d05ea0da27c8c2bb036d3e3e00a8f8a8d9f0e2c3674f899f1204427c6c02303753e2e01181b69f13003c10546cf8666043c74986ce9f0f124427c4f85807a124c3384f8386da0e1233dc025074101c6393867b00df01c4000806e9f0304ac7bfc3c31e6d3b960408ee49ef70db47bd4f7d9d1e023a7bdc05107093de639586e09c5b073413343db810638b422f80a7076e0f6a184c2af06113dde02e8edc8e970fec3a54f759e7e0e8279ec5af1e793cfe27784ed0b0d1ac679f83030d621a5c0874f738bb63dc61fd8473027210da7b7c1bd05760b7a7b6c21509f53dae23784189ed304e421a4f6788fa0eb26cec4791b393d9630584609ec7011408281f300fd3d86303853a9ebf11cc77a4f5d8b9a0c227adc3710b0d3d661e788989eaf11ac20e4f3f871a3cfa7aacecb0e1d3d4e24088509ea303fc03c4f4f86da0e1c4674f4d845608a469246898daa1a227a5c12501193d2635c82849e8f1ab439586b687b7018c1ed4f4588063d062d783da9e7f0c0c1044f3b8b3217d2792c0851e0702c42fe4ee3810601740534ed7810604f276ac035011538b62d785ab08c938a62d785ab08b9382e167858309751a4e044867f0d021cac39686930cf20434004806c9c0f00d403646978e3e1a5a702c125046a023433f872b0d260c0c0874d9d8c0e11826c8c1e31dad357e60d808a9aa7178c11a812b09f63a3c0464d098e2e1bfa66ec36106ca0b7a60ec2b3056200ca60dce8f09f5301e01a81e71da91af638286bc919f01441e68380919305540ac82de8e2f1c1438b45298a520e82461c0ed07b11b162d5834d0d8918462d58610913317342fa4855810a0c1e157830690a3156c1d8484d91922134428861910a921363128631119d2126424884d1186) (ReplayFast.packedGroup 6 0x3542066c497092a35c205ec0cd017a00ca59fc3d9138d2a9e7f38a6180a63e0a52ecb3f14c2132452e470b954e37343854aa7954e088410f8cfa954f24ac6824aa5995e04946464aa395462ae4553830f15612a8e5518aa906362a92551c315064a2a8a8a1c139079a014406d513f807a022a3dac0570f6a0272844c91709aa267a6ebcbc700ae2e1a6e6c22d1255094e7498e97074a094a688c49306f12cc602b8c66965b00f484449c381da00ca4dfc23504663732495c73b1c1208bc6eb473b845208946ef470ba27e34441118cf68b8724b449583e51265168e2e185a30bce1c2c39d49bd937a2cb44df83e513852cb61f483e7166926f659689bd07e22cc28a0c2291e7144fe1168227045633ba397cf330e5d2cfe26a84cb167d3ce601e8f38a27b0e6c89dc5ad0b5614da869c05700d9404e02780d296a300e48094b4d872e0e74168806718392d26249849517e1271e4e38603168f2d1c1f383e316992d1e5a483ed16a1180e1f7860307d22d1a59dc04f01ae035415690d294b7296c59d8b3909a62d0259dc4d109aa2cea52dca5f14c2133c52d51398ab60eaa89bc22d0a8e13ea20dcec5083544d61e18418a2670d3c1334099850a1ae435b86811d2e022c0008098a26303bc0738078a25f1804227512d8d321acc10442f985f207f260dcc1b011d44ae203815308bd107e37e841e8da71b4c380512986061bdc35a8208a24f04041b18182a24b0f0c891c3770dfa106a890c0ff00860d7c1b190630e4a02bc814511f829e029a88ec14f1dc5446e26f820aa2333c340db51178c261834162856b1e5919562e384550ca9172e0198c1d03a60b7a2e4c5c90b960e8288ac015004606fa131c263222705640555111849a0822887c13b086919ae336866b0b1e2722886c03b092a43727d5c36b1f55442e23e83b08b47170c2d146498c920d44298826aa21315ac2b7845507b20b5430851078a5a184a882c5290c1d2cde59b8a6114ba131452d4b37a20a134c2668b36a20b2cfc2638b3aa207139c28b51018b8e18427abc3f51ead43fe1fd83a0a1fb00ec119808aa1f7156429c50f9892a1a9a87bc3530c2943d6365870f09f51c6e025871aa1e7139c28950b7a16e3f62878c133080210d2877c39b08693fae1e88feaa1db0e54875cec3083143a609881531fb1419628d85150b924192873c15b014d42c680283f52161439627584e907960f142c350e386ce0a92355c6ab0e3143860c2819aa1bf00d486ec4f921b73a3c04550d987ee1bba768c15b1da1435e74b86b69d6f3adc1bc46c786d6124c2a886c69fdf00e47f750d589ce14ea869c0af05bd4346855828b01ce3e727f1cfe30dd9433e2a88eeaa19b3adc0cd50a7842a429a865c1df053d432603f806ca18f3efc0b0c161014d431601080d8a18700fc24c837aa183094404f50bf89be085410350bd89be081a758c3a71d6142ee16c8266a17310dc21a85990b92161a1a6c5d3069a183a85bc34b023d42d620584092167126c2508586a1633b0c1ca50af89323aa2855c05d1f7e07b485550ad85be42ae0818f9ca15303c41ee4ea989ba3aa2853c4df1d9d42961fc90a387461b2a84ec05d213a427a7dfc0a71f7e3b72850d069011d427e02e8fdaa13b029c76e810301f63efe1a78fbe9d47011402e8ea2877b0ef47a0509b826a02c408f50998742047c2ea8308a12f0fec21950958cf21a047eb5093834e00ca848c3f90219423e2728206a11b008c0de508b827e026a74cc09b1d32022280ac4a5202942268348088a10f0884393508588d6106274ec24b030a3a72841c04101254206112808aa0ff10042fe811f0dab10dc0a886d4a0fb010c03c507b85e607e283cc3a5028a027a83bc0d30b42035283ac2bf01a541ce0ad8ee2a0e302a4837c8c91dc541b623f8436a0d700f41128497011641a679a8378a0cf13ac832c4e90b0d3f0e2d98fc2a0c7034c06a90618b420afa82fc0ff1fb5417633984d89feb086427281851fe9416e01380d4a0b3084c2728ed50d121bda82bcfaf0b0e13ac1d050558a9216cc31f505383be01b281bc05107050666344903681bb00d411281e11daa1a1c34186a90ebe1b94703806f06ee002c07b83c103320ad406bc0dd0032035a828ced51f46381a827c681209b084c045504b8432022a824c00b0d4d411e01a81e5201e3f14703501d849a4072282c49b09420df47d784390a0a0e82822c4090b0d410e036867920831a0481b503f9f46022a81ec5f11f3f17ac7d78f9f0b0d40ee0a78ff6a0730d2436a503784263b5280ac4e70472405281acfa31da940ce10c90319daa40be33f8e971d0d40b62528fd4a05701740b3815902aa40a60f680768e631a1c33f86b31d2e1cc2750cea11d5d3e6611c8f98a04f176c28950258cfe023a811c053094a3e0a810c66f0cda407e2e38614a03b152c6034e87874e3a1a80dc0a700c60b7a80cc3b707b1405e27390158ab214527fdc3a71ff5404e0f3806d1f8a0dda7efcfdf0df13e66022855903e20a7c46782a504b23e6474ac1051d2940161fa9004a0231a24044500f892e0de2806c5990bed08de0258237012103ae07580ef0065402e2ee855309fd40260108078a00f0614103500588d2106a801c3810b3a12aa6cec39b1b3940062ee855309f53f361258fcd0d1a02727e6c6af09be092c7e686ee9fff))) (q (ReplayFast.packedGroup 6 0x15447aa524182064902927c6e90e2e429a85dc2d521754936374871709fd492e76590bca25b44b40855249855a0ac40de524789261dda922c2ad056215c42c184a90379490e0f981eb05bd490615d901281eb03ec05780f4a00f3b0437486b309be086c8034f558926137c10a8f55000a1ac21cac3f702520e5285fc7171d4d3d568538f55217d48fe1a482669f2301140f98f90a47b00b40db523b84562a32753c2151d4d48e626f90e10d5613f291bc24d0a4d03f6126821501f948d636486b8823b100408e40fda11e3d5407e52338932089c27c50b9a1720e8284dc401213548c6041805d008a3072917c05d0711424e0da9092a45b0ab415881bea45707bc15d81b8a0a701548298f8ca45326744cf922789922682912cec5011d058603181609c8b0fdc093841c9b8301947df4da79b4e04940958dc09b4f369c0938e44a4470edc1e94f35811e3cd41bb415984b60564056522187ee0fd4645521f81fe3e7290ec49724370614866508f830a423a90cc513073610ca851c3f509ca428a863c05d218d485e15982af023d1cae23e8401016242bc395521587863ce2909c021014d48460f98076a08b102c822520f82b602aa906c59f057d482e2b5857b095d406e464901a9d6f019476e42ab871247420cec2ab054e3adc0ce4fbd87463ef2904c597095d481e07d8f9ca40b152430089aca19b00fc86645fd826217f219dc61d06753f860948fe0a23708d488d411184220442086c12702190ba631882e8a21b08cc88651ad9db246b28c8c47923210e3e009838e8d2f085434b4f4b846a3d2a4dfc22d137d180e07b8602969b0b3c5a652038ac611ea807c03f201d45a60219168a403164c2de4fe582a63f92358c6b106f147fe0748f3c918716bc46151fd8b220d728fdc557220547e62b08516936726c44b58631136547de23b8eb8a3eb10040998436a3e7084c79c512f88d644ba1c8c0431ea203fc098805f1f6e0e428f8c04301fe271278fcf1f0a6d42be0a8835f02fd3c962398434826b04d47924e95870e3f2207ec227215d017e02f807901fa01ea02fc06100be3a540f6807ca3df11c41d84f5180863d42899c4770761413e77191331eed0bf617e8f2c8daf00f4827435b8dae0d6a8f6c3a5049227328f5c3c3200947a61c483aca3cf015c7da51e5817600ca8f1c069071147861168726a3bf0e847adc36f1eb5477601c822101161a0c3728ec8a193079c8648ec8a3b7164c2db4f7586da0f142108f74a3b3124481b50cb8492432a8ebc55d075d3fce0a7840b01563fcc8e051d58a7214f41a984ef23a7116430850e9880e43a28e8c561075d433686683788cef07841078057006e19da74ec3a5013519de03686771d2e19e43578e9c9d37092c74d872ca193432437551cf88e20eaa8e6c3b707ad472e1fa90a2a39313742a184f8a38f15748e2c387075d470e02e8fd2a263017477191311eed47060588118a37f12041d845338a660e822f3c5c50bcd1b761ce816d08c117961cf80830dc609a215cc58d05710ba61748589062a17141ad86dd0bc946f617591bb8b360afa8dcc65b05ee3ab28dbc58f0b6d46d6040824303e209128d9c5c50c0946c61a88612a35f0d2429d51ad8052005c8d5cf0d1dbe06f219dc33b0d861b641ad4fad9d963a4c104820507263eb28bbc3a722ed3d0e1a89100821b0fdc0868f430119425601a8057212a01b22cac59505e216f28d4c2f10b2a0afa8d3c55d2215469612482a2a34717bc12151a1873a11f421a519f8bf216e28cec57d0c1d0036006809c8f73110c22387b8a3370dbc8a851998ee61dc40194c198c8e3ab2328c2f70ca23062898c34f00f201ec8988103039a0b7a8cbc99707ce23828cac5b308de265a8c9c59314a54646304815d08c1463e4bb8fa994da3b7c03e411187ee0c0c0888fa92221463676f8a6d00ed435e04f90d7050919061ab85e10c81462e0c28eaea10300ec840405b87f6462a02cc05900b5462e2388460a30f3fec12891869f970e947e551898e5a461e86b8282a30b161c79f837121fd460e1cc853e8e571cac08f518180ca099a199c357066544462729110a2ff04fc055517d88ee0eb28bdc65f030545de8bb809c9fc30c0c2728fe0a2f303fc03e4e338856036a68dcd1b043a38ca2fec0b11fee10242fe907707a603527c6c0151f1945de34887210a4d1c8e35a8722a2eb0ea44cb5173890a12e28b8c0491d9945be2d98976a2db0104766516b9da60232199c5e106651a661098d1a872305440bd438f871e00441c8811106061a64359820a82230c0c0948110816b02d40a6811aa2d302bc07d80d8821b049c08651679d8a02328b2c1f10549458e251849d0b0d446e2f184dd18351a5e26f90ce872b137c10f8303072a1bb434b86b30222003c88d504780ae411a8b0c1e100d9457e116808aa2bb0ddc37e841899bb029c0c0806300ca33728adc41d202340443805159824e3dfa8abc6e506e9106e20d808ca2ab0494129405b80b619d28a9c309023d120e2418260a2a303a47a048e991de239c1f088e8a11b0054846472980ae00d4394514f91de0fac475514d809e03648a5c02d037945268468076a18b010c8628076a0df15c42b4906ea28f0944141407180e21a0a7e5c1451f954516117808e9b9b10ac2cc85f29a0b116467dc3530c2503360668d4b0926) (q (ReplayFast.packedGroup 6 0x15ac25548dd87d223725d2c047070e44c255ec4951579297624a8a34941715f42fa40e981d20f72474c2350466376212bc21d04323762081c25703e2010c4748a0b06e61c6c9228bb50205095e8e182571be2095c474805d238629745d28dfd18a9297652e8c52974b00fc12b88e92386040c0ef8ba509263b0437486a9043643825d2c185219a085c724425784ae29745fa8bf717fe2e92081c05d1f3a481c0818fbe97ff3ddc771916d04b6434252ed2751eed095e5d288e91eee45b412b825b051637fc5ff8bfd14b937fe10682490d5937f693a8edc974b2e947bb82491416401c6794ba591d2282c6924ba3974a2e8c16f4ddf86e20e6428b92090a29369602292c29acf1b941bd4a0b80ba421c7bb8ee304b605544748d6720be487c50592cd03d9359e474911d20e63ddc843803d00ba417c90f829122162a946b34a3595ae28d42668ad891d33b8c75c816f213e05ac2b0910b1eee095c1b98043243e07d4145906f20c623a405992d09acf023c6fe92850d0532be6298c5505bd32662b78f2896530d9c23f818294bf18044cd4a5da40e42b2505c21917f923a690691bb0a351cae59489c107de2d02356c6ad201d1b462b684f08d9f08849654331878e02cc06a425394ba2d0459e84cd14bd082e2ce83d30b0212ba04dccaf04a6026a085c10b021e003c1c9820a84a73ce41e0908704a60ad61e18e6a84a703fc367409b8e5632bc4748a0b1e72421c929804f007a022c34186e506f212443af8f390782421c02b8743230a03dc15a89c5154a326404d8f7f1b7d026e01e874301ee015c045867f1d263a5c34386d10d661a048438253253a0c0c198838b06aa026c8d2813f0aba060423b8e829933391c552caa5024a04ac6df4aa59b4a049c72148e99e720f04843803d221604e423e8f250ac610d421d840107fa0ffc2fa858f0b36035c07b81ab0e862a944744a0b807a022c34186e5201e1a048438ddf1932282c7c08df69417015c09c847d234e3ed41d38dfe8e5732bc843803d1ace1cac9088d7e8e57421c6b38caf007a0dac8d38d8509ca1cac6a18125011e19fc34190a50dca360c1bb8a0987823c92395c1390e5527764ee8a09099a282a7c5c1ef03d20b7a657d2e3009e08341b98caf01fe07c49588f8b258601f424882bd165a12a4091857525923f6c9674cafa5c24b8c8bb8caf210e0874723cf7f1c8532be8438e47199604ac6574e47809e421c10e8057007a0dcc7219257024e1b843758da51d2e01fc8748fdd1c8e03dc1d2908b0bf945de97092e3210e4b7409c9087007a015c8bb849106f2050c23e91a71f6a0e9c10e8e48a2ef0834915847d2216469c2b185bf043a15047248e4109ca16cc12a894122ee0a4c4e44dfd9bee37f493f8ff0a5c7421c96552e1a10e35e296fc5cb03ae0b7a1c6c2c707194b7610e8caea5b71584885438d858a09ba1c5c38b071a3e22792c3fb02723c9296cc03d0256489496bc5e11ead3f6e07f8fdb22411b3e885813908fa1b3c14d8182a53b139494e46cf80861b3a964c04301fe4b22781c4711e054b5605892d38262034a968c3d301ad4b3e1d48182a59b08645ff52cb843237ba964c0771f6e0a92963c57707a54b1616f82590546431e1a3853a84bb091414f425984b20972855d0c705920b14855529d807a4a72961c2ad056206da960c0fb1ffd097612e82dea57f079487052bd87120eba943cead1e5a164c21c4f6f809e492401180631edd40861569286939317fc7cb86250c56265a2fdc4310bf5199e2b485730b56199a335d0210cd627242b58614a57700f495cc4dd0926150c3585281881a0e82812d0a302564092847d0a325011ab6356908e85430d9c2b182a0a56f0e248eb52558bbe49527f9d03b02623fca95ac3a50d954ace3448ed4a49b49341bc52b183e23e3482f52af8bb616ea7edcfb71fb53e2e02780ff03e23e2c7ed52ad89ba151427b52ab89ba150c27b47c180ae1f02954c5ab0a794a9e0bc83b0a54b151488d46cf82721b3a951c499249a3b0292ac54524a9436e38b8f009d8f00f486d8ec681cf060c073817ea543158c94c529f8ac646fa94ec3a725370954398c73101154a6624083b2a17b022c343867f0d663a5c85e809ca52f04fc0bf5211878604ac79a511b8256446a7d6c303024a3eb481251a580ae19e43468e07139a077c8d25169807a10cc21b83c102463cd284bc471212d03d607a83d70ade0edc15f916880e307840389080a0e301749089070a52b13742a18ec69a2300f4688411d82660472949c13908754a46344915ea51f0dc40c48032a51b076425f528b8b2e12c2944c5db1e013b4e769915ea50f0bac16f50cd892e4332942c6e5201d4a0e1098928883f0f0c20f8feea5031b847f7527f8dfa47aa85ec00b217949f605983d29ecb11cc1fd8f64a4f70c0c8884fe389ba3f8a93cc0a70042034c175817aa4ef0aec06b44659e82119293ac249200d49ce15d82fea4e316bc2d58462a437125c107921aa4df1bbc38e526d8bc604a420e526b8c9a09aa908c045020a4842934c1cd03f1499e1a18368a4cb0d0c133526389ba472a930c3470c254616035806d01ee077c8a645e98bd217b48c2525f8baa0c3292ec1431fdd496e2ed8f6d89be3db292cc1df0379495e7f78e42a4ab137427d52538786332a928c2bb2299199e2fd86669eab) (ReplayFast.packedGroup 6 0x286658c84c7149d27d6507829902f20d9c51a89f513d327a4197831d162d27d651a8a0f1c8238242ac860f140a27d44ce4a0596de2db430e8b5693eb133448b49e9943227d418f89e884bb075450241ed85a6097414d8e8b03da0db41c4885d0e0e217a12ec031004a09740ee8293141d09760ec84b90aba0e64289825c947f134c26787d8946f1f7445b84d1114d0976776825c941f29f45428b6915022d9a502c1db23c9278620b841512fd168e20b84151695104e4f08a37065e2a1a19fc41312e613345028af9168a2cac59a8ac11686105419f85230b16168a209c91d123228fc52c89db14c629945188a57067e148c20985890b470cbc2d149d58c022d8a4e9c16d02e60d044e98fd914a9274e1cb901e93a327444e98a0d0896285a4e9c447088a283a4e8c9d313a2110c4ea52e180ca029a96ec0bb0196033c8f291990eda466c969c3df0edd4b464788985082626628f2c0cb23c94b260e792c894bf11b452f50d181fe4342967c5490b662de2966c5b30bba2d7a722c39b0afa173c2324dbd87ee36f4722506988de17747224f578bba3d5a324c3d1154d0f6e23883fb02b647bc907805b07b6192484b4e8d807241a476a4e4389ce02a412f8e431db602ac29d8e8d0a254b2e2db8ed90b1e144a445c1a911154b260e58032a58f173c30652bf878611bc8914a278932289a958c36b21453df601e8f7d25293af60418ebca55b029c03183dca50f0bdc943528186da0e22534c56b14d11226244818c96cb16042bd840c950700dc95f448d806206342c0857b091a4a02540c4cb150119ee33d8edc94fb29f45b28a7f098a2a0a5b2c4d3099a2d9253ec4d50992133c53e529b86da01dc1c45223918600cc07983dca3bf19841d850c9890a0742832c5630b7d407e52a83090162102c84c4ba58072432234dc69b0e312dd61e483d120c91b2636484fe8bd717ac28085f123bd227e0f290948e5f11dc0ad816101560ec4397889f1e812d4e29d853703b212f2583c3871d3d28a61a28368944f08cc5d2489f8afa100c4df84608e5f117c2318405137d1816397860491170bb48dd4881855a0bb416f47c386a2407a3ddcb5316ea110c5ac432d865a0c7c58347b98f72227c440844b0f751ee63dc888b088a1f0a512ca251592289c2258ad4944b488c51284431451488e222844715992c26188832906462c22704ce3d0d9e086c677449b86da126c82b4ddf843a3822592c5ff16492c7e3128b1e968f0db46ef42e9866a0ba2301c603168d462e107918aa16f02c485b4f6582ba3d9222bc59324450ef6078845681db03b41de5099810a4262282c36d0a093f3610a8fcc9ff31d7c3728ff906f14a162e783a0a4ff34148d880aaa4eb07ec482526986e60e2292ec5b323e625da92bc0a904c6406a704c2210426382274dc001000a3a6a92ad0e91b3d458601b91608337089c0cd4f298a963ca2929c5371e3e2a4290dcffb24ba1a3289cc481227148464e7900ca26f137489b4d918a9609446c852098d0e481e3598ff4a3e73b648ed8f7a8daf079c02b86d70cf2381a860c3a72181470e2b0809aa34b0e1c1d64743806a08843a1518584424a6a80cc5b31c8104ce099840108fa1b5609a86d52135115e22b90188e7708b439d5009803240228bbc2ad05da232270bce171cca15547094e178aa2153c70b51538b662d028a2cf0d01a544761e191f2937f14c41a8860e925726fc4954b7b9f12099a593c5851e812c8e5bd8b2716452df659289b2964f2dec5be4b25964e2c8c5bd8b24964f1884314861b164d2df63198b7c96f718e43128b7a964b188430c8b2496f718c45bd4b1f8c32188c58f50ff85a216141ec50fb851e0bcc9334ba5807a2e940474cf78926125c67b50e1852249a2868c0430bf941b62f7906ca19b011c7e483810b3a121c25550bd845a092c85e4f5f87f63d7a856ce971d6142ae1c3917c8def1a6c37b460788f2181a852c477213f155c1d8448b83aa122c25e4e019c0208a41128dd89c0338041178dce81f702c49208085213a422c4e780450e4a427c06780fb05be490c0c381bd006616747ad509f8162273c83b83d30772454a84ec569258d422e2c2857107a52f8e0938be2a0e7129474a506f8c3225a2815c4e9091d3e2676e834f014d3a7609380888d6b015c74e469b8d361ad47c45025a286312a807c2671db9401e021900682330abc159814f02620462803c2ad056603fc9694fdd8ae2161415682b307a6036a757c0051d5d3aee0218eba9f7f078c90d4fb585620ab4025823b036d3e76109929c9f03139c87f4f478992135448c4f299d5e09347a3828281eb020c07a4ea3849a3a8a771c1e317e93a8e1258bdc9d070abc15689499292253418d8968809b02041b6804d1839392610e929c9c8f08e46d2c1f11b49390e12f84e721f503d602e80f49bff035417780da9bfb08748124d678b2a2cfa322c5b30c89354e2a18d5298ab08d492a4201840245cc259c4b30375314e10e808e974b359c3414159a3961c3a081c5dd255902960528ea3070e040c02e808302b202940f88045213a07d696182392489056607a8ba4814b056405285750ad20e1c74a91d1095505660528103820630aa052c10300ba020c0528c2901eb0db40238c1c814b42ac021805d02b2487c05281ed03ea40ac07a4bff807645125fbc48709e2)))) (q (q (ReplayFast.packedGroup 6 0x33c21d897f035605cc0b689d3019e105412e8a2b1626042419091c11b4509760d5841505de02440d482d306d2185c0b689d3019e162430284cd04ba0c8470181e701fe32b212ec0cf105620a412e8b108bcf0c842f346059446293419e81090642171430285e6835716540b98179019e06ac47543619e82100c23041a982f206a20d5c6dd11cd06a606380cf035606a41b088869173380c10a8e3c910f239c786914e8dbb0fac47745a38c5e187450f4447897a2cda0d5c17903550efe1ce8434857b0af405d80cb055a479494783970732466c1df4443824627849684413824a340215fcc8918d2049465641ed9c0604ac0948ce28357274c4ec888703520b5c1a28361057e3c3409191c1019e06ac36e8463233607b42098443088e17247894447930a11161f589ae8887110c190894f07d6255a221c4151c82368c317810912ad07b67868951132e266c23084051e26266419081ec8357048c8e081ab026e0e7a0d5c1b5035615bc2be85f7088625444bf88fb1332042420b83211b45110e209844713620fac4c3441391ee0cfe1f588fe836b06d419f8903088623e21cfcd2b1c750afe09180cf05de0ab421d859b23760afc0c485a2857f033c05580ff057e3da219fc445088e264215fc123019e0e7c1ce806723c906a61778091204203fc4e9816d02e647040bc85a90b5e0da44ec80cf067e06a42098ee5087617bc5d782431bbe170a0d4c569057e49c42d485af11722fa45c28be1042228940d481e714cd22e69388125025222e420985af1dca10ec2f78bbf1756090c1158a2491732eec7728c46867f49c42d485af067d221e4ec809113a6033c177834313ae499c810817902da05cc2d785a924e247041338887067e104e09b8412910f10ec877865f0a6d21a610e8fac8f570d0c0eb9020867f1eac4e8833f06062fa23fcc0a507111eee3118a208f63284c50a8619142d1eae4f889f707d627ca39bc7a90f5a0f843d54653830e06ea209c4130bb22f8c61245d9825604945f3441385b60b5c5dc8ba302522eba1cfc39708690cbe1d3825989ba461211bc8e311ca0c7c47842018402256418e893484030cbc1908924836b266c4c4844b11f502b60568e371c7902b62f085df1cad02462ca89a50ac2033c4d280ad018e05e40da836707760964100809105de274c4438299073e0ab411b85f90b66104c720835f0bb2408426685af13950eee21d8f1707fe10d219fc46313a238ea11bc16d238208dc14c82db05a63bec00f80250e4a26d41c4855d093e16cc2fc8e41067e0e8420985d9099a272c1dd8f408bb317641f58ac5065e2d3a2eccb5906422c52209c9dd07d6284426689de867f13c42be85cf1c8a454420984cd067e27741f58a10867f34ac512832f0f750806063829913a6033c2d6835f01fe4084940825d073a10d42d98e4111721cdc3fc8837063a1ec20dac179018e274c44389a5053209641cf80cf0ca617fc0da85d90c2e197c19f41b58122033c0bc80ad090a254c2cf80bb018e06d44d2829904b2274c100465382f20244056859f018e02ec0da89d3134a0a6412c839f019e194c242895304030d9c434909306da08042ac84a890d30e741c084350b663c54720873710d1254e0ed84bc8ca725ec32985d992a6264c2ec89db099a280a4c9cb0f099a292a4a9ca31099a2afa2ecc31d20310efe1df85d90b0d02b64e98091134a0a6412c839f015a033c06580c70376061c4ec89a302f2264c4a9862313c60fac50349e385320d9c720831d125d27662d58347204126964438091073e0a7c05681b321120962443c259073e0a4c4eb888709aa13344d248879e8e246a12cc39f110e0a4c4eb8259141d275e1a185ad03b2408212cc88705260e7c17782ad04b224744d484cb134d09662d682591d09221e4e98957110e24cc1018940936b10ec32f85c91e2d221e1cf80ad01220bbc15681b305321dd44538a0f0b5a097425e84bf09da4b121cfc091035e0a6c05682ef055a0d7c7459228815b024406782ef055a12441cf829b03e20d7c74580ad14c20e223e7c491147e28da383c21f1a15168e7d78434873f02441af8491019e29849538299073d104e20989d913ca0c7c4eb441388c634ac512832f063a293a1cfc0cb01fe06ec0c390210b5a0e2459b409185de0ab490682bf235215a4048801f00520e7c2098a0f05260d7c0ee8f5c88270a6c953439f81220bbc9068775073e0afc2b6856f23520ab4209829b051e3a2c8638e0a8827033c0bc87cf09a6225443d83df1e82221a048c2ef057e15a4048835f204107b630c8e40815b1c1c4b9409185de0afc2b68569018e02ec06591bd235248344e982ad05a607b4964825d141e0a6404880ad0e4a01942d189b5082628d24dace09143227a22d1c561141d104e507829901ee104c4da40ad8196031c177920d235202ec15680cf13a646f415f85690ada07b4964825d141e0a6404882d30ad627d42d180ad0827278c26284d30825278e57089eb06422aba056c29301ee05b489080ad136b26d42b08e3c936b12546778c910e5235222d1ca191c12156407b817925260d9c720860f13c6168c53d84d3098e2dca2d1ce410b4616cc4da861d151d168e26381930b4637724f1c5b31436131c4f149f993e627dc31189f89433286418f832f13b2134c4fb4a1994320c744f284d31439) (q (ReplayFast.packedGroup 6 0x67e27982cf059a09b40cf866509221ddc4158bc08eef01048419245070e0e04064807c833f13cc2c18571095630040f184951485012e3ac8073059e0b341b0826d0afe15c4161804b0eee2f645c0855f03ce183c7968bdf033e292435f8a450752188c520477780e60b3c166836104da1ddc0f3819f120d1dde0258759059e0b341b0826d0afe15c41618b99172a09442af860f1e5a2e743b5c6bf075224f44a086231289012e03983610a82012c3b587ab17321ddc5bf84dd09f21c3c38c8e970d123ac4000808a8f57079c02b873517823a8c603476b97ba2e043b58ba11daa3a3c754404b86c213cc03982cf059a09b42c1857105a21eac02584a9009b019c02647ab86c2150428c8bd30f5612546008dd70e691eae1b084f30ae2160c25585191d46290a3acc3610af117ee2bf8571055e0ab45738aeb06360c6457985fb13dd067e7518c1704aa2f22039c3610af20b3c166826d0ae201cc2af835d033e303475186bf95ee2a5457c850d098a2bd20cfc2c300e6157c2b8835d06c20b3c0fc81ff008a077c2a083a9181a0b0c16683690afe183c167826d1d46067c62c8c2706ae3e5a0cfcc4317a621041d3841280e70d8416182cf03fe07e402282cd04da160c2b8858505a20acc35f83a9070e01cc25485bd1e8248b48da819f181a3a8c408880907ca201a35fc36105860b3c0fc82cd04da1afc60681ad06c23a8c49146bf8a820d840ef82c3059e07fc6068e950eb230a461d92950e322f4c35f91468eb33a5416782cd05860b446578c31092625c239ac251074e4622332c0452491162615682b31d750a061b08541059e0b34126918b04ce28bc5248ecb0a1e1adc523861f0501110e5a4899d125e268414b84cd0d41104e3ac918900aa30721b0c1370a8215742ab855b08860d847108ba9182a104c04586830dca1a1c38b8d1109be3024222c4f909223a52209cc15058615c4796857f007a30241c3867d0b6611121b0c4430ab6155c2ae85890a8230ec2c1857106c2077c28f84ab1d2a104c0f18ba68827078c3938bf086c315fc2b882cd05860ab4159804301fe034c09181390be60da42098665178a0d845d64665849645aa28fc045248a0e1c8bc44438aae15742c4854108861cd45de851f0cca2f6239ac2c3059e07fc39a87ab16fe2e04415cea70e1e1c6474b8ecb0d123a6c8af47ab8f562e847c290bf0d0d1eae0f3824b1d4e48d414147358ed61cd43bbc491092a124c5c3860517191dae248849509262f1c3028bce8e6b124424a84930e6a18143328bb08e6b2e9c332c24b180d110e16182cf0aba07fc2ab8541182a2ea42218ed50d0e1a0c38b86e51d92302426f910d09f22fbc248860580a649222c4c541059e0b0c15882ad0b1215742ab8c151752137c8868bef0c0a110c0ff80351dd6022c604868700a61c5c7c381bc8c0b30542c1857101ea48c42549247181116262ab8271059e0b0c30285890e6a07fc92286648e6b160c1678589097a18142b884a90586156c796808300ba30743bd86dd8eee13143c145898ae2160c30284a9187609c42c4804504822d244974589802a0b0c167827103fe15c42c186050952156c7968edd0a5e1a840f3858916fd1a8648e8919098a245a302c2c304e20b3c07a81ff0c0a014c332460581ea30ec35084df0c091a8616182cf04e207fc15882ad037a199628c82411209181616782c304e203d40ff85710ab63cb407a84910a820ab4159860516fe2e7427c87190d12023409180db06fa45ba302c58505a2079c48e890f07520df47a089ca8bcf4a8c2d985db140916265ca84df0a823b1c5c6451f8aae2e5228cc1e703c62e1a025c04b249111162f98c110bba2d0a221c55d171110564a5830f12b1104e5ef8bcb06c30d5c741433f932e266430c899a867b018403d42ef842a088467e42bd870e12ba0e1c03d03860dea13bc053070107b61a3861083af174475a41cf8b5a283a0dac62f0c3a2b8a0d4c2db1b8104b663081e519d9032e23784691a6902ee1cc8518812306a40bc8091019e072c0e780cb017616540968033035746643c083eb0ed504b601592dc81230bbc04881a905a605cc0b6817906d2274c06781ab025a46ec32680cb017647040eb8e0303da06d46cc8129024a388c7728d0283db380c8e08eed1e4a07b4209841483af0b4c0b68173030e0da432f865b0c9a05e40eb81b504ee0d842314277867e47040748e3b063a04dc1cf91a30b8506d621e80e90369075e16982db03ae17948cc85cb0eda09761f58782825b06ac177809103520b4c0b9816d02f20da44e980cf087604b48d486510cca470412e833d057a110c13b42bd830e0b4c16d81d70bca0af213bc33f0642368c08488f511e609dc47e433f9216255413b8938867b02440d4818702e605e4067843b05b6274c701814106420af43d581db0a7a110c4ad89551272147c713425d8122274c0b6817302f2033c21d81ab12b20974968833c84bb0bbc04881a905a604b48d4818706d2199412e891e867b1054084890084bb02ec06581a905b61e1c3c289ab006609dc3d58942825b097409689d312ae05e44e983eb12a104b612e82ef012206a4169817903560da430b816d088a105c2c583210bce1cd4350812c860b0cf4182412d825a042419f88fa888b05e44cc844504b910568e08d9684bb033c4c2817302f2) (ReplayFast.packedGroup 6 0x3f0c61c40818b060b3c25e8571058616f4025805303fa0204129418f826e2eca040c387059e0b0c029837f03fa02020a1c4c90efd045e02583ae8103012c2c18571059e0b0c2de84bd141d012e02581170426020460641178286063c0cf80810096083416782c3042a2ea408b8bee833f0204025820d059e0b0c5fe8bbd022f045c8b681fe831f050c0c78081175202545f7418f82862ecc16185710abe3cb416685570102012c10682cf04ce45b40ff80951802300c28c824d0b6629120a1c0810096083c10b8c04810304dc2b0804b01022ef410e8e3c810304dc02582210101045e2c1857105620ab40db81b900a612a2040c21f1759013601c8e870d1a1a3c0a1875f033e0de2025c04d0096158461d404d826e012c0268117014a150415682b317662e3c01a90871852308488d9143186d013608b804b06c2160c2bf8571059a0b0c02685610ac615e43078f2d010236948b684ab1d2a09b46218b4915ae2b6c56c85230c4a2a641498ab48103012c2b08c3b022e020412a8bd28103045c26e804b052e0a64146804d06c215e42bf85630ac215042b882ad031e011433281f50bea12441c3838109f21c3c7658c431842177c10480810bf5063e2c1857109563a545a482c30ae23cb45218aff099a2bf2040c30f15d101ce3998ed4809b013408b804b06c215fc2b882cd05860abc15685610ac6183c7968073031e014c13b81b5092202041408b81173a104c1468299171617d42ef825515e62ba41878aec8827045c209804a81030b0c2b88f2d059a15fc1b0860f0af2045c0258ba1178a0204209d2c305220a6c12a8a931542189454e4081822e0e9c5e282cd0afe0d84307804b0a8215c414682970bea2eb412a85df01022c142668a468503012c039818f036a124408b827709ba150486f427780e6063c029804b058615c42b18f2d0ac2315c1b682cf05a2019c3a38c1c831f012c2b0804d031e09b6727809b1779063e026811709ba15040c78eeb176240c45e7418f809615840268b8d01362dfa039c04b0ac20134039818f1c9e0a045fe8bd9208e2ef20c7c04b05860d842bc85710ac63cb42b085830956110c039c04b0ac2158c166857f06c2183c028836d0ae2160c25582cf059a0b441c18f8307523cf40338b4d08ba3074042877502ca1ee4627849517f5013616782d1009a012c1b085830afe15c416782cd058615e40c78b8d0ac2158c38d84a9185a183c7968c3303fa2fc452e8b3703ca0a641d48072831f012c2c1857104ee063c2578561059e0b0c13b818f03fa00fc2b8826d1e5a0b342bf83610c1e15e408b804b092e2cdc51a92b907520a641408c570bea079420942778096158413b871b17f90a062b08b9484ef045c025854109ba3bac38d8b8684db158c02541b580a6181414b922c822f012c1b085410afe15c416682c30ac2158c3078f2d18b2045c0da826d04ee01148d281f484ef0b3416882cf058632bc2c185710956300474a84950bce30c2136c3610096045c05285610b0615c414b81f122da12ac5e08e95013630c20dac11700960b0c2b882cd05a20b3c1b08561195e160c1d481b5052e07c42558abd180106d61b0804b0ac2158c1d48117058615c479685790b062cdc28f84aa822f0d84025856318b20b0c2b88f2d059a15fc30782d1059e158465785790a82160c15882ad1732045c1d481b5166e12ac254871b06da014c5e081b7070200d414c8dcd184e13c426f884d0bbe0e8460d84210256312a0dac361009615842b1811707522e64166857f05a20b3c1618caf0a820abc156829b052e07f426f8eeb186209dc6e68aa3184d045e1b08b9900960b0c16682d1059e1584657854105620ab408b829703fa1c6c26f8bc11dd630c402981bf0922437a08bc3610096158c62c82cd05a20b3c1618561195e150415682b3022e0794600871b178200d48438c31184e137c2ef8c1b0256409208bc3610096158c62c82c30ae23cb4166857f0c1e158408b8299146628f43118a38822f3164166857f0c1e15c4039c5f50825012e166836100960b3c13682cd06c2012c16782810586045c2af85711e5a0d842bc8c0d059e07fc0398519088a06d43504445981a045c16182cf03fe01cc28c855f0ae23cb4222850d146111162c182cf088d06d616182cf022e07fc1d485710abe3cb4166857f06c2183c286850b146628ec0da8c4280e701cc924441394a229ec30f86310c6a2d8208bcc3b06c2012c6068117059a0b3c1338f771dba00542a08bb3171e0b3c16682671f0a1a1c38b86bd1d4e1244209824d187d104e15882ad12460a0c92c8240822f012c04183610b0615fc16782cd04ce13c476e867b002a3b5c02582cd06c20b3c13380ab1dba005404981170afe16140ad840c8503099c7bb426d802a403a0cfc4c721a5012e0258c0c810313742928b0316021c7430c86c880e71434961404b859e0b341b0826d0afe15c416182d10eb23a8c040804b195e157c3078f2d0ed63162025c08106c21d640258bd31d460b3c166826d0ae20b0c0398c3b1766157c79686bf253a0e1c6144073810201cc16683610afe30ec2af8fb50c1e310c5fa8ee3050102062a0836100e6012c5e98ea3059e0b3413684f3033e0e9c22280810082104c7719245070e24ea222c5410eee4a5461484dd08891dde3878719215a1a24000808b1765))) (q (q (ReplayFast.packedGroup 6 0x18944258203101a0a3c2ac47f386e212e41b689570a2216444f982950fae22dc4568559899a1f62188c3110732156496544b587323ab479685910a250c461cc855922760db44ee84b50a723eec29b87390fe6132c26484c3114e1f7441a828b1e5e21343fb8311109d1fce2ac89dd096a0e6429b87391f7614e489d836d116e20cc26284cd114a1f641458f2f109a1fcc425831194260c4460f49dd8732156489d815506e20db44ee88ad03a212f43e782cf03b2285c45249dd84e2045c1cc8559227605541b8836d13ba074425e87cf03b228544538a17942626944f9920b226607b24eec3990ab244ec29b89dd109a284c80b4a1582aa18b426a87d50fbe284e1cc8371005640f42e38f1c94230db46154a05940a22c2505c7f70fe213343e34a078f9618c43ee4a05915e18c44234a039076219c318886c842f085c67849f393e622f445b86311095208640b862b10411ff63fe87f30c421fda4fac9f50c5218e446649f793ee18a431988d293ef230430f88bc93eb215c310884e93e727cc429862d109d27ce31c8633118d27c631c889693df05543c1862d0f0d27ae912841c93d3049c6cf49e5968e171c8b1410b8606042a4f0c36f0f060fc41f2874522a21dba4ebc4cd0f051f5e1b8836d13c21f5c26884d51146275c45749e394da4a6a3dac0350f6927861b8836d0992132c26187dd13ae1f524efc4cb0fb927762a083990a7222bc14589db89aa1f5a4ebc59112ad272e0f385fa82ab055423e89db139639bc1e1876c8d63137424986b093a70e247b349cb826e34a41e089d71396276a0aac15506da47a24e5ce411396274a4edc36d1ca5275e1b681231ca6274e720803d06ee1bac3448c5282ab04dc0aa49d1803a00948c641559a520db40aa8e52930f0f0c1bf415593a205540ba8477003a009403b8edf06de0f5c3a2878307d21dba0aac03d13a2048c00e836f004a03fc03b8edf13a6029c87380a502aa261c04786830dca3f441e08b3e93a70ec401e8031003a009401791c3130e023c34186e51fa2097612e919893a339043a489cb825639bc0178397024a04ac4e889d3023e485c1b685bb08fa173421a83c10b323d6c2fa8c351d72272a4e9c399072e0dc41b6802b1b622fb46e18beb007a16ec23e843507820f3c7e88f9f01361bac6e492911c4127460958125072e0db40158025223e36c45f68dc317d616ec88585eb210e37224e5d1411c411e9e3d388250642214a4e1c21b247106c60d181b1006526d62b78a0a934f11cc7dc460589ce18124d2c23923f1268e06b927d01a526762af91be9327015c5a8499184264072235c3f508d645724c5c3f722b526160ec8edb0a6d25fe4bf898515aa188456849899c2a092c6b949879c8208a471049858c4e18dc571497f95ba2b7c3118ace92e30b4c25e8f1e92b746a406c49598b2a1f6c06c4957895e08e42544955874a0fd47e649538a8e08b439a825100023b4a323c5c70b1e191c2fa49518b2212a24a7cefd07da0fc45634815902a18c4408494b9f2200b4920494584423e4c7d94943a2ae1bc249dc37d0b3a108449cc3b907a524661a283430155037e06f83390ce91f4621887d092170bcc14a8368886f0fec21b469d8d3a46ca483d285220924161758368812303e404841d98a6e076429d4903894a1452480c03b045e022a47fc48b097a0dc401948fd845a092c85e84df000a00041038e910e5923ee7bb81cd209d20ae0238380901320ac40448f98786457247bc225242923d624b81e30b66146628c837a91e7124c92647419faa3bd41c2874091e30ffc2e4843891df3b648ed8f8291d712fc78481db1db9239e2548a0e91cb3ebc85c48dd8b6611b48ba488796c22d8c3188b20909b156488148419546380a415c82b1572186455b482b8c4a187c570480995ca2aec3188ae2900f0bac17981bc8f73137c10d84f88f5716641e9477987ea1774842477783c200dc2fd476b8b923cea3acc2d3058a07fa3a3c4df042a1b1a399c3f5074643b2364c4e70aae4b2a347c3f5256912ae26e84aa8b8b08b4754870f0e323a5c3448eb10002457a026ce870d221c84347803500ae139412a83a7009a3fe429243058b8a0c1235fc6bf143e18ac50946bf8c4a18ec50b447b8ab611ea356c54b03ce461a33dc5572579199602b8ba48c9b092c7aa449b878a126a302c5570a7517ee02b90d30d163ac22f3c3f520161774235858da1d61c522c1c4df043e2a322bcc2331da9147e1e58f748a33417437444ab8a864432223c4a516ea408a222c5611c863ae2221c36b211d104e1098eaf20990dfe01e812707ee448a1b0c5e322b50ade15383391d4a163419282b6860f164c17e42bd8c9a0da208ac115060d0abe07989c28503196c1b44277a58e3c9c28b426d84224442104c39308d244d20fec42b07a5045e040811700964af20cfc25504321ab208bc18f181a020461480a50096160c2b882cf0586045c04d85bd097a391c15e8bf5092e48a2040c04b238a067c16782d10096019c2c184bd0ae20b0c2de836d010230743be877909921e020fac057043240d475f419f981a012c2c1857f059e0b340cf825f1da212f429e8f530c2106d64d388dd1315067e60681b500960ec48fb8481187e310c2a4819e836b012c1d8848108ee30ec61f8543033f15fc16686110ae20b0c2de804b1886) (ReplayFast.packedGroup 6 0x1f8209dc7d70e9204f405d815506da12c43ef819713e6393c3ee88c7103a13d42ef87f71bb2065409d85588fbb065c0aa87f30c621e1a0cbc7df0fe61f5c3a48155085e065c18789f111250c3e31e863b116d065e0aa87f30fbe1d243eb842f086212c405d87f10c7620741878195032e1f743fb813b852e04ec123430f8fc20db46ec830f106a43c474447f190ea225c1f783e10f32466c44147e18fc2228431288968fc318ec31588cc8fbb1f4c31d87dc8fbf1fcc3eb8749017605543ef842f0b1e1fc4323835d0fa618ac3f047f18fbe163c3a487d7085e12c43f980bb02aa1fc42bf85f48fe3163c2d4836d1eb6191c2e68821032a3764187882f0c5620e23efc4b10fe2207c43687fd1dbe1f7a3fec7d701760db40ca8de702aa0e5c2a791db117a0ea421947f189621fcc05d815506da18d43f888111c9e177c40c87fd102d20661d487688ffb0db43fe48118c660db440d83250ffb06546ec47f18fe6055431987f10fe6055431a8edf0fa60ea43e644b18fe61f5c3a480bb02aa1ff41b8836d085e12c49458805911a18ec45344b189622234315864711551ff63f981550ffa22a43198635114a22341d4885c8ffb0db405d84ac8fe704f43b247d7827a02ec3eb87f30bf2214a3fdc9f3109e18bc42183a910751fce0aa80bb06da02b23ebc36d02aa02ec05687d68447088c0aa47f19dbe1f62208c36f08211f5e05d85f90fae1b760aa86dd113a055409e89f30fdf0ea450147d78f6629b41b6836f0fae1f9e2c983d28faf0074017895a89630dc41b684b08f6702ec1b8836d12a200c400e91aa8963164425847af82aa0e5c00e802f0f6610e431887af060e45123e4c3e311091a6617786991c2519466e680da86870d0c863453f8b32036a297c5c71e2d145622c86c4827b0db43eb813d003a0a6476680bb0e0e1d520c8c3710f9104f605d87d70aca1454298926705ee04f40c883710f9e12f41b682430e0e282a09ec155003a024c09e81770bf214ba28ac3710f9e12f43eb80bb0aca06441cc853f0ca214543bd419186e207440c8829b0ac91f5e05d837106da00743eb877f0fce074414a8edf1d9a1c1c3fb84c90fe11f9e0aa80bb06da1dfc1d887d70a9e1524731836d003a00940bc8077256d1f5e05d836d1c2e1dfa383cd1b04421c1a297c52f0fae228430c889c8faf188c31788d28a5f231c466861d112d13061b8852f09811f560848d9e8f971f2c469862b11391f2e31a861f11411b7631a863b118d064e0c988c70c762272265d1db14da036225ad0e91b2507f62cc81fc88ab233430f88c684d70d4c135432382aa064c318861f1a0a2332147c98904aa09346aa4273a3fa0a3a111c6310f0506de3178842832718c431a8896817706dc1b880bb06461154265850f0a16064c36e822309a606ee42f81d10f99064e1b8836d0062007445788a70fee12e40e8852f0fba06ec408819304e6373a111c3230996142c287804b017606dc1cc83710062007401586dd09a612d42d585c7207a3c4c0df82230f9314b425c422386da00743f88ecd044512d60aa87cb0c4a188c3e484b506e212f43e7c2c71dcd1f2e1b888b303a21f823e4c371108e07443e546dd8a1605541b888a3097212f429682c705a622ac1b486251089132e1b880bb0646115426585570971132e0aa88af116218bc42f84b58752223a22ac37108aa12f416385be88ab02ec3bd441188aa0f5a191c39925960db40db81550efe15546048a1101760dc420889f313ea284c25a81d10f9e0c8c42244b5915e133c4514411836e0db40aa877f0aaa152470a84b501760dc420882c705e612f44ed88ae896b0e641b88970882306dc1b440bb82aa06dc05d85550fad02ee0aa80bb082212d42d988b6896b12d436e82f71096132c3e5441181760e6496584108f8f130c26387d8882302ec19184c5098622da191c355036e055419184108dbb0bec25a441186da0dbc45b89f3114e15544fa85111812302c4f243238b660552188c5ab0b8e3d6a13dc84f098a21120c8d0fb14e2460a05dc3110dba3b7c18881b70062007405d850f0322131c26688a71e1a476c0de84c710ee2174454839706da0ea43eb888d0866078c2088de28323007401287d5098a1f344f187dc81770c440db836d0062007405d81bb0f8e06443ea84c50fba3c3475687c905ee065c3e583231bb106461b684c7099a229c7868ead10320bdc0c8884504f6373a3e3c7ef098e1f1a188c50d06220a3c28a4751899a219a111ce011a1633f41118cf0862347f4285850d036e05543a887e706211fb640a88048fcf08443ebc36d1c191d463fd87f70fce18bc1d487ec836f15840db4559940e1f7a28ac9d70ea10c461b68e2e851f0dc41b68031003a44642c884ae84af21742628866842f095c10b8d0a836f09c4188811706e212e41cc81b70a2a144c1478559114a131426388b71e561f622acc4c30fae132479588a6851f0e641388311022e06dc28a851306e212e445688a30fae133c79588ae836f0e640aa83110fe6145c5a38a1106de458c509815506221fcc5a3828f0062007478691fd036d0a3e1cc815506221fcc28b85cd06e212e43fe855913ea230414784c911990a3e310884d106a0a3c1018810918322bc31088b2909b18844ef455982aa0c443f987fd0732145c2e68371097222dc45688c11066)) (q (ReplayFast.packedGroup 6 0x76447f8536849f294c03b407580ea02ee3c391bf01750426225839e80eb1e1c0ef836f0176157c03a83a908ea0f5c0844223864a0ae2084c0bb0cc61e0c05d866306e20db4084885b07c22164779825683af0b2416c81fe80eb02ec03a822303ae09ca111c24f0fb609d43ca82230f2509d613a822307ce21d213ac88307da21c2127c275049e220c1f8888884eb1e643ce83e50f2909ce1cb836f07ae03c67a080f108c101d603a83ac849f0fa41f3889684470f8c1ef87988407167c25741d78c9e073e018801d004a00bc4f0919880eb01d494041c99a16178c68b41c78b123f6a0e2c0a511f506fe108927a83770d1c15e41b785e20a020cec5a9039d065e2d581d6832b0ca4196412f86aa04ba0c9c03d06f106461c3882a82df0d1c93540bb8bb602ea0a5c10124f104f60328f6e825f2c94591411f8b52199a08dc03f0339038e803839081c3391c7cc40df8f0e02ee0aa80bb01be00c400e8025005e1e0c317919881bf1da41d480df02aa18b43bf40df817627bc45b40bb8eae037c05d811f1075037e0aa87fb0177055405d861f0f0d02ee0aa83550176280c05d815503260d541d489f2817702ec08f886c8177055431a822301be02ec3e5813d137e15ac1ae811a8177037c05d822301c604bc0a583a9098221bc20889bf0ad617042e982fd06ba1f3442c885d0f22216c413885f05ca071c2c580e10b4e0ed415483350905052e09781550c660dc44fb88a50a6a22b476f87c6825f0554319859105fa04bc4fb88790f3610443e440df8446055406f814b1dbe05bc4fb83a910dd05be0aa86330732341408f816f1e1e04bc29c416f90c61f3442e852d098e217a0a5c1550c6a052a06fc22302aa18d406f814b8f9604f476f811b82362234097c12f04e5046e3e98191098e223a071c36d06de164c08d87af07a5037e40c822302aa18cc1b8836f13ee20343de8411066e22142d380e3029622948fe85910fb20bf478282e5038a09d43cd883305520c5406f8f06829705543198edf0fb23c3417281c51036065415b412f8a1a13d208dc36d06de10b43f3410986e206ea05dc1550c620d5400e802f02460cac09789f30326115408d814b20ee03547448835066a04243df835308b2441c05d410986da0dbc084869d081e0f4a0a5c12302aa04bc0c9845502360d544f9832b0c6205bc3df81970672033c8ff881d036e222415382e3057220d42d380e30d821b0c2e986c50cea1a8c36c89bf087a052c1ac824f0fd9065e195887d1d12105c41a833502121a72097c123003a00bc09783071e1a036a097c123003a00bc8a240bb940a065c2d28155032611541aa89f307820cac31880bb06e20dbc20783cf1e0a20d41548335036e033c3ce82e70d3a04243df8323077a14c444487ed01c20724160869f025e080c79c41b78656048c00e802f103a034c17182b90d823ccc18281be832f16940aa845503260d544f9863106da0dbc1e989cf0b4244244df881d11121fb415382e305720cdc0e486c10cea038c3df813b86a6474a08fc9d1250102ee08f80bb0276048c00e802f01b60c1c069413d827a22f431e889c827b18cc31a8892823f3c3405dc7830b2e02ec0aa813d13e61fbc0c940bb832e00bc09d8123072e06dc08f813d017605541b8836d109e0c3c4f988530f4e06443178a05108614543db835308b218442b584a904f50c3e09e8597109d065e09e8155032e213c42b861910a60c3c2ac813d032e0c3c427815510ae1864429853f0276048c00e802f1c650c3e0aa813d032e213c42b8619061e214a0cbc1550b66055422a813d0a7e04ec09180bb003a00bc0cb85f8836f04ec091813d0176055400e802f036e14fc2e6842f08a917360aa813d036e14fc09d812301760074017884f10ae1864429842f8b9a10bc328453f8fc21c7a0dbc13d02aa0dc41b78f050dba14fc0c9884f036e214a29fc13b024602ec00e802f085e14fa36ec13b0246046c7444515904a0db43ea411b872e00bc08f85150235115622a86310c4a234a2cbc597061f02ec217813b027a05542fc8765055a166c188802f02460e5c08f836d003a18943f0883908560354187816f0f89165e09d8123027a055400e802f01b6034c2cc91ff0ab210ac2cb863b0c721f8444985df8b56171c0258f5a8b2f20fc1f288428ab304ec091801d005e036c2cc84b186da0dbc1e9430f86261f520cbc42b01b6055409d813d109e065c21580bb085e048c00e802f061e0352217c59b11310c3e0cb8123072e0db4017811f106a0c4c6cf8109037f05bc3df41978246007401787e1112e16ac2e3830f00963d6c2cc8f30827712c409d87f3027a02ec0aa837106da065c254856b0b2e27cc0c981bf08aa06444df8a05102a10bc2ac81ad0fee080c39c8834885f0ea43a841bf81760db40aa84b1032e0dc425485970fe618c436e4197832e12c409d87f30fae1d2409e815506e200c400e81bd03a206fc318842f140a1314454442f8c760dc40e8842f100a131444741bf832e04ec018801d037e06f425887f30fae1d2405d8155072e177c2178431112e0c3c14b910f0485177e1b8813b003a065c01881bd03a212c445787f3027a05544f981930752095a0cbc7f30962065a27ac37106da2542258c7b3027704ec8d4813b0fe6065e3eb8749017605543c186310f0e0554217859b1e36) (ReplayFast.packedGroup 6 0x192e325812b0252339a1c8c0bf07211956095915a8ca315b42bd85f68c9f0b2c16d81fe8c9734346d081271c7118ee06183908c732b54559861f15a518de31b8e030426343231bc211043a33fa318c1e719fd18b623789868b9b173431686330c7226ba316c9670c5a25a2313cf0d1dbe06e2312c75b0f0918664d489ad0c3226aa2efc6370c4e26c211bc7ad0f520fbc3c64201840208da2e9c0bf00310c8e3b1875304fa1df218ec965064626aa00cc01924790c4e1898327063a2532189c9250626249a23ac4750ba618e431489b08ba726a431289ac8b9b26ac4d4863112c9172e50089ff0c3227f22e4c739235e29520aac9b302aa41bc4b345c782fa28a40c145c190e622541f7879686a70d4c03a45b5807a3cd22d1c7b10b461eec50e44d5882a13522d8c887163e2d7c30f8b1c89ab3904268c9c9136511d64b289670c4225aa018c4750062135426889a0882b252420a8315064a251a1a7c353069e14ea18bce410b620c5c69845b1825604946e14317825233aa0cac5b1154606545858317161916c61aa8b09154502761258057074a434c345809c801f084400745a78bae0c222d0c739235e0c222cfc3532201165e7ae80d68b273fbc7e291608b231a0c3af90d28b1f4124828458ba1d2321a2acc13f0ab1161e15e85128ab3049c1fb86928a7f015c75f448f8086123a246c029091908a611492d88a7308646e882291bb5044e74d808a816b04e407f8045080202c405a90b72482044a29ac12b17fe3b1480245338256049c69d452da41610bc30889848a53125c13a42f785ee07e207dc04501fe47c409885fd02a203ea28dc043258112e602884b886674b5c36983328a2b46b443244f5824e36f2269c14f03a91306058813120c512e67f58f82896302cc058840c895f171c32585f689531d3c3be827f0ec5123e04280b10065120e04290b5054d11d648d8917099e2472232c2bd0bed04b60f3812c88ab0b0c16781ff258510be1698edb1e3d10b66438127057d105e0938c868827084c65244118426380a1ecd067054d0ef65bd8edc876b1afc4fd43a18256049c92a8e3a873f03b44e343999fee33a21cbc3e912ed0e561fb926c872300648a5432b89d60caa1bcc4e5246d0dc606f88fe84c316d42d8826086df0ffc153436da1d231721acc13920d90d0609592d6867336747b043359926125465c432da4ee2cea13cc49304f10cae20282a6815b02b472d4329891e3eba191c61f13590c660768120856f02c485b82b68623033c0de41b1857a103200ec01d03610c3e00e88f0861b00744724307803a241a182c01d0ed503ae00e80ea85fb007496f42af803a0aba17bc01d25910bc600e91e485d7007475e42e5803a488a171c01d1f010b5600e9230859b007482b42c1803a14ca05ec01d01790af600e85c8857300742e542b7803a4262154c01d0a510a9e00e83a0818b00740624033803a00ca140c6810d5e104a13dc0231f2109e61e183748227490c7ff400f84960c0c1fc814520f21a3434a86af0226003c10242738bae0c3212ec38f0729095e2d692a8849f08345414223894a146a0fec12b04f1076e959870083ab04c48e041cf89ca09349378fbc8377400c7e441b7828a0e940938e9882ab187c31289ae828700741a68f810d89042617681af2419037e00e81d503b600ca03ac01d15224a143084031933e134c4d4402f85c6088a015c551051100968618ee9246500763b4801d0752009200ec02b02aa007403a87650efe00bc31c87830b1e0c441618c18805f00ac0aa801d0eca1dfc314878a805700bc015802500ea19740a1402f804a01d432c87828057009403a864b0cba093c3bd4025876200940aa80750cae073a012c01d00561d940128772805701d42c78773003a1d9403a863d0c561dfc2ef878a804b18ec3c1401d83fa037c03a876d004a033c17581bb0e8a00740db83690f0619841f482730edd00760fe8075004a0bac0dd878b01be1db406782570e920074049839706de0b541a290b708ca05f43a683d9085604243b7402580ea037c3b6859904ae1d240fe801d01260e641b8803100560094017875d096210ac8cc825d04f60b5c1668341207a1d84121831911721d5213dc07501be1db42cc81fd02aa0da416182f706221e0c311878a84bb097403a41fd80ea07f412ec65f23bd07f61388075022e09ec2cc83110f1609743b9807506da0dbc0fe827b81be1db212bc07501be0db41b7876d0b3210c41e9424f86e2095c25c40df80ea0dc4018801d06de009401780df02aa093c2d585c7068e0a048cc82a70efe09ec31b85870b1e1e0a153c0750b8e16ac1b8836f0096161c2c789e0850301d412786550ede0d1c06f85c70b560dc41b7827b0b0e163c1f0878284f70b0c08b827106d1093e06f815500ea1e2c13d877f0c42093a13dc0df04ba20643b9425d82aa01d4311824fa3721e0a06fc07500620074012802f0cc2196c12e40bb8a16159203ac0df00ea0074012827b00ee02ec8cd82a70502198c12782a925a61f4c263888c855301d400e802504f601dc14091930ed90a061408782854f02ec06f877b06e2156c25c4281850201d413d8031005e0074012919900ee466c1f2876e850301d400e802504f601ec1d480ba84f74a043b44275807a4282127c591003a00941274257873200740158025005e))))) (q (q (q (ReplayFast.packedGroup 6 0x13040c2819f1939130623e8139008603fc7dc833102fa1ea41aa813f0f8a08641eb89c707821304282ce211c1a3f4437487050a9216cc70d860108da190a10cc47d07f638a436d40998f7e11f409c80ff1f7205f41aa813f1ba209442a58539013100060e38139043214142d5906b000232e22d5c3a7193a329424b86ca8a0b11f409c80ff1f7205f41aa813f095a130612882250a960262256c6b11c390cd68f7874b0cba159210cc4ad038f11f409c8051079a19f47ea8f4f1dea46845a681c7006a272c6e88219181e141210cc4ab1c39071e7a7805108fa3bd45a68139079a43bc8d087631ebe3f5433e851d192a071c23f850b0a221414965860d043225fc5cf41c79e9e3f542488c9f0b8a330a045c47d0272103c13d83a70f8e4b6c0e3808b006a026c8f387bb1c9d022e01a809b23ce379c34088e90115071e0e387c70f92026c19a41c788fa04e4893804301fe071c59484c105ba16ac3cd87988f9311f43e491c322151f266498bf3038d1f1e23e8139079a3f54885920307751f0601a87c08f8b3c348ed80d68f7f323c7ce8c928f7b11f41d947bb8d0215e219accb9066a08cc8e4870f1d963fd23d7d2070dd11ac611986b11c1912b612384ad125624bc6f084931bdd017e0238387037615d402f47ad846a023a358c543007e1ac239acf551a2d1a461c391d08acf31ac28e82770c4e1edc638434d8ace0c665be81951c81089e3bb8cfe83370d3418c400183c6152c113819b00021cd207eccff19e6345407e8d248337078c128854b044e066a118ccf31a2a3494686803f04624ae222fc4811d7110de2388f03060a10da012c547004909ae135845e8bf7347c2fd8cfc850f15247e0427b826e348409b87ad08fa09ec14346638abe198a2fdc3571a150a1e67f8cdf18ce2ed45d981e70eee17ec67980390e82345213dc13908fa3ee407f858906aa05f409f834519fe337c2a580ff00860e9c12890c121ae2ed4348820d0d7a0a1c0ef81e31f363ffc13d8cf28f5b1eb409c847d224e09c43d7910b0ac641943dd838912ee16cc69447bb8ac604e423e83cd1faa1d8c8d0830f0acd1eb623e87ac8f7311b44b7419b8e6a0a0c005819b0d711ede2a48fc28f6709447aa47b196c2225430646cb86d6137476086e90dc21c5c36592ab07e64aba28cc1e3092e1462185c34d0616016a36dc7a908fa0fec8f7874b0b8e1b6c2f5426b84d611723d7cee52216158467f47ad976a071a3d4c55f2215071e09c81c689af125c0f184d706f51e9e151879d9dee19aa3cdc47107f6016c22e81571e7a3d044da9096838f071c7dc4799827203fc0528fb902fa0d7c0b2418d831a00ca3cbcec106ea0f0c67a46a59eae39020cdc6a503351bf637e82788ebb1d7467f479583e245e2355c6ab0f711e4e0c28dea8b17049c2c5469586a2100e23084630806101434a420f8c0222fa0c2c1e3030a083c794479184e21c2c12081e724e9003e6b68e551c62003c6d543a1874238c22c7c1e1044a163a0a5c0a7002a052a3c6c21109ca1dca3c5c8691b951e1e635908719a11e160928c868f0731a48438cca857f0afc093812918c51dfe12d91128ef7125c6c7438b8606087c1c5477387f244a20f4c1e90ca51afe5a086bf13811dbe2d98afa8edb0e342de411d82a604723b5cef70c251bde1a483088d2b3cf4553438f824e0fdc1c745d7991a0fdc2078c6d1c7a3234216838f89ca0874181838f0ded0bf61c682fc801b3a5c12a800d214517560288f7b1bfe1a5406d45a78baa175a241c4a109050c2618485d50b4d120e83384828ed3339c12e8d0c8d4708d4351425d843e09723b2c03b2412412a2f7c3f51f9d175e2eb82a688ff17bc23f8763879a4a4a3b0c045248601da293c6010a4d16362f1858d24751496116852501151d767a68e3d045a34323add0771272035232ec65d22f5149629286868eab3924701469386ae1a4a3a8ca6d1e1a3b7c76c91488e9f16cc24a8b6886b30fec1ac4275892609d2226c3c30b690f561fb83f51b69098646f898d07d20f8c4d487db130105263708e972181051e2268149028e0f5413046638bde198c836471f84a20e9c272821305021cc4346871e8e9b3f4495886e08e931d2471881251b551d2609589e88e8b4b543c447218a86446a292c7210a491ce67178da922aa19fc7a54723a0d637ba012c4dd0049146e16e851a8e3f0004758470181f636da36ec5fb0db31a3400386ee8da704c40be41138426044a361c49518e5066e0f1849503351b0685492ac8d7f0fa459746a38256459c0fe433d9db6432419e4159912205621e7c3a511f90f1e11681e321f10c361e783c7061914962a384dd04a20e9c2e28953098e149234fc4930786493c1ba42238472088a34ec1e515151a56252920c8d27093410982811e91042e10e810a8c1b4b1c30685d1054d073e1fc81ce8d170fd41b581cf8a9a0e8c0e7452789ca149c8c546758c02152427282551fea149e39185268cab178432a466792023b141a0466387360ffc1fe91630a2510e621981770871169e2d38a55010a0a9a330d1db2045177e33085df1352188c4d646619336265c31089948b93497c2e4442d810e10b2313ced90c4d06a616781a885ab0b54838414396e2050a2f5c04b0bd5196e26f894483530b640d4426585b6099232cc4a91c41099616b826504ad) (q (ReplayFast.packedGroup 6 0x16bc2fc815702ba042414e82fd0b8216e44a782211cfd05fe067849f094e3d7c02981ad036606947908299051a03b407b81470b7203140bf80db027e057401087c103ba2e4c7ae40c581f2059c06292710806019c0cb82d3060d051e66787431cfd03b64e380ed01b1033e8748f5f00a629840a3922b03d2063c1af829b0bf206e406780d102fa055c61182df13b217642d18c4c831f066c07b818e8337060c0c085f901a2055c0ae8115032a308a0a3cf21052e0a640a381bd019e03440c14147830e068c0a380f70202063e064817f027e1c343e08b92828f060c0c082ff02ae057408a8415184505164b9897712da25ec1f485230f6904be1b385630a4a0a840d682a2823712041b385630cda0a8207ec3f508d21a8a073c4dd0a8608d4546402580020094073907319fe319c31b86ac81cf009413d80e719fe3494691854709ba0fd423480fd1662255207ec1910782163468640e79a4a42ac874827b004a13741d38cff19ce319c7fd81e707ee1b72012c27b081e009411c90230ac2088c48184eb1d721204806402584f6063c2078053074e03f46918d251a1a0fd423484dd0a86178c01281310162039c24091f30bf234a430085b3118a16aa073c0851a4a09ec68685e3176a348c207851d215e039c2fc8d290c262752073c3670ac619ac07382fd05450096686840f19ce192c01240fd881e11dc899856323e617e46948d2508de4b32065c13102fd00fe1c387948077054c203819a804b05147ef83948003000401d80cb01fa04bc01f871f004900fe097803f1b22046c6f083c31fa21b8474b90c1027e43441a6411b823641ac6f5411b9b22378a01fc27b1a2a0f0c6798d2307ea11a401f836b074e078c2a5849702360dec4a184d70a321b8427084e30b4a12dc29086f3028e113a097ccff1c1a04bc6e887af1fe104be706819f1ba503f6065803b000203f4097402583f609ec1c6839f007e1ddc1e1802518da078c2a58519092e16cc638855f14d6082c53f438d99e20f0c1c6439f8eee31921c6ccf11326317a07ec0fd21d236441a6cde11b1a45646f540fd84f633cc07e91330a82157c68a83c3007e23d4694412f819600ec0008cff1c3204bc899855f1c4211bc8748e0d05ef261c6ca42478f8a0e7c06a412f895a3742065c03b025e032c38f803b025e032c1238dd12066327a123c0cb074e14741c38231044e38846e886751c35089e2af9298819733cc065822718cd032e679827b074e14741c38cff04a208c406584811a5215342938d2281970ecc2af80cb04d224f2118c191239a011c74a838714d203fc7a8900900fa007c03082f71df241ec16282ed137a185496a84811f2a1594123834c825f42ac01d812f04621d94855838d006a272c8748d8b074340bc74e438d8e3e323a118ccf3044e064e8558c66825f000413d812f20663644650412f9ba6325c071c035139500ee000823101c60e84097803b071a067c0c9438d8326158428e8e4d071a117c26c853f113e19e409586811daa0834720853984ee481226cc3a70cea32f21c6c3a7071a19d4729438d81fe0e9c2408367030604c4197cda9071e38ba0c9c193007a0f0c1bb86e1256237b20c9c5610a3a379422f87091bd100ee33e809b00761b6a039c25500e504be197874f0a72158428e849703261ba433987051cd2117c73785490b66180423684d90c7e190c0ef85db06aa0a8c8d8838d0b7e04ba29cc45f0a711d3e2b0851d1bea117c6fd87098a9216cc30089a9222e26b21d0d1f7065e19f404d91f7074244ca36dce4f0e4238ba1d0c03b087a1504727911b046612548e487190d120e8404746cb8ac644ca33ec09b1bc118662ee874f092a46dc5b54539874e395433a8e5a865f0cbc255809b1cad0cbe6fb90871bc50b5e72590871cd5038e1188271022e000407141599986331c1978cc081c70b5c28e80e30cfa0564250853923e6158430c8287206637ca30cccc7192a33043338caa88cb1df430684650c3114e62b0848106ce1e7415185258eda19b2250c4a107a23dea0acc67d02b247cc29282870a7116ae377873f0c7d14968f98525075225dc2d985398b5637ca292c3ad0a7214942d544c18a3a331c660846f0b6618043d84159874e147424083670ac613043ce82a3041a09240398cc3192a330426e84950a86472423481588cdb19b43e1866e8d631df430685f90c3119f68fb84772266158c8f98539232a16ae2558e788a7346546f942d781c60b5a260c48106ce1e7487142d79bd640cc65f40e3870e4744260405f803e0f2402f90cd14d20b5c071840d054d13264d491b7135508c61388117000233cc11884c923ee09ec1d38d2307ea34541b583c3092e13944a144c98462158429c91f719e6147463381e5099247cc6918d290a9216cc3008a890ed62de2264c1e50ac247dc13d851d09020d9c3ce82a3251a0e34691846914ee29d426184c914e629e425085bc8a7315841c392a11f5234a42a49152846309ec11884c10a7233ca197c32f020514e663381e5253e34a42a485b31a4a125438481028a4b16cc23791748983014407f90ab070e433402f907d03760b5c00f846181c62d94153419ba256066c230432f9a121de20e3c035065d02662f1806b89ea01aa045cc9f0a4a330a000c40f04f6022c0e38001206600d44e5804d1b9d00060e380010132) (ReplayFast.packedGroup 6 0x2d611c92db0ac2147422f85391cb5003e04b827b010e000400c8073004a039c07f8097016a003c09980fa801f003c23e813902fa1ea40cb40b581fe045c6058e0f016a11f409c817d0cc6065e3c485c681cf08e42b08e4722ca417c6158fb68117025c13d8087032d01ce09b808b034a3e740d180250116039c0d381a500e6067c2218ca480e7025c6688073013638aa0d3c0e7012e00040458373004a068c20783c3034a39c4234837f0e0106960738d248347067c0738097011609ec7ce8e1c833f039c04b808b013634920cdcc6b2436340a073c08b09ba025c1b58025210e09ec69191cb0dc209e2045c137012e00640458e4e81c738ec9528e608117137404b801901ce009404580e3033e071c0cd419f874e34646328cfd07ea3fec36c89ca83371c7c64e40e381c6022c04b801901ce00940cd8469033e071c65e8ca90682342462a419f8902158c2a18994833713746a98e3a81c7022c2a180970032009468c846907ea103c26e83a70392342c0718d1f0bf218042d9863f0e7e1bbc44d886b075222ea071c3f509ba12041b38563163622448e5870f0df213ec193841c8117039c04b801904f6067c071847d03361ce4045909b23ea3d6487840e3996a038c707408b833e066c04b827b0032039c01287390346022c70741a3816204c4240907e833f066c04b827b0032039c1c492a105ae394c23e87b88337025c13d801901ce00940e38cb681cf04dc04b80191c9e066c0cf80970032009472683f508d238bc0fe86ff0e2e039a0cfc097003234520cdc0970032393c04b801904f6009472680970002006439c80fb200e30ac05a419780323934012c137004900de24a803703ca270a039c03d1395009604b80250e3e01ca062c12b1c0501ce04b802500320314039418f9e4a0f046ef8f38818b025c09b80c4801b0e9c0064107820e0afa0bfc0450ea1042e092810a82e70b4428d415994da1f120abc39b24a503ce2b880f2828f0b1c0d441458922283a097c66909a90456207864a80e701cc08a804d007a43a4641825510d2380a039c12f00e6327401a90e90742364a039d0e923ee05141d3870700e505161d38cb9190a0974654412f87123d9c72540c5804a1c7c0128019018a04bc08a90e922b23652097d0e9074e0cba062c0250032000428e80c5022a386408dc0ff0272269c10c8334822b47dc04d40c59c1a47dc82f801f05ae47dc09c9203086d009600c8001004a09ec06283a7022a486c1b684e506d60fdc37686b3037e318a08ac0c518ca032635682111a150316138827b0a3a09a468a8477008a09443d98d252266157c3a88d2908de1dba012ccff04f60e9c8fb90e90ed2349200cc001004a006406480c520e61c7c64f8035074e095427286370e61031602980c501f2022c23e8ef507fa2d341eb8114818b147408b80f3018a014c1c38e9503223d447a780ff1ec64734010807d0b7a06bc4de80d3090205dc2b28e210bf21732045c0e304a20e9c2a58cc1197e330c04583f50b8a254c00384c71fc5045607c8251074e11f47ea83cd0e8212442d485c50c061ed45cb40f9870e3a5407f807d035a4a0a076c47d181e1d02064d0ab0192038c01640c9a1d23d7c1d38e191b2a0e3c70140c5993e00d41d382591c3900b638f8c9e803300940008271022e0064207929f01e600b411c90230ac2088c48184eb201900b68f9851d018a00fc02980c91ef20e0424891730782473428e87670059032606291f30a3a103c064846f01da0ea42a486b081db1dc4306833f019f0af42f940c9807e03148f980ed01920ea406785431cf1033e067813111da04ac72040c9818a00fc8f980ed0762150406440f38ad215bc2b586488193032420780cf026217e4857830904023902076c51d00a6331c2d980ed0a2a3de41c0849122e60f048e6802d8c1a00b2076c51d198e152420784c107521ac2062c03f08ee47dc89990e90a82158c8f983a7018a4654067c035074e103c18b8e410112446c33f8fe11b9103261d3820d00e503168748cc708de03142d98ad10442175a062c46f081e3c8496685d6805b00b40ac40bfa3b63b64530402d874e051200cc0530a3a006401680ed14c20e0481184a7019247cc0628e6f017e033c1eb88c301d20f742be80d901e617cc0d386250065031653084a7018903b628e802d079a0f44076837d0192497473740ed8a3a0f348e683d11ef248ac2de811b01da02fe1d4851d017d03b675c80cf8b860884735402d8a3a00fc029820d047200b45308381094e06cc0628cbf019217e4737872901ee47cc06b80ed075205dc2e640c9890204ba062c47d0272442c09783ba805b00fc02983cd07a232fc016859523b6294c2de848106ce1d140c0402d879a00b41be92a122de39ba016c3d1079a08e41d3851d1ef24a7c2fc802d075202fe737854908c900b60168299052a00c2016c02d01ee032494b87c0805b060c0c080d1022a33ec26a4019807e014c1d3851d08ee47dc899917d1ebe158c8f980cf22e60df40bf8cbf005a0d7c14d80bf012205cc00c80da817f47cc0298247138e03b405f8169034e031407981ab055d03162d78f41233a100a016d1f3019e127c2538f5f00a6055c07b802d028e1f0494b8f5f233e0312016c0f900a600b40d381a1030e036c14e816704de49c434a4157848e271c0c080ed017e))) (q (q (ReplayFast.packedGroup 6 0x32d41288e0e841306641c487bc83d304e4136408b811632f20ccc09f1c9e02244288477013e06647258e53034711bc1084199815a02244288f650346007c4d38f9b05e60da2056c1d50111022e237808a8113027c72780ad026a027c044819904a23832044c0ad013e07a472580ff043638442a8824f1cc2022423785dd0411093e240855b132a237c1f883ed07ce26a44c084571319086e7a98e530bba11a404482098b66463c1d4820883d311f47b3910b1ea604e407f804301d205640bf8e610b66465c4c7417f91ba394a056c09f1c9e04d404f91a70aba05fc05681e882ff469c2ae821b1ea6022672985b30a9e1774143817f1db202246f0421ba34e392a0ccc21b1939022e2ee85b3011502b62408467015a32e472e8e571cca00d41fa86551c7902b62ae848108ce093c2d9854f0332177405642958bba153c2d982878bf22dda127ce5b1cc20fd43518e4084370f3c65b42118bba16cc104c999236e265a0ccc4810991063e125821a826b345404fc09f04221b5c09a809f0422025c04d91dd21d2366c0c791591c4904d604f8211050e08240cc81350e76093a09ac1991ce204d434686810e763b5209acfcb0d6a04fc09a8db683330664109824e841300e4338822d22be3ce490a867f07823a5c1048ded1bd63f2c23e90f11b19082601c915f0d061d7c86981df045a3ce4394867f1d2e03dc7468491078248541048e69009e3f2c4e28db2850f025c04d91dd1c3909ee33c81e721a5066623e804f027206643758fd1078210d41fe82130e5203dc06a80d7015e359a104c47d009e453409c83310b2a082406a42119a4a027c3328cff03aa027c6928cff234e34841e18fef0dce3b0c7a980a0841302bc59f42058bc6380a064c2090d1d027e04f80c9040a025c04d87231c39081684380c9819234920f8c5dd1ed5068e88583fb05521e6a064c64d0192068c67b87970dd21b8438b821103ab157489940c9834633dc3cb86e1019234820d1d1a719fd027e0d181f104f600f404b809b013e32946688213209a1a0c3728fd1242a0f047928cca813f0e9401e809701363294109824b209a1a1c33f86b31d2e1cb483c809f0016323409f82050602075213dd087034509be5048f3884db4a243a541f183e2068a127d2151cd507c684381f1012e026c07d8ddf154a0ad42da41f1a34e07c20d1cd250346193467f41f181fe11f409c8f530486252c2e341a38346137c8d387830aba0dac13c86e10d1e44cc3c341a384e2045c2ae81f120be03fc467826d00423edc7a981a284230dac68084df09261a3c108824f1a0509b62d685690aea16a447342598bee2df212ad1751685094601a8f8503ce1642100c5b30bba0802127c8511c41086e14186b90d6e1aec3578e970ebe3a6c8694219892e093a108c5dd0a9e13da100c54f16ed02760f3809c83d30e241d541e38bca43520eec23d220506c60d882a6839326142179100838f155c27389a50a5a144a0d7c001198906ae0008e1e8353000473641a7870e235a0d2c5510aaa33620d1c043248a1c9415d84cb05fd066e110822b18c503a61eb80e90661065e35c828282932ecc5da8fe6828b125410d8a8281930dac69183a50bdd028669187791a51022e2a78b5b236e2d72044c54f0c3101ce5bb88b5019d01360008d26805b000472840258a9e3f0200cc5791f4614fa007cb2d212a077c24884b3092205142ca81b8801b08e42234001801e013400680730786000490d80c51e6d0006026800d005a01cc026800f004a11a404b800d010e000400c840f01f61c7c17b4025809a1c7c00680251c3501ce026871f001a025c0268087032d003604b804d010e00040078073074e08e404580570ac200347f786e10dd63a5c03f89cd2196381a006c073001e025c026808700320004045845f006a00942b082390c4e028428e827701920224006867e819304ac3db8e40816b404480240a1850e3982045c073012e013404380010472006400780250a3a1584045845f0c4e09dc05083c30e9a0a1c66a40a1997a1edc65b404d801e01cc04b80a1016a013404a80190292066c90d80c88337110c67e4149812e01cc0268095003202d403480a1001e00940cd8d18816b02840078073004a0e9c04b804d012a006405a8c6518d631841b583c307ea11a4272873321621bb43598c63064209b205ac04d00e6025404b8019001e103c01280fb1a4613941d38d1506d60f0c08a90b08143003c0398025012e147405a80570ac2013438d82390032117c313827702920dac7f786e10dca3a5c95883a709ca095437880a107e60fdc09f8398829334643db8d1e816b01cc01280970a3a1584026871b0472022c22f8566809b025c09b8000801f025c13d800f1f3a025c13d800f0eaa02d404b827b001e021c0008073004a052402692db0ac208e428e845f0c4e09dc3db8cce833f1334487414980e6025c13d80b5001e009496d804d199102d604b827b001e021c00080730a3a039c05a8f9d1c31039e04b808a816b02d4039809704f6021c0008025008a003c00c847d01fe04e47dc817d0f520d5409f824707823f440a48504816b01cc04b827b010e000428e808b847215840f89165053e0d7c82f806104dd003e0128073012e09ec04380190002003c04580b5010e039c01a89cb012e065e00c8e0c81cf025c04380191965) (ReplayFast.packedGroup 6 0x39a02fc137009900c609b8019000239dc026803100be094406a4031812200c40268035003211dc89985630076000404e8db9011639ea04ec0db1ebe0222018c0190122036c23b91330ac60134018800119b616cc7af91f3199a027411a8cb08123013400c8001012239cc04483f508d21a8c00080191c7d024606d804d00be00d423e910b0ec615042ed80ea80bf0244018c019000239dc06d801921560004739805f0002006406d90ab1d2a0e1c0c883c1239a03e409682210b3a08c47b180ff0b7a01f480489bd0212119c24090130aca048c01883f5083504b62488d331a26341c69780ff0456179c03e8d371df212044de405f81b603e41388117070e42ac0c88e95007e017c7a840f99e9e036e09b80da81930dac06440db81b600b600c802c81b700640008e77210e013206ac0190355024600c81ae811300640d4404d80320132018c019000225d471385531d01006609b801901f2006484f801909ce155c0448477090200c404881c90eea1df42678780813f155c273812c812311f424082bd201a120423b855709ce07247bd40898032427c00c8e9f013e04d400c848108ee139c01885570a26440c1c3837d130a10bc7d086110afa0f5c04881770111024600b80270e6e050406d80d5012212a204fc135004e006424080310aae139c28984a522060834279869123ae027c1be83090baa05dc424813b1a52331c39483ef0f0104ee43d882910fe0ba441e41358032139c2ab84770902144c096c985085e01d2018c137003200c407cd09f0aae139c24092ca815b40e43628604806300642ab9133003200c484f406b9de20c42018c0190aae139c23e8481015a04c40ba806b1d66144c64c92110362009c00b80d9111600c2035c019090211f42ab806b01f2482c78e81dc81f30064056817700d6120423e8557094603e42888f1d095e0af419184751c4103e600c80ad0aae05d40bb806b1d3e12042739103036606b407c893b01120a9a07cd0c5071102b600c848108fa155c27380f9068605e403580ad0a26241490880d6815b155c2738343227604b4905820b03da076429b8485015903e600c855709ce025c07c851300d6120409a817b069e167c3718604826b006474f80ff071104b62ab804f0946268c0d991031e3a273c82d82bc81f33a7c1c4848108fa155c27380ff0a5a261421781c902f603ec09d807510920c5c4e78236815b0cb410180d680d7120423e806a8113212432c406b8aae139c0e3865116a625c48804019826e0062012d25f04e60a9a00cc0f9004a0224056803500ae006403590e903ce381c33c86811b6e3a7473540f9803201ac0ea8e1c815b01ac6924089811200648558cc300d700648748025015a03e402b81d504a200d46ca8e19040a3a7434186850ebe3b0c03540f98032009404490ab03aa43a40568c9f01f232fc046c22d082e1774237808d0d0e1a1438b8ec31fd2400207cd0ab198e0754855855b197e327c2c5821a81bf245448e83eb07ca0fc4488891323fe2352056c0ad0032075467f81e70aa208540c740ad8032064c044409d8bba11bc5af8f2115a1022e09385dd08de262a033c5e3046a1eb460d868507263b0c0fe402580323d7c0444019803239c401280190112019c0458035013a3872045c55d234e3d4c045803500ae39ac0db8db6811701a406f406780323492012c019004a02246928e1d198603e405640258112471c661401980ce009400c8e1b04a20064660808900ce009400c8e1b045a3d4c05680bf0115006603383a511fa0062056c047070e3d3c86681bb01fe3d4403e801f00c207e415382ed25aa2d92045c0531d2a0e1c19e892912ee25cc0d6819e8033019c01280890116006423483f50d46380a00cc019015a3862076c5b308da265a056c11701da3742045cc9f1ea638841c381911e9e0ebc1e085411c3217743bc90db0dfd019e691808b1662019c1fa83a5004a3f3467f408b80ce02240128e95032212441e08cff011608542f3408b9ea634a2033cd230112019c6338d210112009423e808b19fe3f541e681391dea34a41df830f08da02b40f381fb122902b61fe8148811711f404480250ab6022c0fd8fd5079a014409c876321de03a44c28647025a299a045c09704ca0224029824308aa1d02033c3871ece3482012c089004a022c2ae91c71ea60ec423380ad198200d402880671b6a39d41ea81270bba456a075c4df0442357a056c46707ea02b402b8035036e1a8c6d080df80a2019e04b80668163137c11085dd0a9e357a056d1f3081e17e41008cc680cf021409880b1056e0e6c20581570b42122c1b880df238203ac033408b811215740128f5323e6022a04fcef7119d022e20782951a510096044855d234e3d4c73791f30049022604f8e4f013e04d40cc80ad0112022c2a0855b03d20a142ad8477034632f20f4c20904da1a1c38b825103d2383a104cc9d196a092c10486870e2e0842104c22d011a196c0918ecb0e961c3c92d408b841204d404f8199015a022423b824f01160a1613686851d8609447109069096909b61778ed4849f082404f8135033202b4044824f05de3f9413686851d861ca41288d93040a13d2136c0351d3a3e146c9424f9fca327420b821b845a154404686870e2e1af41258f6d050a176c1aa860684233dcc7b64209815a066409a809f0412)) (q (ReplayFast.packedGroup 6 0x17ac219418b81060f2c1e282b7059a062c81542f185e20baa19fccc50a963f0c663433d8c020c9e2a08326866b04dc63342f196ca155c4ce80a905e10cbe300832680c70b6403183bc840704dc101410ba2fe042a039c6170bba153c2d985b700e50bf61fd847122d1058e307816305f90c9e4cd897b075226b2129c25323c20aa2058c035016206b2191c03506431c840f440238046201c1b4429b8536380a16ac5650712303c16a429b822e0a6c23e83ad07b6442c0419203234e0a3414c860d1dba00543fc88ef048a38ec720838508da16c415e85f4853708ac122847d1c7a0a6c843874103b9062e011818b07790c461a88074860343dc30a82fd86a202aa17bc0b919990bc625e815681cf0af433485d101cd0bbe379873c84ab095406788650752225216bca611ef20ba41d4889505ae2d7a174c8b516b62ddc15e8dcc85af166406742d18aae43ca15fd1db236e425a008c01124c50ade2ce849a856b137c2c183f70d35000600086c2855f000429940cd80020332154c00117b10a7e0008bda853700045e642958002351a143c00118f90a160008c7e850700046bf427b800235e2139c0011ae109b60008d5a84cb00046ac425380022f3a128c0011af5093e0008d688497000469e42478002351211dc0011a7108de0008d3e846300046a0422b8002337a113c00117a5087e0008c76843700045ea421980022f5a10ac00118f108460008c74841700045c142098002352a102c00118e5080e0008c5a840300046a141f5800235720f6c0011b1107a60008d6283bb00046b041d1800235ca0e4c0011aa9071e0008d76838b000463d41b7800235ba0d9c0011b0506be0008d6a835b00046be41ab800236120d4c0011aa1069e0008d4c834700046a7419f8002361a0ccc0011901064e0008bca831f00045c0418580022f420bfc3a30f1905ee0bd89b915960fbc561417b82f626dc1f48ac682f70f8c1f089ba8293257c4b383e112c1050609d897d131e0fbc46d413b8276260c1f488d882770f8c1f088e0826b008400a80d2825b1cac35f8b4113820fc4599812d0ada167459c84c5167a074452d412da39a11444308f3d05b20b448e683b70b5e473c1e98051054e0abc1c18f3f090e12240d084bb04a5044e1108f7c821300046ab40b9817238640008cbf014a35d207cc001199e31e4236872f199102e665f810901f2044402e80830f260114138851d1eee3e2412481c52176099c03d807705b60b1c0e9838705720bc405c81bd0126124439a8fab1c9504460008d74821332fc07c81090a3a071490f41098002152c6bf800104e21474084855f1b0209a40c28d4f022208ec6b2869319c104461268922821309c428e8269049a24fa07cc0f9042608348b68d2081f308348b8821318d102de24990f123ea0f042ed837b1dd202da078c57d080a03ac078845c81d71014073c5cf054d036e2a6835715dd03561c38226813b137404e404d8bc6087c2c1804d0e1e004c92540b789264aaa013c2b3004e02dc82283d881930fd4897409d8a8a3ef2048c6a51c75022e3e7926481131394858400583ce02240028f28811309342a581e705063ca435d807f80161e7a02fc24d0222000c4344057842600d41d183f520b241340098ea0809b137c87a40318aae393a00cc127144d003e1c5825c801b155c7598f1d2205000602f804d00ae00d400081e72085000600c81ab0062003c00c804d0ac209c408b807f001a000402f81f51be101fe00080191881013600c8001198a00c40078387032242ac07f8227239a47cc0d3802d872e25b2007c02d0112003c90a8f7f025610440268089006a003c7f786eb00fe434c0ef86e11d2e48541068f7f025600c42b091f71c7647b414f408980320004045800f009a015c00c80010112024409b8cf90b26341a048c089001e01341e180310032000404a89931a0d0226007804d1fde1b9c76186e10dd21aa41b58031003200042b091f7011204dc6998cf907ea4ad406484db0bb6086428b4089806247dc1b580190002025469983f5256a032426d85db1349003e007804d011200d404880d4812f04e420086d48123410413d400f80620064000800f25b63962007c00f0112013401880190002411c96d8df8801f00c48fb8561009a022400c800104724b6c72c845f1d0209dc31384750bbe013c0bc8171001e17f46d3408b826e3472044c089009a0064000808b026e33e433b8d06811700c400c8001026e4b6c6974089806200640008097012a34bc5e18bc125b6341c09c866304d2092c69b81590b662502026c019000204dc02680891976326c637808b199a024447b8ca681230f0c00c8137000231bc01891f719a614d4658408b803204dc000808918de32ec0268c9b00624b6c8358ca6811300640008e5100be022c044804d078602447e886eb0d12420406a4091803200046f8408b8112010c07f8031003200040458e5908fa04e408d8fb90f5205640748e5f24c2399c4de817f0bbd022e02f808900860242044c04d0062006400092db0112017c72883c3006247dc00c80011ce637c429a8e3e809b00640008cc5026e0064000808b081e03ec0268da71efe3942045c0190116013c000805f1ca2024607f80310032000401e8e6d08fa04e43d4824707820ddc37486e10dd61acc74b868902260352045c0310032) (ReplayFast.packedGroup 6 0x2fc12282a481cb331c3db8cc4818f0ec41388081028e480c041825f1fa6095c05580150a3e475476d8f82816f04ac2348360815b169c7ca408984be02ac2ae8083000a3d4c1a980ad0a75019e111842b2045006e05b801b1966019c101803d042200140e2810b040a063c105836b050a02240cc8dfd05ee04e433140898c2e019c142801b1966080c01e8211000a07141b58dfd05ee11f475c8c9f018e1a4a033c0b701ca019c00d8cb3081e02dc1b58005026e04746378c6b18ba0e8c08383c3011104760029221081e267400d8cb3085a047466a862d1915047601e812080cf053c09880672381042e655821f0216006c659410b82160dcc09b8fbf05563182085c10b193e111411792db05ee04ac294410b84e2042a08dd22f075d044e300846d15a9042e64f8225003632cc05b80db0216039607282f68217105c29440e58036274a06dc14f01564b8491f84d2818f15542a58cda816f006c33d408d81060a9a033c30902be0d24055405b807a023c43486870cfe09243598e930215002e0f281e71ba10016005800502b606ba005c15b026e08ac02d911d001500ee11085b4802f049c226400582b600a485580050036016c00b815b1322094200bd0a5000b005c0ad81090286002c00290e92156056c01d808d10a2066201dc143045a0014874800b02b6079c2a88c07049208dc058855b0ab20ce2002c00502b600ec00b826d132206aa002c00502b60942002c03b00b608b4002405b802e056c084403ba156056c10f401782b6005c01d90ab043d00ee0ad802923ee056c04d81ae802f056c01491f708ee002c0ad80350d960754899854100760abc00b81ab049e07b42378066802f0c8c13d400b82b600a402d801708f2056c00580c70d9603940e480b701b607d205bc03d1c0602dc08981250475031e005801702b61b2c063826c8017016c7af800b018e016c138815b01b6047408d8286823b036c005821302b6047465992bb0509047613880db0236016a06dcf53002d002e01a80c700b6005c10983fb232211e4714827102b6079c06d8f850aa21c9c341875f00de01b407b800b078e039412981dd041243a409c804f14aa092c2dd833102de1e942f440e59ebe016a06dc21302b609bc08e40c780b60d6400bc01700b7056c088401782b6005c014c1370455005e06d8153031a064c00b822101c9005e23981d52216063406d808707f60a5c0cb8f7104d6005c8ff91a0802f00a400b8167018e091402d852f0379065e885829908e63bfa072c473057e1e3c23987eb03aa03940cb91db0fea0f9479e87e8832f11cc1fd8433136a4544135419382a608840c680db010e090c3a9418d81b604e421b416f810e074434c828f03920a040cb415d807a00d4659415381b6050e0ad827a823b3d7c13940db828604742398eb902b6036c0a9815d05c60cac0f681f5049e084c123860f06060d1c0b7415d81b6056c0ae818d049d0576239815b1d72050c08e80db02a6427c0ae418d88e6427a0aec21d03da07d412383570606208c3f2834712162414791910a82a7036c0a1811d08e63ae40ad805b02ba054c0c9818d049d064e2ab81e2831b07b40fa824706ae1e9418181691045054e06d8143023a11cc75c83fb02b60b8c0f681f5049e084c1238303024a05bc166928713f1050e0a183090696016a06dc4731d72056c28e8269031a0cac0c980db02860c2c0a9805a83270fec0c682a708e63ae4714815b1c0639042a68213049a064c54d8a970bd61d2c54f82bf059a18bc31a8af08327064c1fd8e290a06141c28482fd243243940ee40db823a11cc75c815b0a3a09a406d82951c420c0c092824d027227b206dc21d023a0fec2398eb902b61474134818d054e036c181812502de0b342dd850913cd0b361fd81692216016c1a3830682df0fec2398e2902de2aac554863d0c6a2ab42f58ab082df0fec15385091ee1036e10e83fb054e14742398eb902b608ec126835702de036c2818a9282df0fec15384731c523dc42f5816f0a1246e44bf418d88e63ae41fd815b010a0634166821d067a0cfc11d854d049a0d5c178880b0fc6200c78c84390e96204c068831b0ffd0cfe10e8eb906060bc43f2882d067e208c366850f22150cfe31e863510623c6441b433d90aa2dc402d42f1849a0d5c4008f1110050b36701824d057e16cc407418d810a0a547208e21024a093409c87a282b71cbc0ad847924e206349708161164e33747a291911eb9063636590e708f2056c2318609031a460490742b785e622040ca418d90a21cba0c5c58101660632090c469224902b60a382630aba097c27784ed0c2212f429e401b8036087c4ce872f1981006e10f801b223e053c01080ab015a1bdc09040ad933a10f400d814f223e0054056833503162e4404280ab06220e6c20492cb056e3e0c241833f022d062e36f82f7133a062c65542b78736053c05583af06fa134c81c8512815b02142ab84e7013e144c05684d2803710f410f801b05e2006c4ce833505ee32ac0c583b108ce331c2f083410dfe1c14662860120a9062e2b08541198e11a42f083410dfe1c140c58ca706ae19120c5c6010c82327a00dc21f087a2674041910b0aae183400d8b9f173611b419e401b843e020c885855711d61584025847d03160adc1cd83ff07fa42cc7c1801b205640f494942b78106)))) (q (q (ReplayFast.packedGroup 6 0x4ac0f44025803611f475c813908fa001400d802500a21284816847f1e9e0f3407485b703f603940004025827211f4002801b026e08ac10c8227038e04240d7906b06d6069c3318097035a073c11b401b805209ec01b8081004a006c01f825108fa08643a084ab034d00fe13d8037004a469c0844037805200947ea84911e9e000400d822d1f0a1a1c38b855109fe176c23e8762804b0094088401b804a006c0884029804a06bc0148283026e08ac04d8106805306bc0148ee5045602d404d8037007e176c13d803d0aa208b4479403f88fa3ee409c80ff02fa0d142c4800500864a4c8fa85bb0f1205941ce817305ba02bc077830d251e41ea01bcee50456026c0844029835e0004002847d027200a40d98037033e05640764037827204dc11580db04da03740d4804f053e0aa423e8005042644fc79c868307821d7c94991a1086a43c47d285ed1f5e38f410083ed07c6062409282e5141900a609b822b23ba0002012c02904f600fc000802500b215740368f53081e06b42ee8073006e03cc0d3403f84f6017c02c8043000a103c1c3803f1ea206ec866801f0aea1182036c1af0136016202fd087035d016602c80b100be03ec000806d039208240f080cd00fd03ee0d78221016a069c08483c301fe010c20784992186289c374812302560abc38b90d123e24b548058151029a427481081830902390202fc05901620884207805f01f60abc13a81ae80bf016405882210002057407c83c300be03f40ee40f981f204ac79c81dc81f3023c34186850dca3b0c7f7900500bd02c602c827300db0f0c07c8f3880b309ec090800102123e143428ec30d061d7c11680350aa20a240f38fa5180e0b9c03683370162001430b81c7030a086c1fa846900b207f41ad412182423a541c380ff00fa04240ef8491045a402c2a987130e063f1a090c1ad00a20e1c0c8800501fe120403e9009239a25644de408587e60fd41fb82a7010a08c208ec109035a071c11481e881b704dc06d4107a3c2099207cc221042609b2072ca6703ce042206dc09b045501fe119803521fa1a9c03f8682818f12543558144818b2df44248074816b02d423e800500c20b4c16c813901fe3e6c0be81cb091e059205ac0b500c2123c0e58f9a816b02d4157804300c20b4c16782db05b203fc814876104ca41ac0d140b580c20b4c16782db05b22cb47bf8497034603fc3b0405f800a06da02bc2390c4e09dc967402584a2000409b822b006a0c84009c025087a09ec09b822b000200d412884e500ae07a40958dfd043a004c04786870d0a1acc7618207068209240d681090abe0a84240836704721e9a026c5db041a076c20c4025800a071a00dcee50455000610f804d00022e44007c0db0232053c098814b24ad000619a8025082e0394002804d003604dc1218001194a33446468e3d0606017c1998cd719b2156c2e48924800300940029221066a105c072800109be02d47bd84911956178c27e870f0e2a3a4c7658ec3001e07f42348c8a816b0cd4012841709be0394659815d011e1a1c38b80b50bc6124c27e40b5809a429c7014025997e0094000801b015211ec041847d2216098c09c929300960c3c2fa85690b36165a012c01b016a013419a80e5000204dc099808308fa442c09c92930aca090c0128e3d0cbe0c4c47140b5809a327c662824d066a039426f8005009a006c09b86df048632ac6608c870f0a04e41d187a10ee5027637e91ea800f0fd40904001800e02740638001018a32ca000c137003631b40008c6f09ba02d41e0849306ea1ba438b819b1d9d03161e68007866a000417b8007082e087c02680da800f006c66180b5045a000417b83c1000e023c3428ec3200a00146604007818a000417b8005000e330426e83c1074642c2062c001198902d600083c1000a013400d8ca3194a329c26e83a301f20bdc026813718c2031409b804d18c2001465190b1000e02d207cc3c1009a0f346598137020e3182063c3c1020d0006000804d193d00067a98001066a03941e080c71966274c84e908b24ae16d4091842d029e052a063ccc7003606940028001239a020c131807523b6006c063910b076203e46688cc907a201ca07cc467003616cc1748b7916aa176c592844b02e228b2063c0c708de0f3407c40c78b6600148ed833501ca0f0400d83cd023a0eb40a18cd1199217740634143803632fc66191d90bcd04762d9801b07520df45ab8cc3197e12542ee82d71929000619a8001042a027400d91e1050d000619a801b050e00140e280e507820fd47a981990aa607c42f386fb0dca124400d82870332177400281c508d2103c8ed800104f216cc16b8cb2820f3ce4072c04d0036088420940c98ad61b42063c051075209541e88380813b0f34659404d8036330c10f8089198a00146608543013a02e41fa83a3043e031c02680aa818f027405c84690a860e8c09f929f198e177430085b301920bbc31f404d84920134655409d826e319c10f810704be480c06380e505260a3400291b1049215041109087196647cc66388090bb63c0438786f5013a3302085cad1236e18e2083c21f026e3b7400a8c6701ca031c2ae9203000a087c041860d08fa421c65988ef1982331c300846d0b662d82072c0c70aba3312063c0051982087c1d89203000a006c09b92bd018e49fc0728edf0eae) (q (ReplayFast.packedGroup 6 0x16c06782430631015e240805700c30ea481b405780ae3dea02fc01309da01ca02bc013000a015c2bd84ef011a055c2e881d90979015e009801b003e016c0028e951faa01441e483d10b6e098c054807500be103405682a700c23cfc15982ad0562034c035817900ad018600f864f0339017e00f8013001e44f481d405b8036007c009800505d6139c1dc8421227a144c00781b080af007c6e68241063100fe0098f091db90086009801f003603d4023805d22623a540c882db00f23aac0d080bc803f00140098271022e016c00f8089028e3ae401f836302f205dc0b8901b014e15a4010801520e900fe00d801304e2045c00f8445253e18342b0910b0112051c01f85bf203615a42b98259188900fe009805b028e007c05291d107120b2c02b82f905da09c408b801f007e13a42758feb00c100fe009801f0ac2442c01f808d16ca017c030c013003e3ae402880d701b205ac909405f8026006c00f808d0ac247440308eb880af004c00d82cb04e2045c052801f23a20e2494f856122163ae401f805f011a4b2c5b2805700c324ec2c38fea80af004c00f85610546092415280a523a20e2494f910b01123dec28880c51cea39040308013003e4a7c22280a50002015c01a803f0f1501861d18057007e36ec1c78e6e80bf004c00f8561054a09c408b80a523a20e2427484eb0a0e12e202dc0130036007c2b091d11d7202941c490230446019c15e929f201901362118167138d007e00f807d009a004c1388117028e022402b90871856040480d404d802609c408b81470112007c002808500ae421c03e8c2b203602940008035010e00fc040809711d21d241c4808f25421a1402d8ec300be01841a0804c80bf015c043809100bd016e00980a50002015c01a805b01c63952040c07d003e015c843929f01060aec0404083802602241388117028e30ac80d4081809e0d8c0f782ff1db205641c884ca80fb004c0448271022e051c94f91f300fa406c7ae82c906c602047c592728103004c00d803f011209c408b800500fa051c7ae80ad20360d8c94f91f3010202143068083004202cc76e809b1ef60f4406180cf05fe0a2c14883188137004c5348bf7081a0232041c01b002600140408147007e09c408b807d01123d7424680ad20360d8c164929f23e60144042860d003e015c04380330bf208841228809062e390415b819511c60a7415280d101460e041d4818080fb004c0408085000a00fc03e40818026020423e8085011209c408b81470272449c620901a8103007c26e910b0a8211f4040801300ae02940008035046a031c0418c1b0bb61d8a041c271022e015c01f812517ca1d046c64081803611f40428005253e1834138801f00ae021c110829b1c82044c71d407f87522d1200fc01f000a39c200fc0851cee006c21e801f1c9e022494f80751cf211b430083270101007e61e801304e2045c00f814700fe096c80d407f802609c408b801f028e2324055401f80fe020c02b803f2216007c6df407f8106158c03f8e7f012f11f404b407f800a020c03f846708da39f404bc139224d01fe2d980570aba158c16280050c26025c1b9803f00fe007e71e8aa5003d01fe009855d0ac60b14002861306c6015c23e8f67245e3b74146810b0d9e38f431381250b6201fc1da4097800a158c2ae8083007e36fc6e38dc91b8a11f452f40838026026c04b835f06c6015c093800504e2045c041814718a2406a04dc03f1b6d025e0098057024e0fdc0028271022e029400080350112051c0418c511fde0f0c892841f1eba1b842da84671d26060471e813f063e3fb2041c013014a000402b8035000d016e02b90871cbd015e09b801300ae111402d4057826e015a02dc05b1a49015e02d8d25000a349c009801b0ac202940008d23133a1834694860100ae15249678cf31dbe1a7202dc005026e348c94f805b0b66021409b8d27253e016c2a78005010a04dc0448613012e11f423384dd074618040418d210bba18fc39f90d911a246dc46540979a4611b44cd86011a4d02263bf801280fb15cc2ba8577081a01f2042c0890025020e01f8ce6810347cc967407f8036004c15e84290bea0324046407d89e20232039cb65011901b600d86150b9e0dba030ce4b210e348202fce31210e343a014c46907ea00a202dc1371a510166236832e809b394c8438d28807f3fcc0094037829e004a014c03513d500966ef875c803f004c10e805a8037020c009c01b003e155c885801304a200940d78029022200941e1801b026e08ac01e855709ce00147a981c7035a14b4813846a8053044400d855709ce44ec012813704560014014800101c23d4c08e40298786006c2738005010a04dc115803d0aae00a42ed8517041a03e2014c005026e08ac01e88f908d2071a012c1110036007c2738137045600940008005010a071c234802902123d4c80a81ad034e199c0f44029803604dc1158029092212942c781a68053006c09b822b0aae139c7bd8eb30a260f040264025960e006a00fc251002700a401b8005004a147400d8137045613cc08881090026152c06a83871d2a03fc83991f3035a3d4403e81a7025a007c030907b044a02ec286860d101100de012851d003613cc2b080290222004c06a838701fe47cc0d68549025900a60028025026e08ac08881c7035e0fd4234803d224a) (ReplayFast.packedGroup 6 0x478c7b340ed841a45c400940a38102009429580a281d301cc073408384fe257a03fc2c7058a01fa034c05d0059019e068808280c701a4033404980d2018a000c04900010396082800081c707cc00040d583d6000205fc0ff0001010602080008087010c0004045808a000202ec05d00010136213804c815f04a415a409b89261dea04bcc07000d01e603c80d4812b007407240919322001a044c21300a501de867800680af1a5c003404980ba01da00fc1e7000d002e00e8c2a800f01a40298373000e0124766820d07120ebc0058095003d002e00380491d9a083402980570016487203cc0e301d100ee2298459015e0142003c06b000a01e400380910112003c04f81270136001404b80910112003c04f812700a60f0c01d409b800a0224007809f07ee014c01c899d257e02fa011c0370da5001e03c80530072014c011802f001e001c093809a80f33d9c029806924d1014e00e8078804b030c073401f8a82007400f84df00a5007e0298eeb00f1004e00f8024801f004c00f800e8017007c00540eb803e0b5400940e982c6004a073c01f077a004a00dc01b0315039608d801281c7006c07540e18d82004a045c01f0115037e00d81b081bb007c2fd40db803e499206cc01f20f5035600d860c81a7495c00940d1803e38b2067c01f0f9d033600d83068193007c48240c79232004a062d11f0025030e17580128183006c2f540bf803e388205ed177002502ee08c8012816b3e2400940b3a036004a058d22f002502be00d82c0815b006c15e40ab84c6004a054c0a90025029e00f82f4814b232400940a3803e159204fc01f1b31019603280128137007c6ca4097803e38aa048c01f1c45023600f8baa8113007c6094085803e3402040c01b054d01fe00f826680fb007c121407b803e08f203cc01f1c1901d600f81f880cf007c0ff4063803e07da02ec05d0025018600f8dd480af007c6e84033803600ca028c0ab0025011e0538012805b3b740094021803e340a00ec137004200040168067003e0084000802d003a33fa010c01300ba0e1c023802100f500b6028806903ce0076009801f000a1b0400e805700c2243c0398ef91de200b446b40618026007c00286c1003a0df403180731df23bc40ff82f3138e04ec0a483a904fa263202bc013000a1b0400e805706fa0184031c91312220f7c1f183e1122a235448e848114d9018600f80731f423be4778817a80af007c4878fa112510146028801b003e00740028f53013e38840298035092208842a784df21b9014e00f8e1c80a3014400f8053133a3872029c01f000a014c00e8ed91c36007c002805b1c42180423685b3259e01fc3d84053803e387a028c01f1c3e004c00f8035003a124426e805122161b7c2a08e03044213e438c8689011e04946ca4051803e001400e849100a212041d885411c32007c01a911b1c05014600f84f31c42159402d802f02061c3c70d8545041e498a017c01f1c31007600f801d00a23de41d48057005e014c53080611d2a283c0398ef1141e298403c81b504c2130c91340618b2a1f6c03e4051803a120400f80511d2a07ec02b802f23e6283a028c061003900be009928d1d6e12fa011c01f181d007600f801d181e007c0098e95003a193c2d48057076223ac00081e70d410076009801f00ae0ec40288e950abe021400e802f00c6198402988eb0002079c350875900e601d44408023222a143c184812e805f004c00f855f11d600040fd81e7122a248435085950eae16fc8db8909121a0b8448f802f064a0cea00ec01f00ae0ec4028855f010a388400e8080810b006c009860d01e2058a00ec01b0026007c0288057076229842af866100a6021403e863b0106007428784d11232008a041c013003e020a042c01f00ae0ec402880630abe19840298e950eb201cc03a88810046445428784d081033a54040801f00160002040c08100f23dea040c013003e3a540fd83b100a2157c02b88eb0102476c35040818026007c0fd8f83002a0ef416385bf14cd01e60098f3d02c24732028c051003e015c0318e9500f20ec42b28f831e7a08fc770802501020b1418485c3003e009411f80010b2a3c2c32b87911081020690085c280fb004c00f81bd211a061c1de40798026007c03c8a6100a6015c1d888eb009601f403180810126090c041c6531f1a0ef2040c01301023e24068908c80c7004c00f80628103004c00d82df00ca3bec06082b880fb004c00f807900ae0b1c162813d077901e600f801b14c2015c1d885651d2a075c3ac87db00e622040ff82f300ea445412180e7003e004c7fe8a6100ae0ec42b287d10cd200141804075803e004c0398057077901ce0098065039a3b72035c01f19fd015e00d8013003e3a540028057026e098c7a980a9213e01d403581fb1dbe075c32781ff14c229bc0a780ad0036007c17983050486134415b8e4080d7007c00980570762012c84f813700d6014c039925705763e9a039c01f00d63d4c02b80bf1d2a000460781e701bd01ae00f8057213e04dc385800500ae3d4c09b8e9500261b0484f806b0026006c00f909f04c600042ca8a6d0eae46dc0c0814f015a1e44120884080d7007c12085c280cf007c318405b8036004c1a983110155015e09b80130036007c02883830752015c7bd80d107a23f54002817704c63d4c184807523e6))) (q (q (ReplayFast.packedGroup 6 0x47ec017802d016a008a00ac017041a003430b80ed23f6128c0128033004e005401680e700fe033c30b8f2d006100ce30b801701da0094006820d23f601cc1ae80e700ba03d41798154804f003400b820d01da47ec30b802701ce3e3c7868033018e0322019c617004a00c60068154804f000400b80ed0c2e1274251806505b60b1c0c3802d00663cb4013800f0c2e005c0768025001a08348fd8eef003a174c015808b011203742e5400d8c2e005c09b800c8047013c033400d8002003c106801d0bf2085c0568f131e3a00340dc911501d1005e01c8017004613cc09b807c8047000430b80c7019200f4007801d004605a40678051076200c406d40238c2e031c064803d004605b405340238002003c002801d01ae008c4e78fb10762393c2818080807b05dc0b88179026a011a01cc039000a185c02d81550002001430b805b0072003c029803d007e3b7c020831d123e09fc4b440418c2e00fc002805b063a18cc30d896a807f15ac2b78617000a016c01f897912f6187c4ae403f8002001400e80b10b7e00b406282c7081a028a01ec6170b6d00e630b91b70002185c00b8f21007100ee00087aa8073185c00284751e86167c028402b80021d2468b8ce50252342a00bc02b002e24da015c617004b016c03c803b0c160ec4066853108b6014200bc5ff004a005c49883a91251005e30d86210c52005a012c92d126e188c315861d002f24cc49391b91269000e116802a800303bc021800500ba442c23e8069008e02d4854806d002e02fc0008073004a000c0c18669009a028a001c039003a02fc00080730026393c00180d8804b02fc002805d008e42a423e8017138e0004039806922161094218865d0145005e02e804708fa442c00b80252326059c21d4025a21600f47a98f6700d2000417d802521c100f65368edf000100e6077805d016a01a4885855701a20062017c06500ba44547c682ed00c5005e32b91b680270074007847d0026017400b80bf008604e40c1800100e6036402480b505e602cc0718c3c804b007407940178026017400780b500d211f484f80d1002d006602180e4802f004c075800f2216004c02e803f08fa427c07382db00d2074c00c899d00fe16fc05a813314aa00140368025002e1344720819520c204e402b4025801e004c23e909f008201ea00cc0490be2140428583290181005e02e804702da010c000401381de003e009800f000a0174062899d00b600bc00b80b91cd9005e0028013133a003c02e80c5008e016c0178041002e11bc00e8043017e0004039802507e6006401e912502461d6c25885730ad602f44d14019817e010c0008edf000a017406280170b6611bc0358d271a461554300832716f1005e73a8d2908d20f0c1bf8dba801f004c0038137007241ac88e899d003a005c062800f016216a48b78c4c802f001c002899d00b6012400c85b30aaa005c2d486c923b616fc76f8ed9058e0b140258df900b237d200cc99d1bf6313400c80911d0100664ce8005009202ac05480c30aae427c74f80191eba025449d8074802f00748f18976802704dc0098d25002639ac02f806100ba031407680170136025c022808480c30f0c076807080bf0f0c07681c28083017402380b500d201040788092805f139c2ab805f16a5006627382d11932037a009c09d000e004c0418018804302fc0c14019800a04dc010401380260274003805d018a00bc1e1800500ee027c00c806080ef02740038082802713cc09b801300ee02740038045012e02140174077813a001c04b84f3026e012404680d300ed027634f802e810b017406280b50786012405f800100e616d4059812717c9020e017813700ba031408a809d005d01c679c8038805f00bc0388137007101d605a804702d60cb2038d1dd005f13cc03880ed005d01c60348249026e3d54042402f807a137c363802e80af010c05f800101ae01cc176807480973d749284039800a001c02b8039009603b495c8d248097015c2a5899d1a52348c1d186010d160de4025871d0d5e06fc6864057810601c400e80ef00ae478c74f405780ae34b2041c07101de34ba038cd27003a3fbc1e191e30dce3a7c7618d2522720282025cd210266339a024c04b2216012400e908b009615c416183b1000a12040ba90ff1e5a0502024c01d211615fc16782c30b0a0ab4002813701763f7406b840d002a013c02180f7004a011c024816d00e2020c1e18c49176e19c45fc4083822e012c4c08083122101c608b8bb100e22fc207cc0c706ca02ca07ac07300c501de076807700ba01a402280b501a20392071c0e31ece03ce058802d016a03448f180eb808a039605f800081c73d4c001910b01c600f47b3874701d5038e8858f67026e038c02591e3012e2ed406940e3826604dc001800501da348c1b5807700d209240358ce71a1a05fc693407789be01da04bc04501c5000e099910b000a04dc076807d012e01740348047016a092409f8d1500da03946d68e3b09be21a40928303000644b2072c00501c204cc23e80f3159a2b5421f80e481e70014070813308fa03cc564844101c903ce22480e59b523814717406d8a6201b204bcd15221615040298ed50d061d7c3438717006a3a9c2489053005a092404b40e381ca038a057c3030bc602bc0e0825c81e303440b3800081c7038c00040ef803a) (ReplayFast.packedGroup 4 0x344ce800e800b004c006801d0012012400f8e65185e0014240801712c6245403980f880130024008c001001a0074007c00f1ca500261aa80090022017402381670037006402e80b500d20344000800501c20064039804300ba011c240899d009200742ad811f014a025c17d801b138e00ec3374011801212041aa8020801300541aa8009003e004200bc0011cba11a472b40118902060c07b8035133a01bc076903e801300041aa801d001e00544ce8481004604fc00b8053000a048c7eb82130cfe3a4c01280091b5e38f472b8fed062a00a2004c001000a0074007899d06aa120400b8015004604fc091805304263f5c34387170cfe3a4c01280111b5638c41fc9091021e0c540049137004e3962008c001000a0074007899d06aa120400b8015004604fc09180530426009401a83f5002202dc6cf40118002001400e800f133a0d542408017002a008c09f812300a6084c7eb867f004a1a1476186830ebe00d408680090022009c04c8e34804f00040078015133a048c7eb86830ebe014c10980870ab601f4498827f1c0d009600080531caa39746d680af1c75008e00b803500a6021c0c08047042600ac07b80550e22023a00bc0370195005609b8001001e007468a400d802e0034000801d001e04dc10b400d801a005c106801501da)) (q (ReplayFast.packedGroup 1 0x440018019017e01cc06c801a8007004c00580010006025c00280d50031000e023805d0003001c00080150012000a002c049014900060028001003a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24756 : (runProg 6 (evenMask 217) (s24756,get4 s24756 0) p24756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h52 h72 h74 h80 h85 h94 h99 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24756 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4374,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u116 116),Z5147,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z2311 101),Z6394,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3219,(R Z7633 u94 94),Z3219,Z3219⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4622,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1223,Z5405,Z1223,Z1223⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6747,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3373,Z7842,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R (R Z4782 u8 8) u72 72),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1447,Z5578,Z1447,Z1447⟩,⟨Z2781,Z6976,Z2781,Z2781⟩,Z3749⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4872 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R Z1760 u102 102),Z5958,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2942 121),Z7162,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4468,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1105 21),Z5192,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2356,(R (R (R Z6498 u35 35) u94 94) u99 99),Z2356,Z2356⟩,⟨Z3269,(R (R Z7659 u35 35) u99 99),Z3269,Z3269⟩⟩,⟨⟨(R Z326 u5 5),Z4672,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1251 u72 72),Z5430,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2584,Z6823,Z2584,Z2584⟩,Z3458⟩,⟨⟨Z670,(R (R Z4798 u8 8) u72 72),Z670,Z670⟩,⟨Z1510,Z5737,Z1510,Z1510⟩,⟨Z2817,(R (R Z7003 u35 35) u99 99),Z2817,Z2817⟩,Z3824⟩,⟨⟨Z913,(R (R Z4891 u8 8) u72 72),Z913,Z913⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6030,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2982 121),(R (R (R Z7344 u35 35) u94 94) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4131⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4526,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1144 u85 85),Z5333,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2385,(R (R Z6596 u35 35) u99 99),Z2385,Z2385⟩,⟨Z3288,(R (R (R Z7704 u35 35) u94 94) u99 99),Z3288,Z3288⟩⟩,⟨⟨(R u74 Z492 74),Z4720,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1377 27),(R Z5470 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2646 u99 99),(R (R Z6851 u35 35) u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3563⟩,⟨⟨Z735,(R (R Z4823 u8 8) u72 72),Z735,Z735⟩,⟨(R u91 Z1580 91),(R Z5783 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2859,Z7063,Z2859,Z2859⟩,Z3891⟩,⟨⟨Z935,(R Z5017 u36 36),Z935,Z935⟩,⟨Z2117,Z6094,Z2117,Z2117⟩,⟨Z3105,Z7386,Z3105,Z3105⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4574 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R Z5379 u36 36),Z1193,Z1193⟩,⟨(R Z2432 u103 103),Z6719,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3306,Z7762,Z3306,Z3306⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4748 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,Z5506,Z1394,Z1394⟩,⟨(R u37 Z2712 37),Z6895,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3632⟩,⟨⟨Z768,(R (R Z4851 u8 8) u72 72),Z768,Z768⟩,⟨(R u80 Z1642 80),Z5851,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u104 Z2901 104),(R Z7118 u94 94),(R u104 Z2901 104),(R u104 Z2901 104)⟩,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z1001,Z5083,Z1001,Z1001⟩,⟨(R u44 Z2226 44),Z6248,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3174,(R (R Z7522 u35 35) u99 99),Z3174,Z3174⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4396,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5160,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z2320 101),Z6454,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3247,(R Z7640 u94 94),Z3247,Z3247⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4640,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1227 u8 8),Z5412,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2523 121),Z6773,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3380⟩,⟨⟨Z621,(R (R Z4786 u8 8) u72 72),Z621,Z621⟩,⟨(R (R Z1495 u85 85) u94 94),Z5596,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2788,Z6981,Z2788,Z2788⟩,Z3794⟩,⟨⟨(R u65 Z866 65),(R (R Z4876 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5982,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u57 Z2947 57),Z7172,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4478,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1109,Z5221,Z1109,Z1109⟩,⟨Z2365,(R (R Z6534 u35 35) u99 99),Z2365,Z2365⟩,⟨Z3273,Z7677,Z3273,Z3273⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4688,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5443,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2588 u116 116),(R Z6829 u94 94),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3495⟩,⟨⟨Z681,(R (R (R Z4803 u8 8) u36 36) u72 72),Z681,Z681⟩,⟨Z1515,(R Z5757 u36 36),Z1515,Z1515⟩,⟨Z2834,(R (R Z7008 u35 35) u99 99),Z2834,Z2834⟩,Z3861⟩,⟨⟨Z920,(R (R Z4898 u8 8) u72 72),Z920,Z920⟩,⟨(R u104 Z2054 104),Z6054,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7353 u35 35) u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4154⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4538,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1148,Z5339,Z1148,Z1148⟩,⟨Z2394,Z6662,Z2394,Z2394⟩,⟨Z3292,(R Z7730 u94 94),Z3292,Z3292⟩⟩,⟨⟨(R u74 Z498 74),Z4726,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1381 91),Z5481,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u52 Z2652 52),Z6869,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3575⟩,⟨⟨Z744,(R (R Z4827 u8 8) u72 72),Z744,Z744⟩,⟨(R u91 Z1590 91),Z5793,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2864 52),(R Z7084 u94 94),(R u52 Z2864 52),(R u52 Z2864 52)⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),Z5026,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u74 Z2152 74),Z6122,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z3136 121),Z7396,(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4264⟩⟩,⟨⟨⟨Z141,(R Z4582 u36 36),Z141,Z141⟩,⟨(R Z1197 u85 85),Z5383,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2436 44),Z6725,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3313,(R (R Z7782 u35 35) u99 99),Z3313,Z3313⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4760 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),Z5519,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2732 101),Z6927,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3639⟩,⟨⟨(R u80 Z806 80),(R (R Z4857 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1654 u94 94),Z5857,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2930 121),(R Z7126 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z1016,Z5096,Z1016,Z1016⟩,⟨(R u44 Z2233 44),Z6276,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3187,Z7530,Z3187,Z3187⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4412,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1097 21),Z5173,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2341,Z6470,Z2341,Z2341⟩,⟨Z3260,Z7647,Z3260,Z3260⟩⟩,⟨⟨(R Z294 u72 72),Z4659,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1234,Z5417,Z1234,Z1234⟩,⟨Z2541,(R Z6795 u94 94),Z2541,Z2541⟩,Z3388⟩,⟨⟨(R Z643 u5 5),(R (R Z4790 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1502,Z5675,Z1502,Z1502⟩,⟨Z2797,(R Z6989 u94 94),Z2797,Z2797⟩,Z3811⟩,⟨⟨Z894,(R (R Z4882 u8 8) u72 72),Z894,Z894⟩,⟨(R u37 Z1883 37),(R (R Z5996 u35 35) u99 99),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2974 121),(R Z7332 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,(R Z5317 u36 36),Z1113,Z1113⟩,⟨Z2374,Z6562,Z2374,Z2374⟩,⟨Z3277,(R Z7691 u94 94),Z3277,Z3277⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4704,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5452,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2592,(R Z6837 u94 94),Z2592,Z2592⟩,Z3522⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R (R Z4809 u8 8) u72 72),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1521,(R Z5765 u36 36),Z1521,Z1521⟩,⟨Z2841,Z7026,Z2841,Z2841⟩,Z3874⟩,⟨⟨Z926,(R (R Z4902 u8 8) u72 72),Z926,Z926⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z6062,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7361,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩,Z4182⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4546,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1158,Z5366,Z1158,Z1158⟩,⟨Z2409,Z6680,Z2409,Z2409⟩,⟨Z3297,(R (R Z7739 u35 35) u99 99),Z3297,Z3297⟩⟩,⟨⟨(R u74 Z504 74),Z4731,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1385 91),Z5491,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u52 Z2660 52),Z6875,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3603⟩,⟨⟨(R u80 Z753 80),(R (R Z4842 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1597 91),Z5820,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2872 52),Z7092,(R u52 Z2872 52),(R u52 Z2872 52)⟩,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z5065,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u74 Z2163 74),(R (R Z6133 u35 35) u99 99),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z3143 121),(R (R Z7503 u35 35) u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4286⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4592,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1201,Z5394,Z1201,Z1201⟩,⟨(R u104 Z2463 104),Z6730,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3322,(R (R Z7788 u35 35) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4766 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),Z5539,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2748 u85 85),Z6949,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3665⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5863,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2934 121),Z7134,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z1027,Z5129,Z1027,Z1027⟩,⟨(R u44 Z2242 44),Z6362,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3201,(R (R Z7537 u35 35) u99 99),Z3201,Z3201⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4448,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1101 21),Z5181,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2350 u38 38),Z6489,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3265,(R (R Z7654 u35 35) u99 99),Z3265,Z3265⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4666,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1242,Z5425,Z1242,Z1242⟩,⟨Z2560,Z6803,Z2560,Z2560⟩,Z3447⟩,⟨⟨Z665,(R (R Z4794 u8 8) u72 72),Z665,Z665⟩,⟨Z1506,Z5700,Z1506,Z1506⟩,⟨(R Z2804 u102 102),Z6996,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3817⟩,⟨⟨Z904,(R (R Z4887 u8 8) u72 72),Z904,Z904⟩,⟨(R u101 Z1899 101),Z6022,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2978 121),Z7338,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,Z5324,Z1134,Z1134⟩,⟨(R Z2380 u102 102),(R (R Z6582 u35 35) u99 99),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3282,(R (R (R Z7699 u35 35) u94 94) u99 99),Z3282,Z3282⟩⟩,⟨⟨(R u74 Z486 74),Z4714,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1330 u10 10),Z5462,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6845,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3546⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R (R Z4814 u8 8) u72 72),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨(R u27 Z1559 27),(R Z5775 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2855 u103 103),Z7056,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3881⟩,⟨⟨Z931,Z4958,Z931,Z931⟩,⟨(R u121 Z2096 121),Z6080,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z3100 u116 116),(R (R Z7368 u35 35) u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4222⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4556 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,(R Z5375 u36 36),Z1181,Z1181⟩,⟨Z2418,Z6710,Z2418,Z2418⟩,⟨Z3302,Z7757,Z3302,Z3302⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4742 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1390 91),Z5496,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6882,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3615⟩,⟨⟨(R u80 Z758 80),(R (R Z4847 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1627 u16 16),Z5845,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2889,Z7112,Z2889,Z2889⟩,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z5076,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2219 u108 108),Z6158,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3155,(R Z7512 u94 94),Z3155,Z3155⟩,Z4300⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4608,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1210,Z5400,Z1210,Z1210⟩,⟨(R u80 Z2471 80),Z6742,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3352,(R (R Z7795 u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),(R (R Z4776 u8 8) u72 72),(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R u91 Z1428 91),(R Z5548 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2776 u38 38),Z6957,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3742⟩,⟨⟨(R u80 Z822 80),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5870,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2938 121),(R (R Z7142 u35 35) u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R Z1037 u116 116),Z5137,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z2291 37),Z6378,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3208 u94 94),Z7555,(R Z3208 u94 94),(R Z3208 u94 94)⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4378,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1044 21),(R Z5152 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z2313 101),Z6398,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3233,(R (R (R Z7634 u35 35) u94 94) u99 99),Z3233,Z3233⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4624,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1224 u8 8),Z5408,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u57 Z2490 57),Z6767,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3375,Z7846,Z3375,Z3375⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4783 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u21 Z1455 21),Z5580,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2783,Z6977,Z2783,Z2783⟩,Z3750⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R Z4873 u8 8) u72 72),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R Z1761 u102 102),Z5960,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2943 121),Z7164,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,Z5199,Z1106,Z1106⟩,⟨Z2359,(R Z6510 u94 94),Z2359,Z2359⟩,⟨Z3270,Z7673,Z3270,Z3270⟩⟩,⟨⟨Z343,Z4676,Z343,Z343⟩,⟨(R Z1252 u72 72),Z5431,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2585,Z6824,Z2585,Z2585⟩,Z3460⟩,⟨⟨Z671,(R (R Z4799 u8 8) u72 72),Z671,Z671⟩,⟨Z1511,Z5747,Z1511,Z1511⟩,⟨Z2824,(R (R Z7004 u35 35) u99 99),Z2824,Z2824⟩,Z3825⟩,⟨⟨Z914,(R (R Z4893 u8 8) u72 72),Z914,Z914⟩,⟨(R u37 Z1972 37),Z6038,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7347 u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4134⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4528,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5334,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2388,(R (R Z6598 u35 35) u99 99),Z2388,Z2388⟩,⟨Z3289,(R Z7720 u94 94),Z3289,Z3289⟩⟩,⟨⟨(R u74 Z495 74),Z4722,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1378 91),Z5473,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u52 Z2648 52),(R (R Z6853 u35 35) u99 99),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3564⟩,⟨⟨Z738,(R (R Z4824 u8 8) u72 72),Z738,Z738⟩,⟨(R u91 Z1584 91),(R Z5786 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2860 52),Z7065,(R u52 Z2860 52),(R u52 Z2860 52)⟩,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z936,(R Z5018 u36 36),Z936,Z936⟩,⟨(R u44 Z2128 44),Z6096,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z3106 57),Z7387,(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4576 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,(R Z5380 u36 36),Z1194,Z1194⟩,⟨(R Z2433 u103 103),(R Z6720 u94 94),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3307,Z7766,Z3307,Z3307⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4753 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),Z5507,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2714 37),Z6920,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3633⟩,⟨⟨Z770,(R (R Z4852 u8 8) u72 72),Z770,Z770⟩,⟨(R u80 Z1649 80),Z5852,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u104 Z2905 104),(R (R (R Z7119 u35 35) u94 94) u99 99),(R u104 Z2905 104),(R u104 Z2905 104)⟩,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u52 Z1002 52),Z5085,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u44 Z2227 44),(R Z6252 u94 94),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3178,Z7525,Z3178,Z3178⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4406,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5162,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z2322 101),Z6456,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3257,(R Z7642 u94 94),Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4646,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1228,Z5414,Z1228,Z1228⟩,⟨(R u121 Z2529 121),Z6774,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨(R Z639 u5 5),(R (R Z4787 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1496 u94 94),Z5606,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2790,(R Z6982 u94 94),Z2790,Z2790⟩,Z3795⟩,⟨⟨(R u65 Z872 65),(R (R Z4878 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1879 37),(R Z5986 u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2952 57),Z7308,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4480,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z5282,Z1110,Z1110⟩,⟨Z2367,(R (R Z6536 u35 35) u99 99),Z2367,Z2367⟩,⟨Z3274,Z7679,Z3274,Z3274⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4692,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5447,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2589 u116 116),(R (R (R Z6830 u35 35) u94 94) u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3496⟩,⟨⟨Z691,(R (R Z4805 u8 8) u72 72),Z691,Z691⟩,⟨Z1516,(R Z5758 u36 36),Z1516,Z1516⟩,⟨Z2836,Z7022,Z2836,Z2836⟩,Z3866⟩,⟨⟨Z921,(R (R Z4899 u8 8) u72 72),Z921,Z921⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z6056,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7356,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1151 21),(R Z5353 u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2401,Z6666,Z2401,Z2401⟩,⟨Z3293,(R (R Z7735 u35 35) u99 99),Z3293,Z3293⟩⟩,⟨⟨(R u74 Z499 74),Z4727,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1382 91),Z5485,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u52 Z2654 52),Z6871,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3578⟩,⟨⟨(R Z749 u16 16),(R (R Z4836 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1591 91),Z5797,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2866 52),Z7085,(R u52 Z2866 52),(R u52 Z2866 52)⟩,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),Z5029,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2160,(R Z6126 u94 94),Z2160,Z2160⟩,⟨(R u121 Z3137 121),Z7397,(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4272⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4583 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1198 u85 85),Z5386,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2438,Z6726,Z2438,Z2438⟩,⟨Z3314,(R (R Z7784 u35 35) u99 99),Z3314,Z3314⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4761 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z5521,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2734 101),Z6931,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3641⟩,⟨⟨(R u80 Z807 80),(R (R Z4858 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5858,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2931 121),(R (R Z7128 u35 35) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z1018,Z5099,Z1018,Z1018⟩,⟨(R u44 Z2235 44),Z6290,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3192,(R (R Z7533 u35 35) u99 99),Z3192,Z3192⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4414,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1098 21),Z5175,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2342,Z6476,Z2342,Z2342⟩,⟨Z3262,Z7649,Z3262,Z3262⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4660,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1236,Z5420,Z1236,Z1236⟩,⟨(R u52 Z2553 52),Z6796,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3441⟩,⟨⟨(R Z644 u5 5),(R (R Z4791 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1503,Z5677,Z1503,Z1503⟩,⟨(R Z2800 u102 102),(R Z6990 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3813⟩,⟨⟨Z896,(R (R Z4883 u8 8) u72 72),Z896,Z896⟩,⟨(R u37 Z1885 37),Z6008,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2975 121),Z7333,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4500,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5320,Z1114,Z1114⟩,⟨(R Z2376 u102 102),Z6566,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3279,(R Z7694 u94 94),Z3279,Z3279⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4708,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5457,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2593 u116 116),(R (R Z6839 u35 35) u99 99),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3524⟩,⟨⟨(R u80 Z701 80),(R (R Z4810 u8 8) u72 72),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1524,(R Z5770 u36 36),Z1524,Z1524⟩,⟨Z2847,Z7029,Z2847,Z2847⟩,Z3875⟩,⟨⟨Z927,(R (R Z4903 u8 8) u72 72),Z927,Z927⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R (R Z6066 u35 35) u99 99),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u52 (R u44 Z3069 44) 52),(R (R Z7364 u35 35) u99 99),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4548,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1160 21),Z5370,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2411,Z6702,Z2411,Z2411⟩,⟨Z3299,(R (R Z7740 u35 35) u99 99),Z3299,Z3299⟩⟩,⟨⟨(R u74 Z506 74),Z4732,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1387 91),Z5492,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u52 Z2662 52),Z6876,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3604⟩,⟨⟨(R u80 Z754 80),(R (R Z4843 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1598 91),Z5830,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2874,(R Z7107 u94 94),Z2874,Z2874⟩,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z5066,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2164 u108 108),(R (R Z6134 u35 35) u99 99),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z3144 121),Z7506,(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4288⟩⟩,⟨⟨⟨Z177,Z4594,Z177,Z177⟩,⟨Z1202,Z5397,Z1202,Z1202⟩,⟨(R u80 Z2465 80),Z6734,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3326,(R (R Z7789 u35 35) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4768 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1425 91),Z5540,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2753,(R (R Z6950 u35 35) u99 99),Z2753,Z2753⟩,Z3666⟩,⟨⟨(R u80 Z815 80),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨(R u121 Z2935 121),Z7135,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z1029,Z5131,Z1029,Z1029⟩,⟨Z2276,Z6364,Z2276,Z2276⟩,⟨Z3205,(R (R Z7538 u35 35) u99 99),Z3205,Z3205⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1102 21),Z5184,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2351 u38 38),Z6491,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3266,(R (R Z7655 u35 35) u99 99),Z3266,Z3266⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4667,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1245,Z5427,Z1245,Z1245⟩,⟨Z2573,Z6804,Z2573,Z2573⟩,Z3449⟩,⟨⟨Z666,(R (R Z4795 u8 8) u72 72),Z666,Z666⟩,⟨Z1507,Z5734,Z1507,Z1507⟩,⟨(R Z2805 u102 102),Z6998,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3818⟩,⟨⟨Z906,(R (R Z4888 u8 8) u72 72),Z906,Z906⟩,⟨(R u101 Z1901 101),Z6024,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2979 121),Z7340,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4516 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z5325,Z1140,Z1140⟩,⟨(R Z2381 u102 102),(R (R Z6590 u35 35) u99 99),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3283,(R (R (R Z7700 u35 35) u94 94) u99 99),Z3283,Z3283⟩⟩,⟨⟨(R u74 Z488 74),Z4715,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1347 74),Z5463,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2642 u116 116),Z6846,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3547⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1560 27),(R Z5776 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2856 u103 103),(R Z7057 u94 94),(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3882⟩,⟨⟨Z932,Z4963,Z932,Z932⟩,⟨(R u121 Z2102 121),Z6084,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3101 u108 108),(R (R Z7369 u35 35) u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4560 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1182,(R Z5376 u36 36),Z1182,Z1182⟩,⟨Z2424,Z6713,Z2424,Z2424⟩,⟨Z3303,Z7758,Z3303,Z3303⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4743 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1391 91),Z5498,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2700,Z6883,Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u80 Z759 80),(R (R Z4848 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1629 u16 16),Z5847,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u104 Z2893 104),Z7115,(R u104 Z2893 104),(R u104 Z2893 104)⟩,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R Z5078 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6160,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z3158,(R (R (R Z7513 u35 35) u94 94) u99 99),Z3158,Z3158⟩,Z4302⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4610,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1212,Z5401,Z1212,Z1212⟩,⟨(R u104 Z2475 104),Z6743,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3353,(R (R Z7796 u35 35) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4777 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1429 91),Z5569,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2777 u38 38),(R Z6971 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3745⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R Z1737 u38 38),Z5871,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z7143 u35 35) u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R Z1038 u116 116),Z5141,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z2304 101),Z6382,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3209 u94 94),Z7556,(R Z3209 u94 94),(R Z3209 u94 94)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4380,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5154 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z2316 101),(R Z6450 u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3236,(R Z7637 u94 94),Z3236,Z3236⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4636,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1225 u8 8),Z5409,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2516 121),Z6769,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩,⟨⟨(R u80 Z608 80),(R (R Z4784 u8 8) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1470,Z5584,Z1470,Z1470⟩,⟨Z2784,Z6979,Z2784,Z2784⟩,Z3756⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4874 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1763 u102 102),Z5968,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2944 121),Z7170,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z5214,Z1107,Z1107⟩,⟨Z2361,(R Z6512 u94 94),Z2361,Z2361⟩,⟨Z3271,Z7675,Z3271,Z3271⟩⟩,⟨⟨(R Z347 u72 72),Z4680,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1253 u72 72),Z5432,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2586,Z6826,Z2586,Z2586⟩,Z3489⟩,⟨⟨Z679,(R (R Z4801 u8 8) u72 72),Z679,Z679⟩,⟨Z1513,Z5748,Z1513,Z1513⟩,⟨Z2829,(R (R Z7006 u35 35) u99 99),Z2829,Z2829⟩,Z3835⟩,⟨⟨Z916,(R (R Z4894 u8 8) u72 72),Z916,Z916⟩,⟨(R u37 Z1973 37),Z6040,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7350 u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4532,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5337,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2389,(R (R Z6600 u35 35) u99 99),Z2389,Z2389⟩,⟨Z3290,(R Z7721 u94 94),Z3290,Z3290⟩⟩,⟨⟨(R u74 Z496 74),Z4723,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1379 91),Z5476,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u52 Z2649 52),(R (R Z6854 u35 35) u99 99),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3572⟩,⟨⟨Z739,(R (R Z4825 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1585 91),(R Z5787 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2861,Z7066,Z2861,Z2861⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z5021,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2148,Z6098,Z2148,Z2148⟩,⟨(R u57 Z3112 57),Z7389,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4578 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u85 85),(R Z5381 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2434 u103 103),Z6721,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3308,Z7767,Z3308,Z3308⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4756 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),Z5508,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6922,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3635⟩,⟨⟨Z776,(R (R Z4855 u8 8) u72 72),Z776,Z776⟩,⟨(R u80 Z1651 80),Z5853,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2907 u116 116),(R Z7122 u94 94),(R Z2907 u116 116),(R Z2907 u116 116)⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u52 Z1005 52),Z5086,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u44 Z2229 44),(R (R Z6260 u35 35) u99 99),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3180,Z7526,Z3180,Z3180⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4408,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1095,Z5165,Z1095,Z1095⟩,⟨Z2325,(R (R Z6458 u35 35) u99 99),Z2325,Z2325⟩,⟨Z3258,(R (R Z7643 u35 35) u99 99),Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4652,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1231,Z5415,Z1231,Z1231⟩,⟨(R u121 Z2532 121),Z6776,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3384⟩,⟨⟨(R Z640 u5 5),(R (R Z4788 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5661,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2792,(R (R (R Z6983 u35 35) u94 94) u99 99),Z2792,Z2792⟩,Z3799⟩,⟨⟨(R Z878 u85 85),(R (R Z4879 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1880 37),Z5990,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2953 57),(R (R Z7311 u35 35) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,Z5307,Z1111,Z1111⟩,⟨Z2368,Z6558,Z2368,Z2368⟩,⟨Z3275,Z7681,Z3275,Z3275⟩⟩,⟨⟨(R Z352 u103 103),Z4696,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5450,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2590 u116 116),(R Z6833 u94 94),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3517⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z4806 u8 8) u72 72),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1518,(R Z5761 u36 36),Z1518,Z1518⟩,⟨Z2837,Z7024,Z2837,Z2837⟩,Z3868⟩,⟨⟨Z922,(R (R Z4900 u8 8) u72 72),Z922,Z922⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R Z6058 u94 94),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7357,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4542,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1152 21),Z5354,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2403,Z6672,Z2403,Z2403⟩,⟨Z3294,(R (R Z7736 u35 35) u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u74 Z500 74),Z4728,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1383 91),Z5487,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u52 Z2656 52),Z6872,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3589⟩,⟨⟨(R u80 Z751 80),(R (R Z4838 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1592 91),Z5799,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2868,(R (R Z7086 u35 35) u99 99),Z2868,Z2868⟩,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z5033,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u74 Z2161 74),(R Z6128 u94 94),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z3138 121),(R Z7501 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩,(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4584 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1199,Z5387,Z1199,Z1199⟩,⟨(R u44 Z2441 44),Z6728,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3315,(R (R Z7785 u35 35) u99 99),Z3315,Z3315⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4764 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z5530,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2738 101),Z6947,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3661⟩,⟨⟨(R u80 Z809 80),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5860,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2932 121),Z7131,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z1021,Z5103,Z1021,Z1021⟩,⟨(R u44 Z2236 44),Z6292,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3196,(R (R Z7534 u35 35) u99 99),Z3196,Z3196⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4416,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1099 21),Z5176,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2345,Z6482,Z2345,Z2345⟩,⟨Z3263,Z7650,Z3263,Z3263⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4662,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1238,(R Z5421 u36 36),Z1238,Z1238⟩,⟨(R u52 Z2554 52),(R (R Z6797 u35 35) u99 99),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3443⟩,⟨⟨Z647,(R (R Z4792 u8 8) u72 72),Z647,Z647⟩,⟨Z1504,Z5688,Z1504,Z1504⟩,⟨(R Z2802 u102 102),(R (R Z6992 u35 35) u99 99),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3814⟩,⟨⟨Z898,(R (R Z4885 u8 8) u72 72),Z898,Z898⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6018,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2976 121),(R (R Z7334 u35 35) u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4504,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,Z5321,Z1115,Z1115⟩,⟨(R Z2377 u102 102),Z6568,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3280,(R Z7695 u94 94),Z3280,Z3280⟩⟩,⟨⟨(R u65 Z443 65),Z4710,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,Z5458,Z1307,Z1307⟩,⟨Z2594,Z6842,Z2594,Z2594⟩,Z3525⟩,⟨⟨(R u74 Z704 74),(R (R Z4811 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1554 27),(R Z5771 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2850,Z7030,Z2850,Z2850⟩,Z3879⟩,⟨⟨Z929,Z4945,Z929,Z929⟩,⟨(R u57 Z2067 57),(R (R Z6068 u35 35) u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u52 (R u44 Z3072 44) 52),(R (R Z7365 u35 35) u99 99),(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩,Z4210⟩⟩,⟨⟨⟨Z88,Z4550,Z88,Z88⟩,⟨(R u21 Z1164 21),Z5372,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2414,Z6704,Z2414,Z2414⟩,⟨Z3300,Z7754,Z3300,Z3300⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4735 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1388 91),Z5493,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u52 Z2665 52),Z6877,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3613⟩,⟨⟨(R u80 Z755 80),(R (R Z4845 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,Z5832,Z1606,Z1606⟩,⟨(R u52 Z2877 52),Z7108,(R u52 Z2877 52),(R u52 Z2877 52)⟩,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z5072,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2171 44),(R (R Z6135 u35 35) u99 99),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z3149 121),Z7507,(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z4292⟩⟩,⟨⟨⟨Z187,Z4596,Z187,Z187⟩,⟨Z1206,Z5398,Z1206,Z1206⟩,⟨(R u104 Z2469 104),(R Z6737 u94 94),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3341,(R (R Z7790 u35 35) u99 99),Z3341,Z3341⟩⟩,⟨⟨Z560,(R (R Z4770 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1426 91),(R Z5545 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2771,Z6953,Z2771,Z2771⟩,Z3668⟩,⟨⟨(R u80 Z816 80),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5868,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2936 121),(R (R Z7139 u35 35) u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z1032,Z5132,Z1032,Z1032⟩,⟨(R u37 Z2278 37),(R (R Z6366 u35 35) u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3206 u94 94),Z7552,(R Z3206 u94 94),(R Z3206 u94 94)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1103 21),Z5190,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2353 u38 38),Z6492,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3267,(R (R Z7657 u35 35) u99 99),Z3267,Z3267⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4668,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1248 u72 72),Z5428,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2574,Z6819,Z2574,Z2574⟩,Z3451⟩,⟨⟨Z668,(R (R Z4796 u8 8) u72 72),Z668,Z668⟩,⟨Z1508,Z5735,Z1508,Z1508⟩,⟨Z2806,Z6999,Z2806,Z2806⟩,Z3820⟩,⟨⟨Z907,(R (R Z4889 u8 8) u72 72),Z907,Z907⟩,⟨(R u101 Z1902 101),Z6026,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2980 121),Z7342,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4518,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5326,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2382,(R (R Z6592 u35 35) u99 99),Z2382,Z2382⟩,⟨Z3284,(R (R (R Z7702 u35 35) u94 94) u99 99),Z3284,Z3284⟩⟩,⟨⟨(R u74 Z489 74),Z4716,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u74 Z1353 74),(R Z5467 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6847,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3550⟩,⟨⟨(R u74 Z715 74),(R (R Z4819 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1565 27),(R Z5779 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2857 u103 103),Z7058,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3887⟩,⟨⟨Z933,(R Z5013 u36 36),Z933,Z933⟩,⟨(R u121 Z2106 121),Z6090,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7383,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4568 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1183,(R Z5377 u36 36),Z1183,Z1183⟩,⟨(R Z2429 u103 103),Z6715,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3304,Z7760,Z3304,Z3304⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4746 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1392 91),Z5503,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2703 37),Z6889,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3619⟩,⟨⟨(R u80 Z760 80),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1631 u16 16),Z5848,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u104 Z2895 104),Z7116,(R u104 Z2895 104),(R u104 Z2895 104)⟩,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z985,Z5079,Z985,Z985⟩,⟨(R (R Z2221 u99 99) u108 108),Z6162,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨Z3172,(R Z7516 u94 94),Z3172,Z3172⟩,Z4304⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4612,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1216,Z5403,Z1216,Z1216⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6745,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3359,Z7834,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4780 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1430 91),Z5572,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2778 u38 38),Z6972,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3746⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z4868 u8 8) u72 72),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1752,Z5872,Z1752,Z1752⟩,⟨(R u121 Z2940 121),(R (R Z7144 u35 35) u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨(R Z1039 u116 116),Z5145,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z2307 101),Z6390,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3210 u94 94),Z7558,(R Z3210 u94 94),(R Z3210 u94 94)⟩,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4392,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5159,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z2317 101),(R Z6452 u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3245,(R Z7638 u94 94),Z3245,Z3245⟩⟩,⟨⟨Z247,Z4638,Z247,Z247⟩,⟨(R Z1226 u8 8),Z5410,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u121 Z2519 121),(R (R Z6770 u35 35) u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3378⟩,⟨⟨Z618,(R (R Z4785 u8 8) u72 72),Z618,Z618⟩,⟨(R (R Z1494 u85 85) u94 94),Z5587,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2786,Z6980,Z2786,Z2786⟩,Z3763⟩,⟨⟨(R u65 Z859 65),(R (R Z4875 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u104 Z1857 104),Z5974,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2945 121),Z7171,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4476 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z5215,Z1108,Z1108⟩,⟨Z2362,(R Z6526 u94 94),Z2362,Z2362⟩,⟨Z3272,Z7676,Z3272,Z3272⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4684,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5441,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2587,Z6827,Z2587,Z2587⟩,Z3491⟩,⟨⟨Z680,(R (R Z4802 u8 8) u72 72),Z680,Z680⟩,⟨Z1514,Z5750,Z1514,Z1514⟩,⟨Z2830,(R (R Z7007 u35 35) u99 99),Z2830,Z2830⟩,Z3854⟩,⟨⟨Z918,(R (R Z4895 u8 8) u72 72),Z918,Z918⟩,⟨(R u37 Z1974 37),Z6046,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7351 u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4536,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1147 u94 94),Z5338,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2392,Z6656,Z2392,Z2392⟩,⟨Z3291,(R Z7724 u94 94),Z3291,Z3291⟩⟩,⟨⟨(R u74 Z497 74),Z4724,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1380 91),Z5478,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u52 Z2651 52),(R (R Z6855 u35 35) u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3574⟩,⟨⟨Z742,(R (R Z4826 u8 8) u72 72),Z742,Z742⟩,⟨(R u91 Z1586 91),Z5789,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2863,Z7067,Z2863,Z2863⟩,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z5022,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u74 Z2150 74),Z6114,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z3132 121),Z7395,(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4256⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4580 u36 36),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1196 u85 85),Z5382,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2435,(R (R Z6722 u35 35) u99 99),Z2435,Z2435⟩,⟨Z3312,Z7768,Z3312,Z3312⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4759 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z5510,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2729 101),(R (R Z6923 u35 35) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3637⟩,⟨⟨(R u80 Z804 80),(R (R Z4856 u8 8) u72 72),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1652 80),Z5854,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2929 57),(R Z7125 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨(R u52 Z1008 52),Z5090,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u44 Z2230 44),Z6272,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3181,Z7528,Z3181,Z3181⟩,(R Z4332 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4410,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1096 21),Z5171,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2329,(R (R Z6460 u35 35) u99 99),Z2329,Z2329⟩,⟨Z3259,Z7646,Z3259,Z3259⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4656,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1232,Z5416,Z1232,Z1232⟩,⟨Z2537,Z6794,Z2537,Z2537⟩,Z3385⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1501,(R Z5667 u36 36),Z1501,Z1501⟩,⟨Z2794,(R Z6986 u94 94),Z2794,Z2794⟩,Z3810⟩,⟨⟨Z883,(R (R Z4880 u8 8) u72 72),Z883,Z883⟩,⟨(R u37 Z1882 37),(R (R Z5994 u35 35) u99 99),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2973 121),Z7317,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,Z5313,Z1112,Z1112⟩,⟨Z2371,Z6560,Z2371,Z2371⟩,⟨Z3276,(R (R (R Z7688 u35 35) u94 94) u99 99),Z3276,Z3276⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4700,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5451,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2591 u116 116),(R Z6836 u94 94),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3519⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R (R Z4807 u8 8) u72 72),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1520,(R Z5764 u36 36),Z1520,Z1520⟩,⟨Z2839,Z7025,Z2839,Z2839⟩,Z3873⟩,⟨⟨Z924,(R (R Z4901 u8 8) u72 72),Z924,Z924⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R Z6060 u94 94),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7359,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4180⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4544,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1154,Z5361,Z1154,Z1154⟩,⟨Z2406,Z6678,Z2406,Z2406⟩,⟨Z3295,(R (R Z7738 u35 35) u99 99),Z3295,Z3295⟩⟩,⟨⟨(R u74 Z501 74),Z4730,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1384 91),Z5490,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u52 Z2658 52),Z6873,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3598⟩,⟨⟨(R u80 Z752 80),(R (R Z4840 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1596 91),Z5809,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2870 52),Z7089,(R u52 Z2870 52),(R u52 Z2870 52)⟩,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z5039,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u74 Z2162 74),Z6130,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z3142 121),Z7502,(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4278⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4588 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1200 u85 85),Z5390,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2447 44),Z6729,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3316,(R (R Z7786 u35 35) u99 99),Z3316,Z3316⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4765 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z5538,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2740 101),(R Z6948 u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3663⟩,⟨⟨(R u80 Z810 80),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5861,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2933 121),Z7132,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z1026,Z5104,Z1026,Z1026⟩,⟨(R u44 Z2239 44),Z6354,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3198,(R (R Z7536 u35 35) u99 99),Z3198,Z3198⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4444,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1100 21),Z5177,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2348,Z6486,Z2348,Z2348⟩,⟨Z3264,Z7651,Z3264,Z3264⟩⟩,⟨⟨Z300,Z4664,Z300,Z300⟩,⟨Z1240,Z5424,Z1240,Z1240⟩,⟨(R u52 Z2557 52),Z6800,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3446⟩,⟨⟨Z648,(R (R Z4793 u8 8) u72 72),Z648,Z648⟩,⟨Z1505,Z5696,Z1505,Z1505⟩,⟨(R Z2803 u102 102),Z6995,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3816⟩,⟨⟨Z901,(R (R Z4886 u8 8) u72 72),Z901,Z901⟩,⟨(R u101 Z1898 101),Z6020,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2977 121),Z7337,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,Z5322,Z1133,Z1133⟩,⟨(R Z2379 u102 102),(R (R Z6578 u35 35) u99 99),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3281,(R Z7696 u94 94),Z3281,Z3281⟩⟩,⟨⟨(R u65 Z450 65),Z4712,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1329,Z5461,Z1329,Z1329⟩,⟨(R u52 Z2601 52),Z6843,(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3545⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R (R Z4812 u8 8) u72 72),(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨(R u27 Z1558 27),(R Z5774 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2853 u103 103),Z7036,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3880⟩,⟨⟨Z930,Z4957,Z930,Z930⟩,⟨(R u121 Z2093 121),Z6078,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7367 u35 35) u99 99),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4552,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R Z5373 u36 36),Z1180,Z1180⟩,⟨Z2415,Z6706,Z2415,Z2415⟩,⟨Z3301,Z7756,Z3301,Z3301⟩⟩,⟨⟨(R u74 Z508 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1389 91),Z5494,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6881,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3614⟩,⟨⟨(R u80 Z757 80),(R (R Z4846 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1621,Z5840,Z1621,Z1621⟩,⟨(R u104 Z2888 104),(R (R Z7109 u35 35) u99 99),(R u104 Z2888 104),(R u104 Z2888 104)⟩,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),Z5073,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z2217 u99 99) u108 108),(R (R Z6136 u35 35) u99 99),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z3150 121),Z7509,(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z4296⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4600,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1208,Z5399,Z1208,Z1208⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z6739 u35 35) u99 99),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3351,(R (R Z7794 u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z565,(R (R Z4775 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1427 91),(R Z5546 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2774 u38 38),Z6956,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3670⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5869,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2937 121),(R (R Z7140 u35 35) u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z1036,Z5135,Z1036,Z1036⟩,⟨(R u37 Z2285 37),(R (R Z6368 u35 35) u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3207 u94 94),Z7554,(R Z3207 u94 94),(R Z3207 u94 94)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4464,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1104 21),Z5191,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2354 u38 38),(R Z6494 u94 94),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3268,(R (R Z7658 u35 35) u99 99),Z3268,Z3268⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4670,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1250 u72 72),Z5429,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2577,(R (R Z6820 u35 35) u99 99),Z2577,Z2577⟩,Z3456⟩,⟨⟨Z669,(R (R Z4797 u8 8) u72 72),Z669,Z669⟩,⟨Z1509,Z5736,Z1509,Z1509⟩,⟨Z2815,Z7000,Z2815,Z2815⟩,Z3823⟩,⟨⟨Z910,(R (R Z4890 u8 8) u72 72),Z910,Z910⟩,⟨(R u101 Z1903 101),Z6028,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2981 121),(R Z7343 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z5330 u36 36),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2383,(R (R Z6594 u35 35) u99 99),Z2383,Z2383⟩,⟨Z3285,(R (R (R Z7703 u35 35) u94 94) u99 99),Z3285,Z3285⟩⟩,⟨⟨(R u74 Z491 74),Z4719,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1355 u94 94),(R Z5468 u36 36),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z6850 u35 35) u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3551⟩,⟨⟨Z724,(R (R Z4822 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1571 27),(R Z5780 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2858 u103 103),(R (R Z7059 u35 35) u99 99),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3888⟩,⟨⟨Z934,(R Z5014 u36 36),Z934,Z934⟩,⟨Z2112,Z6092,Z2112,Z2112⟩,⟨(R (R Z3103 u108 108) u116 116),Z7385,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4572 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,(R Z5378 u36 36),Z1184,Z1184⟩,⟨(R Z2430 u103 103),Z6717,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3305,Z7761,Z3305,Z3305⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4747 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z5505,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6892 u35 35) u99 99),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3620⟩,⟨⟨Z764,(R (R Z4850 u8 8) u72 72),Z764,Z764⟩,⟨(R u80 Z1640 80),Z5850,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u104 Z2899 104),Z7117,(R u104 Z2899 104),(R u104 Z2899 104)⟩,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z989,Z5081,Z989,Z989⟩,⟨(R u44 Z2224 44),Z6166,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3173,(R Z7519 u94 94),Z3173,Z3173⟩,Z4308⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4614,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1219,Z5404,Z1219,Z1219⟩,⟨(R u80 Z2477 80),Z6746,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3372,Z7841,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R (R Z4781 u8 8) u72 72),(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1446,Z5574,Z1446,Z1446⟩,⟨(R Z2779 u38 38),(R (R Z6973 u35 35) u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3747⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4869 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1754,Z5954,Z1754,Z1754⟩,⟨(R u121 Z2941 121),Z7160,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨(R Z1040 u116 116),Z5146,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z2310 101),Z6392,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3211,Z7564,Z3211,Z3211⟩,Z4370⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24756 ok24756)
