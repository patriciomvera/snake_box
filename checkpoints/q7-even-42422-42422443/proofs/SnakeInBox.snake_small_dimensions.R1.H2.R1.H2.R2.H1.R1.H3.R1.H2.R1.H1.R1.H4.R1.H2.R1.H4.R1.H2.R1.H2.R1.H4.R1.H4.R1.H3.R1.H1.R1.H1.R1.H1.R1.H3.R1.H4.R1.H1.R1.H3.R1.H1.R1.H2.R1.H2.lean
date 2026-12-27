import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026915282369413164) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 1135017067730141212) (lf 1417261) (lf 1417261)) (node (lf 12839366271999406669852) (lf 76974940848136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1121531563521933496)) (node (node (lf 87970662154376) (lf 131951865495580) (lf 87970662154376) (lf 87970662154376)) (node (lf 12416622745) (lf 9150593959243499175976) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668572) (lf 882782498147827724) (lf 140752589668572) (lf 140752589668572)) (lf 14167680481138641207360)) (node (node (lf 18143888236557) (lf 123158725263456) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750441922744) (lf 1008916279774150708) (lf 140750441922744) (lf 140750441922744)) (node (lf 136904835899561) (lf 122060555403356) (lf 136904835899561) (lf 136904835899561)) (lf 3506487)) (node (node (lf 106113677893777) (lf 9150539907251877609496) (lf 106113677893777) (lf 106113677893777)) (node (lf 184724396580942) (lf 98415417884680) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762097385646) (lf 990899676335603760) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3187075))) (node (node (node (lf 89070240874630) (lf 1135009370007896122) (lf 89070240874630) (lf 89070240874630)) (node (lf 7449485359) (lf 9371972895929856196636) (lf 7449485359) (lf 7449485359)) (node (lf 1826911) (lf 140746616209416) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 14295670941) (lf 109962438246440) (lf 14295670941) (lf 14295670941)) (node (lf 1126004372998078618) (lf 1080966176693501996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930162520133) (lf 8707863078881247084556) (lf 59930162520133) (lf 59930162520133)) (lf 9482770506747171700960)) (node (node (lf 10805813389) (lf 131956428898400) (lf 10805813389) (lf 10805813389)) (node (lf 125358554316997) (lf 1080987068354265146) (lf 125358554316997) (lf 125358554316997)) (node (lf 15906726115) (lf 720660608143589402) (lf 15906726115) (lf 15906726115)) (lf 3293515)) (node (node (lf 1368227) (lf 8412471988117571960860) (lf 1368227) (lf 1368227)) (node (lf 6241820741) (lf 1112518859728715788) (lf 6241820741) (lf 6241820741)) (node (lf 2007251) (lf 1044942872669454404) (lf 2007251) (lf 2007251)) (lf 98965711314996))) (node (node (node (lf 1188972293469052932) (lf 1035951068926492768) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 483379) (lf 8486313008707584557086) (lf 483379) (lf 483379)) (node (lf 140202699579599) (lf 107761535320076) (lf 140202699579599) (lf 140202699579599)) (lf 1139548161054703836)) (node (node (lf 14429708439) (lf 1116987275252531244) (lf 14429708439) (lf 14429708439)) (node (lf 8389140525) (lf 1080987067414741036) (lf 8389140525) (lf 8389140525)) (node (lf 134706081079493) (lf 130852219371546) (lf 134706081079493) (lf 134706081079493)) (lf 3293453)) (node (node (lf 122606218076311) (lf 7895909108658213191704) (lf 122606218076311) (lf 122606218076311)) (node (lf 127556839309448) (lf 131955624050772) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127639725) (lf 8707745992987516633114) (lf 139104127639725) (lf 139104127639725)) (lf 3211615)) (node (node (lf 125356406571170) (lf 9297933718055750565916) (lf 125356406571170) (lf 125356406571170)) (node (lf 8120885333) (lf 16577708126) (lf 8120885333) (lf 8120885333)) (node (lf 8389566565) (lf 1071978764487606352) (lf 8389566565) (lf 8389566565)) (lf 1008889888743620632))) (node (node (node (lf 1155085) (lf 783709907710230552) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 9150395800859894513704) (lf 1564851) (lf 1564851)) (node (lf 70925010329681) (lf 8781343810401557757964) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099734106302)) (node (node (lf 32437673631771) (lf 864793392700719162) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114341567) (lf 9150422825756193669166) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 15838576688) (lf 1908841) (lf 1908841)) (lf 3162411)) (node (node (lf 53330676293657) (lf 6862972505321892069400) (lf 53330676293657) (lf 53330676293657)) (node (lf 1925259) (lf 1135039062526099552) (lf 1925259) (lf 1925259)) (node (lf 9298240007367613317292) (lf 1062937480237809696) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260781)) (node (node (lf 57727649128457) (lf 7822257242551085383708) (lf 57727649128457) (lf 57727649128457)) (node (lf 8255135771) (lf 1112511164489383968) (lf 8255135771) (lf 8255135771)) (lf 1040503) (lf 1144000076588236828)))) (node (node (node (node (lf 155655) (lf 1026916381881040942) (lf 155655) (lf 155655)) (node (lf 368653) (lf 8412679153700431380508) (lf 368653) (lf 368653)) (node (lf 123709890978005) (lf 8707493781512778776584) (lf 123709890978005) (lf 123709890978005)) (lf 8523833435)) (node (node (lf 1728659) (lf 774706006990356510) (lf 1728659) (lf 1728659)) (node (lf 16711688377) (lf 9150620980841263448104) (lf 16711688377) (lf 16711688377)) (node (lf 140752589652128) (lf 9445615748240659480588) (lf 140752589652128) (lf 140752589652128)) (lf 141304358969569)) (node (node (lf 51129237069837) (lf 136352864796792) (lf 51129237069837) (lf 51129237069837)) (node (lf 140750441873568) (lf 1135039059573309492) (lf 140750441873568) (lf 140750441873568)) (node (lf 136904835670185) (lf 140752253354076) (lf 136904835670185) (lf 136904835670185)) (lf 3309885)) (node (node (lf 123705863905425) (lf 9298185917435860516888) (lf 123705863905425) (lf 123705863905425)) (node (lf 22549364817) (lf 990890333439754248) (lf 22549364817) (lf 22549364817)) (node (lf 141303419363561) (lf 120952453726256) (lf 141303419363561) (lf 141303419363561)) (lf 3383707))) (node (node (node (lf 1105927) (lf 1116998270033264704) (lf 1105927) (lf 1105927)) (node (lf 130854635823270) (lf 1117024659453181980) (lf 130854635823270) (lf 130854635823270)) (node (lf 69825498701855) (lf 8707556831907562078216) (lf 69825498701855) (lf 69825498701855)) (lf 68727329366109)) (node (node (lf 116560313417874) (lf 131952670801960) (lf 116560313417874) (lf 116560313417874)) (node (lf 4362559517) (lf 1080969475228434476) (lf 4362559517) (lf 4362559517)) (node (lf 13134568226422340206660) (lf 9445777877827245113356) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 9482770504547611443392)) (node (node (lf 990879889489084556) (lf 131956697333860) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430052487) (lf 9150620990736868098106) (lf 14430052487) (lf 14430052487)) (node (lf 1126030764565946594) (lf 8707583863400931000346) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244369)) (node (node (lf 12148088995) (lf 9297915703657241051164) (lf 12148088995) (lf 12148088995)) (node (lf 14295916741) (lf 12013797408) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 8191345268403510935620) (lf 2056419) (lf 2056419)) (lf 13422952515))) (node (node (node (lf 110511187370119) (lf 1135030260728823904) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466531) (lf 9150422816960100646942) (lf 1466531) (lf 1466531)) (node (lf 9371954918371161194654) (lf 127552744914956) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023726687)) (node (node (lf 1677910025) (lf 864786795630952494) (lf 1677910025) (lf 1677910025)) (node (lf 8389042205) (lf 1117024660526923820) (lf 8389042205) (lf 8389042205)) (node (lf 9003074085041039229124) (lf 10738073632) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195163)) (node (node (lf 999903581619609754) (lf 1080949682676662296) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 876611) (lf 1117015866312949856) (lf 876611) (lf 876611)) (node (lf 139104396091597) (lf 999883785980477466) (lf 139104396091597) (lf 139104396091597)) (lf 3391845)) (node (node (lf 6912548903) (lf 1080959578549895196) (lf 6912548903) (lf 6912548903)) (node (lf 8120885273) (lf 15838666860) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 8560289170271767347292) (lf 16980582645) (lf 16980582645)) (lf 756690508633669660))) (node (node (node (lf 1206988891270258692) (lf 756690508969213980) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564823) (lf 1080966176425066536) (lf 1564823) (lf 1564823)) (node (lf 8657838173) (lf 720652911562194956) (lf 8657838173) (lf 8657838173)) (lf 2105473)) (node (node (lf 10404369013426501156891) (lf 131953878761530) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819226783) (lf 8486511175887282241582) (lf 12819226783) (lf 12819226783)) (node (lf 66527500738601) (lf 120959433146436) (lf 66527500738601) (lf 66527500738601)) (lf 3440943)) (node (node (lf 88521357631641) (lf 8486313005409049673752) (lf 88521357631641) (lf 88521357631641)) (node (lf 13758931085) (lf 9372081019704308629600) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538181550126) (lf 999887084515360800) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3211631)) (node (node (lf 15637749927) (lf 1080966175619760156) (lf 15637749927) (lf 15637749927)) (node (lf 14832853147) (lf 120958292295728) (lf 14832853147) (lf 14832853147)) (lf 2023655) (lf 1134993976845107230)))) (node (node (node (node (lf 548883) (lf 1135002772938129454) (lf 548883) (lf 548883)) (node (lf 7315267629) (lf 1080987066340999196) (lf 7315267629) (lf 7315267629)) (node (lf 139103322218653) (lf 9127198728) (lf 139103322218653) (lf 139103322218653)) (lf 16980599003)) (node (node (lf 12147957907) (lf 1008893187614048286) (lf 12147957907) (lf 12147957907)) (node (lf 9150449853405299277976) (lf 9372080988917983051816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 1071933684510752780) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 6241394717) (lf 131955623592020) (lf 6241394717) (lf 6241394717)) (node (lf 1459212463387459588) (lf 1080969476167958586) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449976939) (lf 140752387571806) (lf 7449976939) (lf 7449976939)) (lf 3195205)) (node (node (lf 8264866511433774596240) (lf 1080950782456741916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14295916691) (lf 9396215820) (lf 14295916691) (lf 14295916691)) (node (lf 140753663541484) (lf 130849266335792) (lf 140753663541484) (lf 140753663541484)) (lf 3309953))) (node (node (node (lf 11208302727) (lf 125357748478052) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365801) (lf 9372062967922403770396) (lf 26941189365801) (lf 26941189365801)) (node (lf 123710025195679) (lf 882780299124572168) (lf 123710025195679) (lf 123710025195679)) (lf 139105067180253)) (node (node (lf 5838725143) (lf 810742500590780460) (lf 5838725143) (lf 5838725143)) (node (lf 8389091381) (lf 1008916279237279788) (lf 8389091381) (lf 8389091381)) (node (lf 128108474425541) (lf 87971265249306) (lf 128108474425541) (lf 128108474425541)) (lf 3383707)) (node (node (lf 52228882915351) (lf 139654084034686) (lf 52228882915351) (lf 52228882915351)) (node (lf 117661570236550) (lf 1135017070146060352) (lf 117661570236550) (lf 117661570236550)) (node (lf 1639378441399517284) (lf 990876586591256602) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3227993)) (node (node (lf 15369412771) (lf 7084324429206577840156) (lf 15369412771) (lf 15369412771)) (node (lf 16443416773) (lf 13154803780) (lf 16443416773) (lf 16443416773)) (node (lf 1859763) (lf 8781650085962545086532) (lf 1859763) (lf 1859763)) (lf 125353990381668))) (node (node (node (lf 110512261243017) (lf 1135032459752079460) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443187381) (lf 9150620975343705309214) (lf 16443187381) (lf 16443187381)) (node (lf 1843297) (lf 5903651734897633214476) (lf 1843297) (lf 1843297)) (lf 141304358985967)) (node (node (lf 10805780631) (lf 131953073455150) (lf 10805780631) (lf 10805780631)) (node (lf 4228341807) (lf 9372062976718496792620) (lf 4228341807) (lf 4228341807)) (node (lf 13208400238713586335782) (lf 129753110380576) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3440927)) (node (node (lf 18144022470681) (lf 8486213926217247342616) (lf 18144022470681) (lf 18144022470681)) (node (lf 1794253) (lf 139654084493438) (lf 1794253) (lf 1794253)) (node (lf 139104127590573) (lf 8191345245313766752282) (lf 139104127590573) (lf 139104127590573)) (lf 3408231)) (node (node (lf 11342766215) (lf 7896017197248293535772) (lf 11342766215) (lf 11342766215)) (node (lf 8120967193) (lf 17181335680) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 9445777921807710224476) (lf 16980549861) (lf 16980549861)) (lf 954848892238331932))) (node (node (node (lf 918820095555379338) (lf 837755302262030364) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 9076653869361316282518) (lf 131954818482216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313249) (lf 8781370831999322030092) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808609)) (node (node (lf 120409073885339) (lf 109964048859200) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 900822192135553076) (lf 1581121) (lf 1581121)) (node (lf 128108608659625) (lf 130855037943876) (lf 128108608659625) (lf 128108608659625)) (lf 3309873)) (node (node (lf 88521357598865) (lf 8486340027006813945880) (lf 88521357598865) (lf 88521357598865)) (node (lf 1062970472097415308) (lf 1135043461646352504) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058031) (lf 8707854082677108604960) (lf 132507192058031) (lf 132507192058031)) (lf 3391859)) (node (node (lf 15637749897) (lf 8265006121918684200988) (lf 15637749897) (lf 15637749897)) (node (lf 14698569883) (lf 107764152664132) (lf 14698569883) (lf 14698569883)) (lf 8658034745) (lf 864783496760524840)))) (node (node (node (node (lf 1335431) (lf 1135006071473012788) (lf 1335431) (lf 1335431)) (node (lf 15839109260) (lf 8486529180390187106332) (lf 15839109260) (lf 15839109260)) (node (lf 9298167940976811344028) (lf 122054918258696) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816699)) (node (node (lf 14295670931) (lf 783718703803252776) (lf 14295670931) (lf 14295670931)) (node (lf 1007675) (lf 8264952087519248678956) (lf 1007675) (lf 1007675)) (node (lf 15772442787) (lf 8707854071681992327180) (lf 15772442787) (lf 15772442787)) (lf 141303956250849)) (node (node (lf 121506840682651) (lf 131955757809750) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377215173) (lf 1135017069743407162) (lf 125908377215173) (lf 125908377215173)) (node (lf 909419) (lf 130857722298476) (lf 909419) (lf 909419)) (lf 3342661)) (node (node (lf 8265006124671490523280) (lf 6641584557038233780252) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 981902380739747986) (lf 990890333708189708) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 111830139851395718072385586) (lf 1062971565098647600) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 92368641548328))) (node (node (node (lf 1122313) (lf 1008922874092453972) (lf 1122313) (lf 1122313)) (node (lf 1369121227842879528) (lf 1080958479172468766) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 140202833862815) (lf 9445795890026731372552) (lf 140202833862815) (lf 140202833862815)) (lf 139104664527069)) (node (node (lf 14429659287) (lf 963864887921655852) (lf 14429659287) (lf 14429659287)) (node (lf 4362510381) (lf 1080981569856520236) (lf 4362510381) (lf 4362510381)) (node (lf 130307766132933) (lf 120956614574106) (lf 130307766132933) (lf 130307766132933)) (lf 3178765)) (node (node (lf 105014166282395) (lf 5829873772398985314328) (lf 105014166282395) (lf 105014166282395)) (node (lf 15638012101) (lf 9371954901322555981888) (lf 15638012101) (lf 15638012101)) (node (lf 1639378441399468076) (lf 1071941381091885082) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3277149)) (node (node (lf 15369412781) (lf 8412490002516081475612) (lf 15369412781) (lf 15369412781)) (node (lf 14430134423) (lf 2023504) (lf 14430134423) (lf 14430134423)) (node (lf 8389599349) (lf 999920069864292432) (lf 8389599349) (lf 8389599349)) (lf 138548129915004))) (node (node (node (lf 900812294652502150) (lf 1135043454868357240) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1564857) (lf 8264925063722461151272) (lf 1564857) (lf 1564857)) (node (lf 53332690051105) (lf 8117261023746805940236) (lf 53332690051105) (lf 53332690051105)) (lf 140204578824415)) (node (node (lf 12416458905) (lf 109963243552820) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 8486313017503677579310) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 655408) (lf 15638257831) (lf 15638257831)) (lf 3277089)) (node (node (lf 53328528793625) (lf 6862963498122637312024) (lf 53328528793625) (lf 53328528793625)) (node (lf 1925327) (lf 9150593984532266614870) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167084) (lf 87966299324448) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309929)) (node (node (lf 15503581351) (lf 9150395794262824747036) (lf 15503581351) (lf 15503581351)) (node (lf 6376104027) (lf 135800021450778) (lf 6376104027) (lf 6376104027)) (lf 16443547829) (lf 1035913685531148316))) (node (node (node (lf 87970662154376) (lf 963856091828633628) (lf 87970662154376) (lf 87970662154376)) (node (lf 8120639529) (lf 8265105207707556298792) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490653) (lf 999876089398820876) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590849)) (node (node (lf 8043618172539944263818) (lf 1135012668878323776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 70922862469153) (lf 9297996781644673400884) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835915945) (lf 15570108496) (lf 136904835915945) (lf 136904835915945)) (lf 3359031)) (node (node (lf 123705863954577) (lf 1008916277895102488) (lf 123705863954577) (lf 123705863954577)) (node (lf 1827023) (lf 12013600776) (lf 1827023) (lf 1827023)) (node (lf 9372026984762366017742) (lf 9445732852826087604256) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375481)) (node (node (lf 1342104577880981538) (lf 1026930676673052700) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 68725987057749) (lf 129754385449040) (lf 68725987057749) (lf 68725987057749)) (lf 141303956185273) (lf 810742500255236140))))) (node (node (node (node (node (lf 155653) (lf 131952939196460) (lf 155653) (lf 155653)) (node (lf 401453) (lf 8412670146501176623132) (lf 401453) (lf 401453)) (node (lf 12839492374438441861148) (lf 630578719991365640) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153058410315186360)) (node (node (lf 1204243) (lf 1116978479159509020) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 9298167911833444024360) (lf 16711622837) (lf 16711622837)) (node (lf 123709958095008) (lf 8191237151226128269324) (lf 123709958095008) (lf 123709958095008)) (lf 141304359002361)) (node (node (lf 2214830107) (lf 125357748519012) (lf 2214830107) (lf 2214830107)) (node (lf 1153027620231119008) (lf 131954818580532) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803273) (lf 127558113624156) (lf 136905372803273) (lf 136905372803273)) (lf 3522871)) (node (node (lf 123705863938193) (lf 8265105198911463276568) (lf 123705863938193) (lf 123705863938193)) (node (lf 22549241934) (lf 135798813229064) (lf 22549241934) (lf 22549241934)) (node (lf 9372022478413690945710) (lf 999906875724562480) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3219847))) (node (node (node (lf 872488965) (lf 1008911878976176192) (lf 872488965) (lf 872488965)) (node (lf 61027123601455) (lf 1080990364875931676) (lf 61027123601455) (lf 61027123601455)) (node (lf 69825498701915) (lf 5903651732698609958920) (lf 69825498701915) (lf 69825498701915)) (lf 70926889492573)) (node (node (lf 98966516727954) (lf 1008898685172187176) (lf 98966516727954) (lf 98966516727954)) (node (lf 137451504287898) (lf 9297996777246626889772) (lf 137451504287898) (lf 137451504287898)) (node (lf 59930430971973) (lf 8781650055176219508748) (lf 59930430971973) (lf 59930430971973)) (lf 9482770506747171700928)) (node (node (lf 14832378013) (lf 1117015862554853472) (lf 14832378013) (lf 14832378013)) (node (lf 14430101705) (lf 9298167921729048674362) (lf 14430101705) (lf 14430101705)) (node (lf 16846266603) (lf 8117288053041151606810) (lf 16846266603) (lf 16846266603)) (lf 3342667)) (node (node (lf 1859747) (lf 8486258964412544385052) (lf 1859747) (lf 1859747)) (node (lf 7852499029) (lf 1071955127001006092) (lf 7852499029) (lf 7852499029)) (node (lf 2007219) (lf 1062957271447371844) (lf 2007219) (lf 2007219)) (lf 102264246198330))) (node (node (node (lf 84122371432583) (lf 131956428857440) (lf 84122371432583) (lf 84122371432583)) (node (lf 417827) (lf 9150395795362336374814) (lf 417827) (lf 417827)) (node (lf 140202699579551) (lf 9395896332) (lf 140202699579551) (lf 140202699579551)) (lf 1153060609204256988)) (node (node (lf 14429642887) (lf 1135001673762045996) (lf 14429642887) (lf 14429642887)) (node (lf 8389140509) (lf 9150593961442522431532) (lf 8389140509) (lf 8389140509)) (node (lf 16443613413) (lf 140747824168986) (lf 16443613413) (lf 16443613413)) (lf 3326221)) (node (node (lf 122608365592731) (lf 8264843990133075312664) (lf 122608365592731) (lf 122608365592731)) (node (lf 745551) (lf 1008923977697722454) (lf 745551) (lf 745551)) (node (lf 139104396091621) (lf 8781532969282489057306) (lf 139104396091621) (lf 139104396091621)) (lf 3318163)) (node (node (lf 125356406571176) (lf 6862972507520915324956) (lf 125356406571176) (lf 125356406571176)) (node (lf 5839167513) (lf 15570722920) (lf 5839167513) (lf 5839167513)) (node (lf 8389566549) (lf 1153043558988234832) (lf 8389566549) (lf 8389566549)) (lf 1026904287253135384))) (node (node (node (lf 147336437276676) (lf 109961364504600) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466535) (lf 9297969753449839362088) (lf 1466535) (lf 1466535)) (node (lf 53332689952801) (lf 9445426597056309575692) (lf 53332689952801) (lf 53332689952801)) (lf 9445881521099733975230)) (node (node (lf 50031738724379) (lf 109963646206010) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 900825490267832366) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 15972810800) (lf 66527500755045) (lf 66527500755045)) (lf 3195179)) (node (node (lf 10625756950164884652056) (lf 6862999526919656341528) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1053962173398220938) (lf 1144046261780856928) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 1957999) (lf 1071944679626768416) (lf 1957999) (lf 1957999)) (lf 3309933)) (node (node (lf 57728185999369) (lf 8264979100320919928860) (lf 57728185999369) (lf 57728185999369)) (node (lf 14967087323) (lf 107764152565808) (lf 14967087323) (lf 14967087323)) (lf 974951) (lf 864777999202385950)))) (node (node (node (node (lf 286727) (lf 131953073414190) (lf 286727) (lf 286727)) (node (lf 892973) (lf 9371909845535072895004) (lf 892973) (lf 892973)) (node (lf 139103322218715) (lf 9445363544462503018504) (lf 139103322218715) (lf 139103322218715)) (lf 8523833403)) (node (node (lf 10403111059) (lf 837756401773658142) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 1117024660258488360) (lf 12416524441) (lf 12416524441)) (node (lf 1859683) (lf 990868890010124300) (lf 1859683) (lf 1859683)) (lf 141304358969537)) (node (node (lf 6241361947) (lf 138551888052348) (lf 6241361947) (lf 6241361947)) (node (lf 565315) (lf 9298276004821570879540) (lf 565315) (lf 565315)) (node (lf 9150666052579048063144) (lf 127558247841886) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3350935)) (node (node (lf 123708011454617) (lf 7895918118056491204636) (lf 123708011454617) (lf 123708011454617)) (node (lf 6107603027) (lf 1071955126732570632) (lf 6107603027) (lf 6107603027)) (node (lf 141303419347177) (lf 122052099571760) (lf 141303419347177) (lf 141303419347177)) (lf 3441023))) (node (node (node (lf 1543577607) (lf 1135012668542779456) (lf 1543577607) (lf 1543577607)) (node (lf 15973343398) (lf 1135039057962696732) (lf 15973343398) (lf 15973343398)) (node (lf 69825364418591) (lf 8117288043145546956808) (lf 69825364418591) (lf 69825364418591)) (lf 8389501021)) (node (node (lf 116560313417880) (lf 1116985076229275688) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389140539) (lf 9150449846254446313516) (lf 8389140539) (lf 8389140539)) (node (lf 13134604255219359170628) (lf 8781713105571002810380) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 9482761497348356702400)) (node (node (lf 1302559) (lf 131956831551590) (lf 1302559) (lf 1302559)) (node (lf 15503794311) (lf 1135039059975962682) (lf 15503794311) (lf 15503794311)) (node (lf 1941613) (lf 8781370839695903424538) (lf 1941613) (lf 1941613)) (lf 3260753)) (node (node (lf 15369314467) (lf 6420241642551826022428) (lf 15369314467) (lf 15369314467)) (node (lf 134705007206597) (lf 16577200160) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056403) (lf 8560280149878373056580) (lf 2056403) (lf 2056403)) (lf 116557897359444))) (node (node (node (lf 92919001391241) (lf 1144037459983581280) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466515) (lf 1080969474288910366) (lf 1466515) (lf 1466515)) (node (lf 9371954918371161129118) (lf 129751768203276) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 115457138711704186634747966)) (node (node (lf 2214797321) (lf 1008901983707070510) (lf 2214797321) (lf 2214797321)) (node (lf 8388976669) (lf 1135039059036438572) (lf 8388976669) (lf 8388976669)) (node (lf 1892455) (lf 120957017227296) (lf 1892455) (lf 1892455)) (lf 3277083)) (node (node (lf 999903581619609750) (lf 9150287705672744402968) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 876635) (lf 1135030264822464608) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 1062934181703188506) (lf 139104396091565) (lf 139104396091565)) (lf 3457381)) (node (node (lf 6912598055) (lf 9297942725255005323292) (lf 6912598055) (lf 6912598055)) (node (lf 8120967253) (lf 16577822828) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 8707863122861712195676) (lf 16712114405) (lf 16712114405)) (lf 774704907143184412))) (node (node (node (lf 95118293082253) (lf 774704907478728732) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023615) (lf 9150422822457658785832) (lf 2023615) (lf 2023615)) (node (lf 6510321697) (lf 8117288045344570212364) (lf 6510321697) (lf 6510321697)) (lf 70927023841401)) (node (node (lf 10404369013426366930962) (lf 1116994971833925690) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17114325167) (lf 1080987067548958766) (lf 17114325167) (lf 17114325167)) (node (lf 1621353597059760168) (lf 122058944790596) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3178801)) (node (node (lf 88521357631633) (lf 9297969744653746339864) (lf 88521357631633) (lf 88521357631633)) (node (lf 15906611405) (lf 1080990369707769956) (lf 15906611405) (lf 15906611405)) (node (lf 132507192090855) (lf 1153009474127659040) (lf 132507192090855) (lf 132507192090855)) (lf 3285391)) (node (node (lf 128104447402121) (lf 9150422815860589019164) (lf 128104447402121) (lf 128104447402121)) (node (lf 14967070931) (lf 135804450734128) (lf 14967070931) (lf 14967070931)) (lf 2023639) (lf 1144001176099864606)))) (node (node (node (node (lf 548899) (lf 837768496066019380) (lf 548899) (lf 548899)) (node (lf 59926672416781) (lf 9150593952646429409308) (lf 59926672416781) (lf 59926672416781)) (node (lf 139103053717661) (lf 107761266884616) (lf 139103053717661) (lf 139103053717661)) (lf 16980598971)) (node (node (lf 14295441555) (lf 1116979578671136798) (lf 14295441555) (lf 14295441555)) (node (lf 1531963) (lf 1080959579623637036) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 1152998479011381260) (lf 15772459235) (lf 15772459235)) (lf 141304224686305)) (node (node (lf 6241361933) (lf 1135023663994601556) (lf 6241361933) (lf 6241361933)) (node (lf 1459221259480481796) (lf 9298023806540972556346) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 893035) (lf 129757942218856) (lf 893035) (lf 893035)) (lf 3227973)) (node (node (lf 8265006124671624773784) (lf 9150296715071022415900) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14698602707) (lf 16577036300) (lf 14698602707) (lf 14698602707)) (node (lf 140753663541480) (lf 999920069864292400) (lf 140753663541480) (lf 140753663541480)) (lf 83572548526104))) (node (node (node (lf 1122439) (lf 16107765899) (lf 1122439) (lf 1122439)) (node (lf 35737416622125) (lf 9372080982320913285148) (lf 35737416622125) (lf 35737416622125)) (node (lf 140202833862871) (lf 990866690986868744) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719085)) (node (node (lf 10268893331) (lf 837764098355052588) (lf 10268893331) (lf 10268893331)) (node (lf 3959791645) (lf 131954818514988) (lf 3959791645) (lf 3959791645)) (node (lf 15638241507) (lf 10335158298) (lf 15638241507) (lf 15638241507)) (lf 3211529)) (node (node (lf 86441664369572614550798358) (lf 1135043455203901560) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 126457663258758) (lf 1080987068756918336) (lf 126457663258758) (lf 126457663258758)) (node (lf 1639370194860933164) (lf 999883785980215322) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3277145)) (node (node (lf 12148121769) (lf 900814493943431196) (lf 12148121769) (lf 12148121769)) (node (lf 1098999269653364932) (lf 655411) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1728691) (lf 9445777908613570691140) (lf 1728691) (lf 1728691)) (lf 16107307147))) (node (node (node (lf 756688309946753158) (lf 136355549110392) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2007221) (lf 8264916056523206393896) (lf 2007221) (lf 2007221)) (node (lf 6510338141) (lf 693631311650439180) (lf 6510338141) (lf 6510338141)) (lf 141304358887647)) (node (node (lf 10268893321) (lf 1116988374764159022) (lf 10268893321) (lf 10268893321)) (node (lf 4228341791) (lf 9372080991117006307372) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 130852622024736) (lf 131407277777123) (lf 131407277777123)) (lf 3490079)) (node (node (lf 35736342749213) (lf 6641584554839210524696) (lf 35736342749213) (lf 35736342749213)) (node (lf 1925325) (lf 8265105231896812109908) (lf 1925325) (lf 1925325)) (node (lf 130307497500845) (lf 8560280126788628873242) (lf 130307497500845) (lf 130307497500845)) (lf 3424615)) (node (node (lf 15503532199) (lf 8264952078723155656732) (lf 15503532199) (lf 15503532199)) (node (lf 1549304248956272724) (lf 17181892736) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549845) (lf 8781713149551467921500) (lf 16980549845) (lf 16980549845)) (lf 963856091493089308))) (node (node (node (lf 918828891648401546) (lf 864776900026302492) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1515577) (lf 7896161319033439420456) (lf 1515577) (lf 1515577)) (node (lf 8657838161) (lf 882782497342357516) (lf 8657838161) (lf 8657838161)) (lf 70927023808577)) (node (node (lf 120409073901723) (lf 1008911879311720512) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362477601) (lf 8264979113515059462196) (lf 4362477601) (lf 4362477601)) (node (lf 132506789404873) (lf 140750642741316) (lf 132506789404873) (lf 132506789404873)) (lf 3326257)) (node (node (lf 106113677910169) (lf 9150422813661565763608) (lf 106113677910169) (lf 106113677910169)) (node (lf 6376005711) (lf 1144050660901109880) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735759) (lf 8781641058972081029152) (lf 140203907735759) (lf 140203907735759)) (lf 3424627)) (node (node (lf 128105521160329) (lf 1080969474154692636) (lf 128105521160329) (lf 128105521160329)) (node (lf 16846119067) (lf 1071964475467087940) (lf 16846119067) (lf 16846119067)) (lf 113643749955258445950943288) (lf 1026913083346157608)))) (node (node (node (node (lf 1204363) (lf 864793392365174842) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1080989265364287516) (lf 1433647) (lf 1433647)) (node (lf 9298167940976811278492) (lf 127552476479496) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16846250171)) (node (node (lf 12147990681) (lf 810740301567524904) (lf 12147990681) (lf 12147990681)) (node (lf 138001528610971) (lf 1080962878158569516) (lf 138001528610971) (lf 138001528610971)) (node (lf 1053968771944571042) (lf 8781641047976964751372) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141303956250817)) (node (node (lf 10537361549) (lf 1144031962760986710) (lf 10537361549) (lf 10537361549)) (node (lf 116561924391109) (lf 8265105217603160948794) (lf 116561924391109) (lf 116561924391109)) (node (lf 876643) (lf 140753327095916) (lf 876643) (lf 876643)) (lf 3162443)) (node (node (lf 1335331) (lf 6862945485923151052828) (lf 1335331) (lf 1335331)) (node (lf 1744981) (lf 1112510063635562508) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 1071978764487606320) (lf 2023669) (lf 2023669)) (lf 94567664803884))) (node (node (node (lf 1188963496369373188) (lf 1026937272601968724) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369129474381430828) (lf 9371720695450234617886) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 140202699612375) (lf 84671790792716) (lf 140202699612375) (lf 140202699612375)) (lf 1153060609606975724)) (node (node (lf 10671546515) (lf 1008900884195442732) (lf 10671546515) (lf 10671546515)) (node (lf 4362510365) (lf 9371909854331165917228) (lf 4362510365) (lf 4362510365)) (node (lf 15906709733) (lf 122056126218266) (lf 15906709733) (lf 15906709733)) (lf 3195149)) (node (node (lf 122606352326811) (lf 6198808653873847435288) (lf 122606352326811) (lf 122606352326811)) (node (lf 13490495625) (lf 1117024661869101120) (lf 13490495625) (lf 13490495625)) (node (lf 132507057873069) (lf 882790194729222170) (lf 132507057873069) (lf 132507057873069)) (lf 3293533)) (node (node (lf 98967590600866) (lf 8486276978811053899804) (lf 98967590600866) (lf 98967590600866)) (node (lf 14967038103) (lf 14765416540) (lf 14967038103) (lf 14967038103)) (node (lf 8121131109) (lf 1062970465587003472) (lf 8121131109) (lf 8121131109)) (lf 139647641542782))) (node (node (node (lf 900812294652559497) (lf 1144050654123114616) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1515687) (lf 6862999535715749363752) (lf 1515687) (lf 1515687)) (node (lf 6510338129) (lf 8191048000041778364428) (lf 6510338129) (lf 6510338129)) (lf 140204578824383)) (node (node (lf 12416393353) (lf 1008905282241953844) (lf 12416393353) (lf 12416393353)) (node (lf 12953575611) (lf 9297969756748374245422) (lf 12953575611) (lf 12953575611)) (node (lf 16040911075) (lf 14764703792) (lf 16040911075) (lf 16040911075)) (lf 3326241)) (node (node (lf 53330676293663) (lf 7822194189957278826520) (lf 53330676293663) (lf 53330676293663)) (node (lf 1695883) (lf 1080989269927690336) (lf 1695883) (lf 1695883)) (node (lf 8855504637150434525356) (lf 990879885126139936) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178861)) (node (node (lf 8486285992611741450374) (lf 9297969746852769595420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241869851) (lf 1112510064575086618) (lf 6241869851) (lf 6241869851)) (lf 16443416757) (lf 131951865454620))) (node (node (node (lf 9731932296) (lf 1008892088102420508) (lf 9731932296) (lf 9731932296)) (node (lf 8120639513) (lf 9150548923247225389096) (lf 8120639513) (lf 8120639513)) (node (lf 123710025212065) (lf 1044912086343614476) (lf 123710025212065) (lf 123710025212065)) (lf 70926889394241)) (node (node (lf 8043618171440365453450) (lf 1144019868133081152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197744801) (lf 8265006135112823734324) (lf 141300197744801) (lf 141300197744801)) (node (lf 136905372803301) (lf 15838576720) (lf 136905372803301) (lf 136905372803301)) (lf 3408183)) (node (node (lf 123708011454623) (lf 1117002668952191000) (lf 123708011454623) (lf 123708011454623)) (node (lf 1958095) (lf 16577003528) (lf 1958095) (lf 1958095)) (node (lf 9372026984762366017710) (lf 9445777888822361391136) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408249)) (node (node (lf 1342130966160048162) (lf 1035937875927810076) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 53332555767837) (lf 1112511168515915868) (lf 53332555767837) (lf 53332555767837)) (lf 1153058410315284712) (lf 837764098019508268))))) (node (node (node (node (node (lf 286725) (lf 1135001673426501676) (lf 286725) (lf 286725)) (node (lf 3288702989) (lf 9298113862040845713436) (lf 3288702989) (lf 3288702989)) (node (lf 12839492372788973043740) (lf 8117197971152999383048) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8523849851)) (node (node (lf 1237139) (lf 1134992877669023772) (lf 1237139) (lf 1237139)) (node (lf 12953526441) (lf 1080989266169593896) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564941984) (lf 8560172032700990390284) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304359002337)) (node (node (lf 51129505521691) (lf 126457260146790) (lf 51129505521691) (lf 51129505521691)) (node (lf 140750441922720) (lf 9298167918430513791028) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803241) (lf 129757136912476) (lf 136905372803241) (lf 136905372803241)) (lf 3178813)) (node (node (lf 123708011454621) (lf 9150548914451132366872) (lf 123708011454621) (lf 123708011454621)) (node (lf 184724396580942) (lf 882803942382665736) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107241) (lf 1062957271447273520) (lf 132507192107241) (lf 132507192107241)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 1026926277485690944) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567662002214) (lf 9150620974244193681436) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 69825498701911) (lf 693629112627183624) (lf 69825498701911) (lf 69825498701911)) (lf 8658067565)) (node (node (lf 116558702772370) (lf 1026913083681701928) (lf 116558702772370) (lf 116558702772370)) (node (lf 4362559541) (lf 900825490133614636) (lf 4362559541) (lf 4362559541)) (node (lf 107598678076773038304280644) (lf 8707908114877520871436) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 9482770506747171569856)) (node (node (lf 121506840682637) (lf 1135030261064368224) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503843529) (lf 9371954898024021098554) (lf 15503843529) (lf 15503843529)) (node (lf 16040943843) (lf 8191075029336124031002) (lf 16040943843) (lf 16040943843)) (lf 3178833)) (node (node (lf 15235080355) (lf 1080956280014962716) (lf 15235080355) (lf 15235080355)) (node (lf 121510330785989) (lf 1153019920293822476) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056439) (lf 1071964470836330564) (lf 2056439) (lf 2056439)) (lf 105562781081664))) (node (node (node (lf 110510650499207) (lf 131956428505155) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482931) (lf 8264979101420431556638) (lf 1482931) (lf 1482931)) (node (lf 9371954918371161194702) (lf 120955675049996) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 810743600102408238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557138461) (lf 9298167914032467279916) (lf 3557138461) (lf 3557138461)) (node (lf 15906676933) (lf 10737811488) (lf 15906676933) (lf 15906676933)) (lf 3473689)) (node (node (lf 855771900802187414) (lf 8412417942723020161048) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 876623) (lf 1117010368754810966) (lf 876623) (lf 876623)) (node (lf 132507057823949) (lf 9445615755937240875034) (lf 132507057823949) (lf 132507057823949)) (lf 3514795)) (node (node (lf 1368103) (lf 900815593455075356) (lf 1368103) (lf 1368103)) (node (lf 8120967255) (lf 15838576691) (lf 8120967255) (lf 8120967255)) (node (lf 7852564565) (lf 1153049056546455632) (lf 7852564565) (lf 7852564565)) (lf 1035911486507892760))) (node (node (node (lf 147337511018500) (lf 1008889889079164952) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466519) (lf 900822191330246696) (lf 1466519) (lf 1466519)) (node (lf 70925010329633) (lf 720652909414711308) (lf 70925010329633) (lf 70925010329633)) (lf 9445881518900173848766)) (node (node (lf 10404224882845128286226) (lf 954865385248292922) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819325087) (lf 1080969475362652206) (lf 12819325087) (lf 12819325087)) (node (lf 57731273498665) (lf 17180917808) (lf 57731273498665) (lf 57731273498665)) (lf 3309867)) (node (node (lf 10625756967207516225564) (lf 7896017195049270280216) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14832738501) (lf 9298276029010826690656) (lf 14832738501) (lf 14832738501)) (node (lf 13503516619794991923246) (lf 8191237162221244547104) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342701)) (node (node (lf 10920940896786378440712) (lf 8412553052910864777244) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14832853203) (lf 12013142064) (lf 14832853203) (lf 14832853203)) (lf 2040055) (lf 1008893187278503966)))) (node (node (node (node (lf 548871) (lf 131953072824366) (lf 548871) (lf 548871)) (node (lf 7315234829) (lf 8412724189696705167388) (lf 7315234829) (lf 7315234829)) (node (lf 123709890928845) (lf 84671522357256) (lf 123709890928845) (lf 123709890928845)) (lf 17114833147)) (node (node (lf 14161240211) (lf 954849992085504030) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 1135039058768003112) (lf 16711622825) (lf 16711622825)) (node (lf 6913040483) (lf 999876089399083020) (lf 6913040483) (lf 6913040483)) (lf 141304358904001)) (node (node (lf 2214830093) (lf 139651399680126) (lf 2214830093) (lf 2214830093)) (node (lf 1613893) (lf 900825491073138746) (lf 1613893) (lf 1613893)) (node (lf 9150666052578913616040) (lf 129757271130206) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3547567)) (node (node (lf 123708011454609) (lf 8264852999531353325596) (lf 123708011454609) (lf 123708011454609)) (node (lf 14430150867) (lf 9395658764) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837160) (lf 127550328799280) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3211649))) (node (node (node (lf 2617319431) (lf 1144019867797536832) (lf 2617319431) (lf 2617319431)) (node (lf 15973466287) (lf 1144046257217454108) (lf 15973466287) (lf 15973466287)) (node (lf 105785658228184424664121374) (lf 8191075019440519381000) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768237)) (node (node (lf 1237015) (lf 1134999474738790440) (lf 1237015) (lf 1237015)) (node (lf 3959857197) (lf 9298023798844391161900) (lf 3959857197) (lf 3959857197)) (node (lf 13134604257418382426180) (lf 9445795892225754628108) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3252619)) (node (node (lf 52229017165851) (lf 136355549151352) (lf 52229017165851) (lf 52229017165851)) (node (lf 15503908999) (lf 9298276008120105762874) (lf 15503908999) (lf 15503908999)) (node (lf 68726792478821) (lf 882790193923751962) (lf 68726792478821) (lf 68726792478821)) (lf 3293521)) (node (node (lf 12148121763) (lf 6641602571436743295004) (lf 12148121763) (lf 12148121763)) (node (lf 14832804037) (lf 1466416) (lf 14832804037) (lf 14832804037)) (node (lf 2056371) (lf 8560289157077627813956) (lf 2056371) (lf 2056371)) (lf 117657408987222))) (node (node (node (lf 110511187435657) (lf 131956697292900) (lf 110511187435657) (lf 110511187435657)) (node (lf 1387172460663054386) (lf 8265105202209998159902) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 9371954918370892693662) (lf 130851279847436) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634616894)) (node (node (lf 3825410057) (lf 1026916382216585262) (lf 3825410057) (lf 3825410057)) (node (lf 11658900736126495326236) (lf 1144046258291195948) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 13208400242012188368994) (lf 122056528871456) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3293467)) (node (node (lf 999903581552459926) (lf 6641539518842936737816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1486246157188972610) (lf 131956697792612) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507057627309) (lf 1071941381092147226) (lf 132507057627309) (lf 132507057627309)) (lf 3539301)) (node (node (lf 11342766243) (lf 6862999529118679597084) (lf 11342766243) (lf 11342766243)) (node (lf 6510256153) (lf 15973376110) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 9445732885811436437596) (lf 16712114389) (lf 16712114389)) (lf 837755301926486044))) (node (node (node (lf 112711552868493) (lf 783712106733486108) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368215) (lf 9297996775047603634216) (lf 1368215) (lf 1368215)) (node (lf 70925010313297) (lf 8191075021639542636556) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841377)) (node (node (lf 102815008792731) (lf 1135009370343440442) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325151) (lf 1144046258425413678) (lf 17114325151) (lf 17114325151)) (node (lf 1621361843598311464) (lf 127556503011396) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3211569)) (node (node (lf 106113677910173) (lf 7896044216647034552344) (lf 106113677910173) (lf 106113677910173)) (node (lf 14832738445) (lf 1117024664285020260) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735787) (lf 8191345248612301635616) (lf 140203907735787) (lf 140203907735787)) (lf 3309935)) (node (node (lf 12416524425) (lf 9297996768450533867548) (lf 12416524425) (lf 12416524425)) (node (lf 16846151899) (lf 135805524607024) (lf 16846151899) (lf 16846151899)) (lf 8658034805) (lf 774711504212951080)))) (node (node (node (node (lf 1138823) (lf 1026919680415924276) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 9298167905236374257692) (lf 7315234829) (lf 7315234829)) (node (lf 9298167940976811344076) (lf 9127460872) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816747)) (node (node (lf 12147990675) (lf 1144001176435408926) (lf 12147990675) (lf 12147990675)) (node (lf 516155) (lf 6862999537914772619308) (lf 516155) (lf 516155)) (node (lf 15772475619) (lf 8191345237617185357836) (lf 15772475619) (lf 15772475619)) (lf 141304224686273)) (node (node (lf 10805813403) (lf 1144030863249358932) (lf 10805813403) (lf 10805813403)) (node (lf 11953940565910645915652) (lf 1008916280176803898) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960547) (lf 130857453863016) (lf 7449960547) (lf 7449960547)) (lf 3260741)) (node (node (lf 8265006124671624773776) (lf 9371657643955939688476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14430134419) (lf 135799081664524) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525096) (lf 1044956066809086000) (lf 140753663525096) (lf 140753663525096)) (lf 85771571781660))) (node (node (node (lf 1237127) (lf 16107765827) (lf 1237127) (lf 1237127)) (node (lf 35737416622121) (lf 7895981169550786134046) (lf 35737416622121) (lf 35737416622121)) (node (lf 123710025162911) (lf 1071931485487497224) (lf 123710025162911) (lf 123710025162911)) (lf 141304224719069)) (node (node (lf 10671562903) (lf 864785696119324716) (lf 10671562903) (lf 10671562903)) (node (lf 8389091373) (lf 9150539918246993887276) (lf 8389091373) (lf 8389091373)) (node (lf 15906676963) (lf 107762474844186) (lf 15906676963) (lf 15906676963)) (lf 3227913)) (node (node (lf 10551960982613844549654) (lf 1144050654458658936) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 126458200129670) (lf 9150593972437638709312) (lf 126458200129670) (lf 126458200129670)) (node (lf 1639378441399517228) (lf 1044919782925008922) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3178845)) (node (node (lf 15369347241) (lf 7822194192156302082076) (lf 15369347241) (lf 15369347241)) (node (lf 1761367) (lf 1466448) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 9445795923012080205892) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 16107307075))) (node (node (node (lf 900803498022609030) (lf 138554572365948) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 93696104730989123072213014) (lf 1080958479843557416) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690051153) (lf 7231817308207136849932) (lf 53332690051153) (lf 53332690051153)) (lf 141304358887615)) (node (node (lf 88520954929289) (lf 837768496401563700) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523341883) (lf 6862999539014284247086) (lf 8523341883) (lf 8523341883)) (node (lf 15638257891) (lf 140748226822176) (lf 15638257891) (lf 15638257891)) (lf 3178785)) (node (node (lf 53328528793629) (lf 6862945483724127797272) (lf 53328528793629) (lf 53328528793629)) (node (lf 1679499) (lf 9150548947436481200212) (lf 1679499) (lf 1679499)) (node (lf 139104127393965) (lf 9445723842328297963546) (lf 139104127393965) (lf 139104127393965)) (lf 3457383)) (node (node (lf 15503515811) (lf 8486313007608072929308) (lf 15503515811) (lf 15503515811)) (node (lf 1549291054145634328) (lf 98416625844250) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549813) (lf 8781713150650979549278) (lf 16980549813) (lf 16980549813)) (lf 1008892087766876188))) (node (node (node (lf 918828892453707914) (lf 109961632940060) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362543157) (lf 8265096200508301541416) (lf 4362543157) (lf 4362543157)) (node (lf 6510223393) (lf 76971183046668) (lf 6510223393) (lf 6510223393)) (lf 70927023611969)) (node (node (lf 6862900449933387776138) (lf 131954281414720) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8657575985) (lf 1080966177230372916) (lf 8657575985) (lf 8657575985)) (node (lf 132506789404841) (lf 14764703824) (lf 132506789404841) (lf 132506789404841)) (lf 3375413)) (node (node (lf 123705863954585) (lf 9297996766251510611992) (lf 123705863954585) (lf 123705863954585)) (node (lf 7449747535) (lf 1144052859924365436) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735727) (lf 9445723845626832846880) (lf 140203907735727) (lf 140203907735727)) (lf 3473779)) (node (node (lf 1044936279962468488) (lf 9298023790048298139676) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9224371956933029675162) (lf 120958292295760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303956283625) (lf 1134999474403246120)))) (node (node (node (node (lf 1335435) (lf 1026922978950807610) (lf 1335435) (lf 1335435)) (node (lf 3288719399) (lf 9150611967044938924060) (lf 3288719399) (lf 3288719399)) (node (lf 9298154428528259072156) (lf 129751499767816) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16846119099)) (node (node (lf 14295474329) (lf 837761899331797032) (lf 14295474329) (lf 14295474329)) (node (lf 104466155454618) (lf 9297969755648862617644) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876069) (lf 9445723834631716569100) (lf 1876069) (lf 1876069)) (lf 141303956119745)) (node (node (lf 14832345243) (lf 1026943870007279712) (lf 14832345243) (lf 14832345243)) (node (lf 125358017413317) (lf 8412724206189379584058) (lf 125358017413317) (lf 125358017413317)) (node (lf 1007723) (lf 140753461313646) (lf 1007723) (lf 1007723)) (lf 3195211)) (node (node (lf 319523) (lf 900812294920142876) (lf 319523) (lf 319523)) (node (lf 6241820755) (lf 1112511163147206668) (lf 6241820755) (lf 6241820755)) (node (lf 2056437) (lf 1071984262045827120) (lf 2056437) (lf 2056437)) (lf 95667176431662))) (node (node (node (lf 1188972292462395396) (lf 1026938372113596502) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1369129474381414440) (lf 6862999530218191224862) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 122610245099679) (lf 87970325725196) (lf 122610245099679) (lf 122610245099679)) (lf 1153060609606975708)) (node (node (lf 14429642899) (lf 1026915282704957484) (lf 14429642899) (lf 14429642899)) (node (lf 8389140533) (lf 8412724198492798189612) (lf 8389140533) (lf 8389140533)) (node (lf 16443580645) (lf 127553684439066) (lf 16443580645) (lf 16443580645)) (lf 3244301)) (node (node (lf 122606352326807) (lf 6862891440528599253016) (lf 122606352326807) (lf 122606352326807)) (node (lf 15638012041) (lf 1135039060378615872) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639781) (lf 8117450182627737239578) (lf 139104127639781) (lf 139104127639781)) (lf 3342685)) (node (node (lf 125355869667490) (lf 1080958479038251036) (lf 125355869667490) (lf 125355869667490)) (node (lf 1108007568553951382) (lf 16577691740) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131093) (lf 1071977664975962192) (lf 8121131093) (lf 8121131093)) (lf 702645114081869848))) (node (node (node (lf 1155211) (lf 1144052853146370172) (lf 1155211) (lf 1155211)) (node (lf 1515671) (lf 8486313014205142695976) (lf 1515671) (lf 1515671)) (node (lf 8657838175) (lf 8559982881516640485388) (lf 8657838175) (lf 8657838175)) (lf 140203773386943)) (node (node (lf 101715631349897) (lf 131953476108340) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575599) (lf 900822191732899886) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 14898937904) (lf 16040911015) (lf 16040911015)) (lf 3457321)) (node (node (lf 35736342732825) (lf 1080958478769815576) (lf 35736342732825) (lf 35736342732825)) (node (lf 1925339) (lf 9298185957018279116896) (lf 1925339) (lf 1925339)) (node (lf 9298240007368015970476) (lf 999887084515098656) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195245)) (node (node (lf 1384489) (lf 7084387479601361141788) (lf 1384489) (lf 1384489)) (node (lf 6376087579) (lf 1112511164086730778) (lf 6376087579) (lf 6376087579)) (lf 9298276040562678857908) (lf 1116978478823964700))) (node (node (node (lf 10738606220) (lf 1026906486611935260) (lf 10738606220) (lf 10738606220)) (node (lf 12953526453) (lf 8486511172588747358248) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490593) (lf 1062926485121531916) (lf 141302345490593) (lf 141302345490593)) (lf 70926620958785)) (node (node (lf 8043618172539877081226) (lf 116561655496788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695649) (lf 1080969475765305396) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789388489) (lf 15972810832) (lf 132506789388489) (lf 132506789388489)) (lf 3424567)) (node (node (lf 88521223381137) (lf 7896161310237346398232) (lf 88521223381137) (lf 88521223381137)) (node (lf 16040845519) (lf 806229004821676040) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 8781713116566119088160) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3449251)) (node (node (lf 1342130966965370924) (lf 131954818383900) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 68725718556701) (lf 1071977669606621276) (lf 68725718556701) (lf 68725718556701)) (lf 9445854497302812360888) (lf 864785695783780396))))) (node (node (node (node (node (lf 548869) (lf 864786795295408174) (lf 548869) (lf 548869)) (node (lf 7315267629) (lf 8265105201110486532124) (lf 7315267629) (lf 7315267629)) (node (lf 12839492374438441811996) (lf 8190984947447971807240) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8389615675)) (node (node (lf 1269907) (lf 1144000076923781148) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 1080990365681238056) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668512) (lf 8707745985290935238668) (lf 140752589668512) (lf 140752589668512)) (lf 141304359002305)) (node (node (lf 1946378253) (lf 16107765904) (lf 1946378253) (lf 1946378253)) (node (lf 1153027620231119008) (lf 9150620987438333214772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789159081) (lf 130856648556636) (lf 132506789159081) (lf 132506789159081)) (lf 3277117)) (node (node (lf 106113677861009) (lf 9150593950447406153752) (lf 106113677861009) (lf 106113677861009)) (node (lf 184724396580942) (lf 98415418146824) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 1071964470836232240) (lf 141303419363565) (lf 141303419363565)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 131954281373760) (lf 4630618117) (lf 4630618117)) (node (lf 12752117926) (lf 9298194926834138529820) (lf 12752117926) (lf 12752117926)) (node (lf 53332690001951) (lf 8117261021547782684680) (lf 53332690001951) (lf 53332690001951)) (lf 8658067549)) (node (node (lf 116560313385106) (lf 1035920282936459304) (lf 116560313385106) (lf 116560313385106)) (node (lf 4362559533) (lf 8265006130714777223212) (lf 4362559533) (lf 4362559533)) (node (lf 13134604257418583777378) (lf 8781695091172493295628) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9482770506746634698944)) (node (node (lf 14832345229) (lf 1144037460319125600) (lf 14832345229) (lf 14832345229)) (node (lf 15503909065) (lf 9150611983537613340730) (lf 15503909065) (lf 15503909065)) (node (lf 16846282987) (lf 8560009910810986151962) (lf 16846282987) (lf 16846282987)) (lf 3211601)) (node (node (lf 11611218083) (lf 9150341751067296202780) (lf 11611218083) (lf 11611218083)) (node (lf 14832804051) (lf 12013748250) (lf 14832804051) (lf 14832804051)) (node (lf 2023635) (lf 1153029265336959044) (lf 2023635) (lf 2023635)) (lf 13422952587))) (node (node (node (lf 92919001325703) (lf 1117015862219309152) (lf 92919001325703) (lf 92919001325703)) (node (lf 1532083) (lf 8412553054010376405022) (lf 1532083) (lf 1532083)) (node (lf 8265145767599913156766) (lf 122055186694156) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023824991)) (node (node (lf 1253401) (lf 837765197866680366) (lf 1253401) (lf 1253401)) (node (lf 8389042221) (lf 9371954890327439704108) (lf 8389042221) (lf 8389042221)) (node (lf 16443547845) (lf 107762877497376) (lf 16443547845) (lf 16443547845)) (lf 3162395)) (node (node (lf 999887088878043286) (lf 8486204919017992585240) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 745539) (lf 131956429357152) (lf 745539) (lf 745539)) (node (lf 132507057823917) (lf 990876586591518746) (lf 132507057823917) (lf 132507057823917)) (lf 3375461)) (node (node (lf 3154452519) (lf 8264925057125391384604) (lf 3154452519) (lf 3154452519)) (node (lf 6510272537) (lf 15839158380) (lf 6510272537) (lf 6510272537)) (node (lf 7852564533) (lf 1153051255569743952) (lf 7852564533) (lf 7852564533)) (lf 711654512359882780))) (node (node (node (lf 147337511141389) (lf 131951597060120) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564839) (lf 8264979106917989695528) (lf 1564839) (lf 1564839)) (node (lf 6510321745) (lf 7231844329804901122060) (lf 6510321745) (lf 6510321745)) (lf 9408965512754617893054)) (node (node (lf 10404368998033204142098) (lf 1008908580776837178) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 17114325179) (lf 131954818531374) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 13153992772) (lf 66527500754985) (lf 66527500754985)) (lf 3326251)) (node (node (lf 10625756967207516209176) (lf 8412526029114077249560) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15906480325) (lf 9372063005305799114848) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538449985582) (lf 990879885126402080) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3162479)) (node (node (lf 11342766217) (lf 8486340029205837201436) (lf 11342766217) (lf 11342766217)) (node (lf 16846135515) (lf 16576544816) (lf 16846135515) (lf 16846135515)) (lf 2089207) (lf 1116979578335592478)))) (node (node (node (node (lf 286739) (lf 1116988374428614702) (lf 286739) (lf 286739)) (node (lf 3288702989) (lf 8486511165991677591580) (lf 3288702989) (lf 3288702989)) (node (lf 139103322218709) (lf 87970057289736) (lf 139103322218709) (lf 139103322218709)) (lf 16980599019)) (node (node (lf 10537345171) (lf 963857191340261406) (lf 10537345171) (lf 10537345171)) (node (lf 16711622809) (lf 9298275998224501112872) (lf 16711622809) (lf 16711622809)) (node (lf 7181475939) (lf 1044912086343876620) (lf 7181475939) (lf 7181475939)) (lf 141304224751841)) (node (node (lf 51129505521677) (lf 1008922874427998292) (lf 51129505521677) (lf 51129505521677)) (node (lf 1459221260487139394) (lf 8265006138411358617658) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925227) (lf 130856782774366) (lf 1925227) (lf 1925227)) (lf 3178821)) (node (node (lf 7084274890716363292816) (lf 8412426952121298173980) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14698586323) (lf 12013633548) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990184) (lf 129749620490288) (lf 132507124990184) (lf 132507124990184)) (lf 3277185))) (node (node (node (lf 10134560903) (lf 123158725222496) (lf 10134560903) (lf 10134560903)) (node (lf 130854635823270) (lf 9298275991627431346204) (lf 130854635823270) (lf 130854635823270)) (node (lf 123710025195735) (lf 990866690986606600) (lf 123710025195735) (lf 123710025195735)) (lf 141304224768221)) (node (node (lf 2080579607) (lf 783720902826508332) (lf 2080579607) (lf 2080579607)) (node (lf 3959857181) (lf 9371810775139363586092) (lf 3959857181) (lf 3959857181)) (node (lf 13134604257418583777348) (lf 9445804899425009385484) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3318163)) (node (node (lf 52229017165847) (lf 138554572406908) (lf 52229017165847) (lf 52229017165847)) (node (lf 126458200178888) (lf 131954818678848) (lf 126458200178888) (lf 126458200178888)) (node (lf 68726792429613) (lf 84667764441114) (lf 68726792429613) (lf 68726792429613)) (lf 3342673)) (node (node (lf 15369347235) (lf 6862963500321660567580) (lf 15369347235) (lf 15369347235)) (node (lf 16443482325) (lf 2023472) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 8707863109667572662340) (lf 1859795) (lf 1859795)) (lf 123154967126112))) (node (node (node (lf 110512261177481) (lf 1117018061242564708) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515701) (lf 8486511167091189219358) (lf 1515701) (lf 1515701)) (node (lf 9371950412022486253726) (lf 140746884644876) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711701987074490430)) (node (node (lf 10330428900450345598984) (lf 1035923581471342638) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564735) (lf 9298276000423524368428) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 127554087092256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326235)) (node (node (lf 1318945) (lf 6862900447727854010392) (lf 1318945) (lf 1318945)) (node (lf 1695949) (lf 136355549610104) (lf 1695949) (lf 1695949)) (node (lf 139104127590605) (lf 1153006175592775706) (lf 139104127590605) (lf 139104127590605)) (lf 3359079)) (node (node (lf 11745435815) (lf 7084360458003596869660) (lf 11745435815) (lf 11745435815)) (node (lf 8120868889) (lf 16577839214) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 8707908158857985982556) (lf 16712114357) (lf 16712114357)) (lf 109961632899100))) (node (node (node (lf 774704907479523466) (lf 810733704497758236) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 2023591) (lf 1080969474959999016) (lf 2023591) (lf 2023591)) (node (lf 53332555735073) (lf 8707583855704349605900) (lf 53332555735073) (lf 53332555735073)) (lf 70927023841345)) (node (node (lf 120407194837147) (lf 1144016569598197818) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371810785588751483038) (lf 7084387492795500675124) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 132506789404901) (lf 129755526299716) (lf 132506789404901) (lf 132506789404901)) (lf 3244337)) (node (node (lf 123705863954589) (lf 8412553050711841521688) (lf 123705863954589) (lf 123705863954589)) (node (lf 15906480269) (lf 1117024664419237990) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735783) (lf 8560280130087163756576) (lf 140203907735783) (lf 140203907735783)) (lf 3482023)) (node (node (lf 15637881001) (lf 900825489059872796) (lf 15637881001) (lf 15637881001)) (node (lf 14967070875) (lf 130853897093168) (lf 14967070875) (lf 14967070875)) (lf 8658034793) (lf 783718703467708456)))) (node (node (node (node (lf 1204359) (lf 131953476067380) (lf 1204359) (lf 1204359)) (node (lf 15906218125) (lf 9371954881531346681884) (lf 15906218125) (lf 15906218125)) (node (lf 8265136760400524181660) (lf 120955406614536) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17114816731)) (node (node (lf 14295474323) (lf 774711504548495400) (lf 14295474323) (lf 14295474323)) (node (lf 483355) (lf 7084360466799689891884) (lf 483355) (lf 483355)) (node (lf 15504007331) (lf 8560280119092047478796) (lf 15504007331) (lf 15504007331)) (lf 141304224555201)) (node (node (lf 88521223397517) (lf 1008923973939626070) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840344261) (lf 1117002671233892410) (lf 125907840344261) (lf 125907840344261)) (node (lf 8255299691) (lf 140753058660456) (lf 8255299691) (lf 8255299691)) (lf 3293509)) (node (node (lf 8265006124671624741008) (lf 6346436651858344083484) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14698569875) (lf 98415686582284) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 1062970465587003440) (lf 958563) (lf 958563)) (lf 86871083409438))) (node (node (node (lf 1368199) (lf 136352864755832) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 8264916051025648255006) (lf 35737416605737) (lf 35737416605737)) (node (lf 123710025097375) (lf 8707854069482969071624) (lf 123710025097375) (lf 123710025097375)) (lf 141304224653533)) (node (node (lf 10268893319) (lf 109962706681900) (lf 10268893319) (lf 10268893319)) (node (lf 8389091357) (lf 8265105209906579554348) (lf 8389091357) (lf 8389091357)) (node (lf 15369789637) (lf 10335420442) (lf 15369789637) (lf 15369789637)) (lf 3326217)) (node (node (lf 88521357615255) (lf 1144052853481914492) (lf 88521357615255) (lf 88521357615255)) (node (lf 126458200178822) (lf 9298167925027583557696) (lf 126458200178822) (lf 126458200178822)) (node (lf 13429788191944845590572) (lf 1062934181702926362) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195229)) (node (node (lf 15369412777) (lf 8264916049926136627228) (lf 15369412777) (lf 15369412777)) (node (lf 14967038163) (lf 974928) (lf 14967038163) (lf 14967038163)) (node (lf 2007157) (lf 9445804930211334963268) (lf 2007157) (lf 2007157)) (lf 136349106659448))) (node (node (node (lf 900812294115631238) (lf 139654083993726) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1515699) (lf 6641611585233067819048) (lf 1515699) (lf 1515699)) (node (lf 70925010329693) (lf 693631313797922828) (lf 70925010329693) (lf 70925010329693)) (lf 141304358756543)) (node (node (lf 10805780617) (lf 864790094165835828) (lf 10805780617) (lf 10805780617)) (node (lf 4228243487) (lf 900818893197967406) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 13153894448) (lf 16040927463) (lf 16040927463)) (lf 3211553)) (node (node (lf 35736342749209) (lf 8486258962213521129496) (lf 35736342749209) (lf 35736342749209)) (node (lf 1794255) (lf 9150593983432754987092) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167116) (lf 882793492458635296) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539303)) (node (node (lf 11745419399) (lf 1080962877084827676) (lf 11745419399) (lf 11745419399)) (node (lf 1794139) (lf 135800021188634) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 9445804944504986124382) (lf 16443547861) (lf 16443547861)) (lf 1026906486276390940))) (node (node (node (lf 88520417976457) (lf 954848892573876252) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639541) (lf 9150539916047970631720) (lf 8120639541) (lf 8120639541)) (node (lf 70925010214945) (lf 990868890009862156) (lf 70925010214945) (lf 70925010214945)) (lf 70926889590881)) (node (node (lf 8043492070650799079562) (lf 1116998270368809024) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8657575969) (lf 9150422829054728552500) (lf 8657575969) (lf 8657575969)) (node (lf 136904835915977) (lf 14898937936) (lf 136904835915977) (lf 136904835915977)) (lf 3391797)) (node (node (lf 106113677910161) (lf 963880281621315608) (lf 106113677910161) (lf 106113677910161)) (node (lf 7449862223) (lf 806221308240166920) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 8781650066171335786528) (lf 140203773452463) (lf 140203773452463)) (lf 3252619)) (node (node (lf 3959808045) (lf 954873082634993692) (lf 3959808045) (lf 3959808045)) (node (lf 1810525) (lf 135805256138832) (lf 1810525) (lf 1810525)) (lf 136905641238713) (lf 783720902490964012)))) (node (node (node (node (lf 1335443) (lf 1116994971498381370) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 9298185919634883772444) (lf 4228259887) (lf 4228259887)) (node (lf 9298167940976408625308) (lf 130851011411976) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9372081034554964132026)) (node (node (lf 14295670937) (lf 864783497096069160) (lf 14295670937) (lf 14295670937)) (node (lf 137451705688242) (lf 7084387488397454164012) (lf 137451705688242) (lf 137451705688242)) (node (lf 59930430972003) (lf 8560289126291302236172) (lf 59930430972003) (lf 59930430972003)) (lf 141303419248833)) (node (node (lf 121506572230797) (lf 1035951069262037088) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554284229) (lf 8486511182484352008250) (lf 125358554284229) (lf 125358554284229)) (node (lf 16040960235) (lf 720660605996105754) (lf 16040960235) (lf 16040960235)) (lf 3260747)) (node (node (lf 811043) (lf 8264898035527627112476) (lf 811043) (lf 811043)) (node (lf 5704933445) (lf 1112516660705427468) (lf 5704933445) (lf 5704933445)) (node (lf 2007267) (lf 1071986461069115440) (lf 2007267) (lf 2007267)) (lf 95667175841838))) (node (node (node (lf 1188972293469052934) (lf 1026943869671735392) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 434227) (lf 8264952079822667284510) (lf 434227) (lf 434227)) (node (lf 140202699612319) (lf 9395634188) (lf 140202699612319) (lf 140202699612319)) (lf 1153060609606910172)) (node (node (lf 10671546503) (lf 131952939237420) (lf 10671546503) (lf 10671546503)) (node (lf 4362444829) (lf 8486511174787770613804) (lf 4362444829) (lf 4362444829)) (node (lf 15638241477) (lf 129752707727386) (lf 15638241477) (lf 15638241477)) (lf 3260685)) (node (node (lf 122608365609119) (lf 900805697581842456) (lf 122608365609119) (lf 122608365609119)) (node (lf 128106595131529) (lf 1144046259633373248) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900350637) (lf 8560172040397571784730) (lf 130307900350637) (lf 130307900350637)) (lf 3162463)) (node (node (lf 125356406538402) (lf 9150359765465805717532) (lf 125356406538402) (lf 125356406538402)) (node (lf 6510272597) (lf 14899634270) (lf 6510272597) (lf 6510272597)) (node (lf 8121131061) (lf 1153042459476590672) (lf 8121131061) (lf 8121131061)) (lf 109961364463640))) (node (node (node (lf 1269899) (lf 702645114417414168) (lf 1269899) (lf 1269899)) (node (lf 2023609) (lf 1080962877890134056) (lf 2023609) (lf 2023609)) (node (lf 6510338081) (lf 8707556834106585333772) (lf 6510338081) (lf 6510338081)) (lf 9445881521099734106334)) (node (node (lf 828750302635278472) (lf 1135006071808557108) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953575583) (lf 8264979110216524578862) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 15570108464) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522857)) (node (node (lf 53330676293661) (lf 9150359763266782461976) (lf 53330676293661) (lf 53330676293661)) (node (lf 1794187) (lf 1117024664016584800) (lf 1794187) (lf 1794187)) (node (lf 9298226494919463764140) (lf 1044923081459892256) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244397)) (node (node (lf 31339370061833) (lf 900822190524940316) (lf 31339370061833) (lf 31339370061833)) (node (lf 6107586587) (lf 1112516661644951578) (lf 6107586587) (lf 6107586587)) (lf 991351) (lf 1134992877333479452))) (node (node (node (lf 10738606216) (lf 1035913685866692636) (lf 10738606216) (lf 10738606216)) (node (lf 12416622761) (lf 1080987067146305576) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474209) (lf 1071933684510490636) (lf 141302345474209) (lf 141302345474209)) (lf 14167680482238421270592)) (node (node (lf 1286173) (lf 117661167124566) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 9298023803242437673012) (lf 106115624272032) (lf 106115624272032)) (node (lf 132506789388457) (lf 17180917840) (lf 132506789388457) (lf 132506789388457)) (lf 3473719)) (node (node (lf 106113677893785) (lf 8265096191712208519192) (lf 106113677893785) (lf 106113677893785)) (node (lf 184724396580942) (lf 1112473779482869768) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762365821102) (lf 107757508788272) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3539321)) (node (node (lf 1342130966965354530) (lf 1117002669220626460) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12839492374438441861204) (lf 1112516666208354398) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1153058410315284664) (lf 1008900883859898412))))))
set_option maxRecDepth 524288 in
private def p28402 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e43c48e9482af19a47468e7682a7056c0ac81530fca055c208882a82af33940ac814f06be0d6c3f58ea1089e055c74087ba82af053c3398e810bd6055c3db8e8d0f711fae0a787eb0fd219cc3f385e51d1a398a3f2c15319ca056c1af835b08963a843f287e30cea1faa0a9c15b06be0d6c0a9844b0f59054e0a7805f00ba01f43d6815308f204a2731c05d00fa055a0adc159029e01740ad8e6300fa1ee4342841082b7053c02e807d02b510460a7805d00fa10442444e8d851e38024c0c05f05be0586060814482bb1f5433687e082b726043d2415982ba053c02e807d0f5e056c0b081590f250586754809d02c11eb60a7805f028e3a8a0acc05d029e01f402f81591d1a0b7c0a280c1078e1eb2754c05d029e01f40ae862106be0d543ca841b0f1105860ae805d029e01f43d7862106be0d5420a87ab07f211d46c4415b82ba01740a7807d0f5e1e940ad815f82c2057c3c98e959d2a1e520aec14f00ba05747528ea9029e0c12757c07d0f293ab61e487ac9d5305740a7805d1d523a923c4c05f00ba1e246298eab821e34c2754c69f029e0174753c07d0f653a9603e87a49d3f017c281c25d04b20512183c05f060d057674f8503029e017c02e807d1d1a3a943c9815d02521e52752c05f029e02d40a282e505561e8a3c4c101020a31da3c3c7890f0d3a7e28182f1029e017c02e812b00fa04a40a94503829e017474f8ea508f201f467281570cde19e43d987bb0f6e179c53a85030f4d3a9674f8ea39d423a360a7805d1d193a8666e805f025a32ca74fc14f00be0174731814708f201f4672866f0f7520a60a488289d3b179414685fc9d3706141824e9983020c1274bce8300c93a5602f80b5013605143d082e505be1e8c749c2a50f491c463c187109d2338a41894e8f80ba01ea746c07d0f2d0c1e16f830704ba0512745cdf30d713a1618580271d0a018a540c50915013a261e887929d0f0c2c0328e8586223a0e361870b0e313a0602e807c9cff1cfc3c087249303053c02f801d002a0d6c0ad814708860bb40a289810f5e05843c9415b8f2e056c3d741578f2e055c3c94e7d80ba013c03d4e7b85d2089a208c41102a71e540a987969cf3017461e4c238212308a73bc7a50f6e19cc3dd4e7185ba39c236ec5e5051a1b7273ac5e50a0217f2739c5e50db9212e12082d301c2177c13d80af109539c60e782269cdf16ac31e4e6d85d615f2421c84310a619f441348498ba22122710c28514f70b841804823904629ea42bc8430ce2215a425c13304aa388436848239046212a735c7d50cee1f7a408c67910211fd63fa86790fe1379e1738de69cd3179c306865e82a7054c3d24e678822061402f805d0251215642a8679104d39963dc86790f49398e02f8439028d379e02f82471bcd396602e8219003a3962425c82d0cfa212a730c5d10c79208e33886731045397e27e85949cbb15d41154e5b80be39461238e509cb3151c0df48498a8618ea0a4c149109219e441141498cee19f44154147828e09a40a44e578d761b5e3c186d69a4b0a5c6924e558baa18f240fc297103d394e24884c89ca30b6c14e47558ede1d52727c5e50b9e0a0c2fe46f78f0a1bda37cc6190cc51bd637a824c8d631ac437c82548e9f1e243a746dd8b9217f2362c6dd0ede1b126f4c60d0b69257e062827090b7091c6f4481985720b0440c485990b2216c33788288cf719ec42c422d841a144c29a422b8456099c116495b92be0f2c4ad4e4d8342076a725c3e901ed190e09c813701f6091c14f85a504e118fe321859d0c7d392612386130545391e2f580b9071a0ef2722c5e50b962612721c247053939062f28e4094e7174c32044978bca29ca0eac5e903aa125c26f4309861234242338cfe861311cc2348cf4860b0c2412c83049c830a342e686009c7f2cec5b8866f16e538f60918e3b875a105a038c12500e138e62eb84c89c6f0a2c0fa4e35824238ce02e80709c6319543544e2f9c2a128c3acc71709d61abe35787589c5b017410b836f00e538ae7098e151c531d7c389c7770e25389e14281f51c4b099c1804e2386da049c03846e98512180a112c22504aa1ba4710c77d0df9387e2f28a809c3b01741b4807295030a343014a7b90b6211c33a882894f317ac2b68363072610ec30b83bd04d2198a53bc59d0b560eca4c3c24b017637aa4c2c28d0c01260605a80b3088e25fe1af8020877f25fc4c08985077e261a53ac28f0c0529ce14786009307260c53d8a81077e29da4c1c98314f20f0453a4983878a0f2c539497f92fa260c1e0897e92fb0f141e5897c9c37172c2fd4e198182110c17683bd0b56198a70bc6bb0f061bb2370c7810dc1385618584a3004a0c4a356c0650d7a1ab438983129c27128c299430384fa0c0a708c6bf1c1f1dac39c4e0d871e16d2372c6af0dc9382e06b80a29c130fac2da4e078c7216d2371c7830dc538161f783629c07146411081fa9c0317242ff4dff850e0c1a6fec5130a651bd612a86f50f121be26fdc6e10f021ae26fcc1f100ad37be176860d1bdd37de1a281fa9beb03541384df38f021b1a6f8c7630e861b026f7c5e708721a143314ded86fa16026f5c5e903a609c26f4c2e71bcf18641504de5835600826f1c36906393786143818701bd2dbe5b784e51515377e0e984de9bbb02e41de4ddb891a133a6ecc1a70041) (q (ReplayFast.packedGroup 6 0x3162628cd230226042c6284d2398d6041c6914eed868a0d0c3158eec9ebb0bcc47a4f5b91f623cc33888f69eb3091c1504f5784ba0bfa7aac6250c5634220b0c2e902c13d4e179823a9dc33b9477047538efa1d4a379c70b0de50a1e0ca8191050e0c027a8c24f03753d3e1c685b49ddb3bb429a47718ee216627a4cf4901d53d3608d808701513d2e00c81bc8e8b00640dd46d38e8a1b4a7a4c00f03fd3d1e00281fe9e8b040c62b4f43804e128c3564f4188d6100279fc6590b693cf6065800082c70404096845f0196058a79dcef90e4d3b167628e128ebb1d743c187269e73043c76746d5804e01067668064807f0d9436a40018082000401f4f3782263cd61d08e849c4701747114e919c26128c7484f33875a0c8236ac6d508293cc635f86d902cd1b561d583a51e5d0a7e123829e8d8f1b1c3c086d49e570f8c79547e587c61f9236dc70b0db53cbe1b18f2d8a4e14942da4f2b824e106a794c2f302c93c9e091841a9e4b09f417f4f23840e14d2790c123082d3c7e0f0803c9e3b01741b680709e37031c0524ebf88fa3afa78cc65d08953c5e2cf85a90c813c56329857e9e2717243204f1188f638f61b28e3c9e1f184c14f4f0d850e0bfa785c45708053c2614283009e0f1b843ad4f0581b609c2781c0d700a93c0610c88be8e0f1d84166876b0e0d1b0e38586c29dff035c0524efd820e019a36cc76b0db13bee376823a9df31e0c39b4ef78216119c2014ef58ea61df43c54ef3852e23b2778c7271ddf11d41c44ec58eba1e0c7624eed8ec2383c2014eeb88a20e22774c34504360a5c0fe4ee787c6112a772c3e30ca611e42254ee188f63b82771c47707113b861b6812507c6112c20b841b0cb23b7e2e9863a9dbb04442014edb86d23b6625f831c9daf017c0438e4a9dab1d743c187271da13b4e0118ec29da311cc1c44ecf80ce3b36361870b0e5e0e22765c02300c93b261c4823d1d8f1bc43964ec58e4e0e22761c3451d613b062f585e7089d3af61a8834f1d6717ac2f384449ccf07b402c47598eb20c4a6edc0630d721aec3c087830d8e1acc073800900790c2673383651bb60c22733c4731bb633ca2fbc5f70b693806011803c8d971dac3654ddb88ea3af47338ddb1c020dd476084671d653b061b2845106a20d3c329844b08ce3b0c0838ec09d87332c09d8cb89d830d0c1a7835108a2194c225812b06ca119c7608d049d7b399c6ed80611c020dd41a1845106a20d3c1b883f71d6633bc3298475042a112c663812b027632d40838ebc9d83085475ec0670d721e04363829701d1376e6ed836506da3102633c47518cd376e75e83691bb53afe329844a9d7b119c6224ebb80660cec1994eb9844e160a75bc28f00a53ad61a9834f0b12135c2bc4eb399e20d946834eb19d120192733ce671cc93ab63158215022614d46f880669d5314d4751c7630e753a8617d82fd04e13a7e1aa8e95849609240104e899be214d2740c46708ea35b2733c3651ccd39ae2338c949ccf0dcc2338d009b93119c6e44e6586e633aa731c6210a6938061b583671bb7119c67446f18e861bc269acd351bb6116c2338dcc9bb734d46df84531b8534d622e847308d236e2540cdeb04e20ccc19a81cd06b60de40108395077926061b283ad063521760e48dda90b311bc1c447638e861d8a42ac36900e9113614580de889311341ab8448905b0d641ae84468adb15cc2b68362905702f41de46f98bce0b9c37c46638bce198a414c6130c750a76123829d035a1fae043802082b3091c0ac47e990b21fa4415866b10591fa6339867910b91f8e42a88528cf71f8c0a4c829029219ec42347e798ca04246ad47e38fc605e473287b68fc71f8c3f486790fcd1f9623d841a8fc301943e6c6c30e161cbc1c147238e460d323e3c30b004e0e0418887898e221c9a347c02700ca17fe1c0815d8d861c2c397415985ca0a720a9c35f06aa01740a98159031a060420d815d0bfe042c0838c768bff017c02e868e82bb396c0a9815902ee061c0c0818d0faa1ef43e6815d19ca17fc34583d10fb917fe3e387d506be017c1ad844b0fc210a414b8d3282bb1f7c334878902ba0a2453d415f8bca17fa0acc1530f72057c3dc815919ca1ebc3d6866d051229ec3dd47cb8bca2a0235ac7770d691eb63db86770f5d1e2673587dc8c071794301468f98a6044c6984307860e1f3415a87ca860f0adc16587fa82b3054c72d836106aa01743dc87a302b205b43cb82b1056a1e843cd82190372155c34d87b70d1e0c1a0acc1590f711a3e0af87af1cb61e8c070879502fe3a22183c7b906c20d5402f805d05620ad43d0879b043206cc0dc87990aae1ec42c584e91a69057e72d87a3030a056615b879482ab089c0ec857882a733140ac815f0f72054c0a7830502aa054c0a7868702b61eb20aac15f02b21ee40aa815f02a6053c34b83070f2d05560af8153029e3a843f2868f02aa1e243d7847906091f96750815f02a605643f2814f02b61ee434383048fcb057c0a981591cce1ee2347c79502bf053c740415b86be0d6c22589810889055e3c1875c82a7053c0a9815700ba01f40a787af02be1e920abc14f00ba01f40ac87b902ae054c02f814f028e10d474f815b0fca339434787b71d5a1e4a3f2c6691cee10462f28e0082af056c0a9814f00be02d40a281590f7209ac0a3815719ca) (ReplayFast.packedGroup 6 0xcfc81150858e021d6c299508386f63cba840c513040e07ea825c0fb209603da83fc2770be5186620d84170ba6183c2da42e78c320b9c330507d85ca03ea83dc4bf037d3d061d08f409fc30cec4c041f38d7a0e6c7f041eb83d607ca7ccc0db1f3141e62898e12a0ef0f7483ac3770e0141ce8198068a0e30e9c818506f8016380a836c11d20d7021c07d506986c603ec30d829ea0cf0224832c3b70731418e0d88020a0c304b41ee80e6a0bf0d441f983f120bb3ecc190505b803206fa725c11d1c95416603e8054a0af034c1385055806e09c2829c2e5053d41462888532a09f147c702c05f1c09413620e80fb20970b94386504986760eb405280a9016a411e14080dea08b40cc0315043841a1df23c2c37b0f09410622b83fea07f0dbc10b8074a07b147c7c9501f8b9e407a81dc41b02721c3281cc05f010e028c0d48020a06f028c2ed80a4a06b11fc20d50339d060c4a818c523205f14842da502786d6409a816c2050a323b2c815c6c30e45381e1b583630836148c70344b989723cca814c36706c5409e2ad855f0c6e164a812c5af07793c6e188803b07363c6a811c36709720c727fec3671ff93c3e28f837b0b0a3c3a810c1a309aa126a80fc28302bd407604483989ecf3b2c7b38e00a0373d9480cc20500c9405e1f885b4a02b1d443a484a6a02718e47b88362a02306f400f80a4a01f1464380500d840a3b2a805c4c51e6540261f685b4a00f07b402950058c6616d2801c36b200318dc2ab4fff86ce0cec7fec4c5063937ee6fd8e029ff7035c7f14ff98d7201a27fbc4c506413fd635586a90c1a199a7f9c2e70c32199a3a5c49109bd1c7e253874b0e3d1d56341863c8dff1d5437f4ff1871a0ef27f7c51f0b0a156a7f6c3db01d537d606e8df49fd70eec0624fd387b23f4a7f4c6c300c513061b384c10abe174c1904fe78ba618f27f2c6531d693f8e19d803300a93f8638983109f8f16243ba86531f8d3f7e32984449fbb18741504fdb817602fc0104fd986d238d27ebc36d00e93f5626b832e9fa7114c2004e0586fa38127e8c6230a693f3e72383309dc30df47704fcd9f0e014a7e5c6e70e453f261b48e329f8f0d742bc4fc58212019a269c1a309a53f0e08a8fa69f831ae40334fbf804e3ef61d083109f7706840104fb9875216d27dbc5350696100a7dac1151c953ece25b84c70b693ec61f787749f5f194c3534fad80660cec02b4fab9be60f6c07580110e013ea606b81969f4f021c07b4fa58046018a7d1c0d700a53cce1b28f329f43009c1884f9f8a261c027a1c33913013c661bd8f0f89ae15f2772c2131d953afe06880d904e13a361bd833089a712cc269849a9ceb08845494e4b810e029253cc3ad06ca38f47cb832112fb0f941f384b70b6921760f8805890971864173829e8f23007c051478f843221aa3c2c4d706651e0e1b2831c8c87017c321475986161d623c0c57314f11df61858f428eef084c769415182a2212a3bac37d1d7d1dce1be8f188ee3178c42e476f87a225f2268c5e309a113362f184cc899f178c267431186160c4218ac30b06290c3e185830e86270c2c18945f38bbe17ca326c5e10c99193e2f0864e8c971784325424d847e0932386c2471e1d1c2e1be8ee48dbf1c3436f45998efa166237ec77d0df91b9e38586e68d9f1c2c367471d8f061c723a5c76f0e951dae3c287708e931e143a447438e861e42384c7430e111d9e3b5878e8e671dac39947318eee1cc2380c7810e011cfe3c087668e431e0439f45998ee6166238fc7750b310d3638f834c8e3b1c741a6471b8e420d32380c71b0699095638082548dff1bfc12a46fd8dfa095237dc6fb04a921562f28e8c9057017442a4395872a20aa146c28d1ce938863468e209c8b017c7254e198bce386253ac5e514e9386e2f28e1a8dd3179437449858bca261207cc05f01f103d602f80f481f7017c07d40fd80be03f232fc5e70cbd0a8e12382a28ccf179c33346618bce198207bc05f01ed01d602e807480df017403746018bca18022fec5e50bf917ee2f285fa8ccb179c3324ddf8bd2377a26fc5e909bd01ce02e80729bbb17ac6ee43bd8bd60ef2280c5011c893e761cd84169f3709c406c8f99849e028a7cbc36507563e5626383209f270dec1b14f7187ce3dc27c8c5ef12593e3e1a78357082d1db63a1876c9f1b048c06b81988d771e0c35d4f7b81ae3dea35dc6bb1f153e1e0178f869f1708340324f8980ee3c727c3c03104e13dee7bd80a49f0b188424e85389f0708340344f8186fa0f8c23d84469eff1c9c3c186bb1efb08340334f7b802e014a7bcce290a653dde0138f768d6f1c2c35b407186ca01740384f778f9a018a7bac62b08053dce0f782709ee30f942da4f6f801e03aa356c0270d593db679685789e8b04a443541f383e609c2690cd21021a3d12690cc69020e3482381c2550e1a1c0a789c6a71e261aa2364c7830d913dae7b5810b022234827b5cd670206351a39bc01f014d1b5e36b87369ed307840004f678d663d963c186ba8e731ce43b587149ec70f342024d518c4a3b4a62dcd51192a042c62d4d51820e044c6a84e178c2e198a6edc62b0a692a4601181e100ca385c11e4a8f8046376a541ca8f150619c45484f619c2e08ea7afc21915953d5e16f8f5702950a8612382e50541348e065803a98a3314408681030222))) (q (q (ReplayFast.packedGroup 6 0x396c72182a31c921a9413485ab031211f43e183bd079220f241dc7b100ba01ec2c58699003a20ec8d08985037d20ee41f801d0b9e20ec0df45058a0a387a407c2bd103a203c428480183ee20028d4c05f234f0a5c658483b906201443e183d1079a213c720883aa34b17242fd4f6f80be467a72ec2eb0cc9206e302864c90270b8c2bf4811803a407c70f81be901f017c72441fd9036204c15e882083f31b846f981fd03f20d2c7b747d989ce1f623f1c7e30fd239744038811101d215e305864c90a7215c42951a38b9e46861418600a33f0b8c7214a7b8a263a223d7c7af00411a2e144868b14f546762e684968caf195c09f844aa33709a41de519994ea387c02d519788ee0be41c28ec7047546560878066990f083c643519381ae01628c8c11f00e944d6107811300cd129625291350be5406e80d87269c9b07a426c8e4ca31f008c8c6c0651eca1c9c86646cd8d9a028a8c5c11b1c65462679690d286930bd41a450e78a32439a8c3c7291ddd461635a8f3ca3071a540cc4fab852e14647d551819e76100a8bfca75121145f60438fc307e239148bdd037076602928bcc01903aa0cca8bbc03306651b3606380008693189c1664347868e00441a49175052e1b3437281fea2eb0a5c08580ea826f022c09b80f6a2e7079c0d081baa2e3021406980a6a2df3844033516d898612d42da511188aa4442184c38306120e228b5c37506e636c2864c351219109de13b824ca2d309041698702a2cf07248b1516583423e6a8b1c48d09a145861ba8384a2bf38b40c1903ea0ff144c71545178a22145c38f4fefa0fe2d22365c4bb06de085c7f7434d8a26082c14b834d0e361b2c37280eb001e43ca8aec11108b20f647ba515b840e144c1c2875d0a6545660128310a2af0cfc18e51558c4214c28a9c21300c93e7607f8f9ca2a3084c761473986221ce41ff514f81820ef28a6c4bb0ab1452e2018fe99fd21cf289bc475019644da76cc3391db13a2e7458062a1530f8c23c90a8a2134424033514986723ff282ac03520a9451e1b4831a870f11cc1c35145840a1b528a1c7370381450614f80faa27f11dc76690eca27b17fc031513b820243b27eac37b1fa944e6134825901bd44de00086b50e520e2289ac7490ef544ce4418877078221e2898c883079621ea829c0fb20a603da897c475070144b6053912b803e06fa894c4630701422e8458052a24f0a9c46b51258c7218d468d443988720bb433250a3a1460ef2891c093004144861de83be952b237447a82a511d126c615f82c505662bba4d6ca95223e26b415289b0a23f2a5415482af152d4476104820b18bd2a8e22d8380953f135c113857c952b26bc54a82bb153d02de05b8aad153a0a9455140b7816e2a7c1588a96816f0aac15e8a94816702dc0598020a237048c1d680a8a233009c0325117848a092c0545115978e2ed45bc90d9176141160d985dc9693128c1894b458b0e435a5a1c027208925ee05e802092f317a42f38582917322ec45c83c5118125de4bb8b4312f20f144bd4b4387920f1c5a44977968625dc1e88b4496330b241578b18a227116c888c373070d41fe3c483829d0f16fc83f4a2389ce288a5acc0271d0d2d5e1ae835716ab17a42f3857896a700d4199476f99be30fc3be8cd689ef13dc30043bf877e1dbc5a983c707862d5a5a9cb55079a2d623b7c3cf0ede0f245a95097815602941229096969b3e1c02c4a7194e22d342748b4ea21f14441ba8700a21b144475650afa15e0e12885c2130a6944267088400a20f1c9c1c1510586e6107c881c7272201107e1ec83730e39106620c8351083d44062338380a1ff04041098066a1fb383c2034e899d1201a287dc1191c8943e639c84048e470a5c39186e703f943de1888739080143d61b78e32a1e7144c0ff50f188ce0e841c090ef8f120c42876c02700c543ae79d83848ac3199432f82590b3a057a284c509130915662ac83530ac1192e1f780f88c1f183c308836285b30b6432550e980320702873c22103f91e1619e80330f0943961b28362a1c70db40928416a1c31404720831ea1bf1aa435385c913091ab618586aca1bb181432550db8ade199286cce151c561c4c1a287290705435e28f855ca1ab18343314f0b87b23c2a869c3e306fa0d8a868c383219f0d1429950cd86ea0e0a6f6c6531bd9432e236837e905b1c043ad8534888b0d64416844505da198283ed07d1f4d43261ae855aa18f04641f48416a18b0d7420b50c388f23f7a860c12700e93ee61d88fb8a17f0fbc85ec11b1f4d1ade23a86b71a4542ee011810f00c51ade35b83809fbf0df47ef4f4787b61002071c6e31eca144c106871d00ce01940718f46a173383c1ff50b7822a04ec7d350b58bca142a817c5610ab6183c81750b38c6e11fc20d835d0aad42c6291852107560e942da50af8e021c92856c46f070142ae392837e8d6f1adc39750a98c6e1052853c3db0e39399e06d8e66a14b11e420d50a386f20cca748c30b1d21428600b8058a13f0fbc0a5509d837202aa7dec0251f79426e28f857ea1270804849509983da079c6ec9097810a09c284ac00b0079424e731841ca1230ce476d508f853e186c1b15079840e41e2846c6b70079422e00b80a6a11312442da50858a26081c8424f4187b63d0278dc0251e353d367a681b91055421e289871ca047) (ReplayFast.packedGroup 6 0x4aae2888564a5533a840cc52a78a2647e2952c24f01554a8e233924d21570dd485552a18eba0dfa94fc5eb0bce112229bc2110a6d4a760d980aa8bef09c40f485f70a154a6e315810b08054a661ee9086a4bb0e84233830b22261c9c92e841ea36b444c1ee91b4a52f116c4905295872a0cda949c0dd200d4a463ae8538a51f0b7418045378c56144c29b46d78c561b5a8f9c12b1dad1b1e08191f30d8e48ba946c69f06094a2e378906aa51323d4498866585c21992849c36d023e0fa48498074a50f14447314fef804a3fba942c3d9210d4a0e289922aa31318d48c450fda1fa1c52940c61b054510b609683dd085949fe0d68020a4fb137419b51f3852e47ca93dc3a108ce47aa93cd2650e4e49de3888fbca4eb049c20b4e63a18249641008e62a4e71dac10e52718346126a937ce291e47144c791526d89960cca911c221244549ae10090c0a4d30a5c08189dc82cf040c0b352678ec61cb4932c46707111c1e17a8706a14b0f8c8525263842218ac930c5110a69497e108862b1f6f04447db525d86961c4477c830f0a5a0ffa92dc6590c3d49661b681270839495e00f80a8a4ab0bcc835c221040608ea80ac11b20d5133e2469015099d494e12781bea4a31904351524f8c8a160a926c3db221d46de23383db236d492e11088d08117022c0105249848a09240df524784960914053524588de364a921c3831d8f3b1c11c5241848a09242d185b1099206fa91fc0d3010a029210fc1ed03ce09c210ec21d043e1bea7a9c2111ea548f60698085018948ee393815720f148be096922e9e0f128c28982071e0e00147bc52398e5a1db490e523789463bbc393923582ae37f21a6c3db02160d32783d0791e0e42028c3c39b061d2d265a48713230d488e1019222a467120c5a3521d8a3248727a8c1ed1ea148c600f81baa45f040c794522d8422376a915c6250a6937f61038dfca44f0f6c91346d782ce1b5c20352298442159a416c51110591c1e10886250e0e14d2912d2250a71489e08284009c8b02d40458e44a3230db48c8416585f211940b24f73a21e1c920f4c1e91ee54896912823c9d5345743158ea8a44b055c376522385e6040c14b823b03f21baa910c0870236029207cc3e901f120961f78824a43f18641b1521d8442159290dc2df05fd486608d880ea42f044422c915d0dae3ca290acf710c6a1062909c10d02c941b61f4906ca42311c417b8164a41f091412481c0a41b04340898d66a41720940945209804e042490292079c2201a2902c3db0212100a901c35106ba1572900c38d076547fe1ba83869d0701a47418310a3fb11542368d78a3f717a419b4937869e24da8fcc37323ef0f74380507587b2146483a51f587b60f646a451f387ba04b407451f18496091c07d40bb817602d40514dcd88c611dc6e651ef804e1f828f6c3a116b1405e1f99016a3d70c443c4c789071147a61a891e786ba157a8f2c13910123e6a8f1c3752375478630985d51c923b5c31e51df834206f28eec34f06b2157a8bec5eb018209c285ac5e921693dde0868f76a2f712040ca40bd817a45ea88fc11522f93eae0858faaa09341244c049b19362447a859c36b21653d367a691daa1970dd48654fc786fa3f1a8bac0251a4541fe1ed91749023386c408465788fa195a1a3c013068d3fae103907e9dfb085477e4857806a3faa16ac2d510ad459e272916684ef16fc13b44f78b9a13da7d8c13b1f611dc627287709ef33de418950c186da43028edc3690641134e29284d2872b17ac1ca428d8b960a3249bc3590ab9090e12082430a3207fa47dc93511f619e449b51d987061e2418951d787d2046420d51d5840a2d628e9c2dd045d47462d0815e9cff39fc216517b81720ee48bd51cf8e1e3efa8e6c1150272203c16d8192a397035c08a903900b1472606b8fb49cdb39b42bc44f1892213c46ef51c787c6471623d8416a3873afc05151c1897e0c7a7cecfa11f3a43b28dfc3391bc53b5e08e8ed6a37b0cec18e428f851e057a0aed0ad02ba46528ddc02721e146e61bc8362a36f443c85551b5a10e1c9a8d9c3a11fa546c60488020a2530dcc89451af84261df28c2c1e1230a1af238cc1e10e323852826c36d024e021c1f4904d217946b601290f09e37046c0438f1aa357085c2af51a186860e02881c49d22b542de006803ca11b138c495832703a6246471b83c910cd219643283c9122d3fde2e685fa9fbb0e942048f2e9d1f0dd435dc3830d761c9a428c3ef216d213e1b38320909b10041b990ea907f3e947b2910290770d9c7fb483186760c6a079c0f31fb9209604380fc8e33423438c481d87b241d22c0c49d1e6515ee2c083590af520561b78074901f021c07a4809806e3eea400c05f00ba31420adc35f06b6056c0b9844a8fe716ec27487d784f217ca0aac36106b6055411547c3818205323d8c83110021ec43f98825060a3a6472d818d030e1f5c40e883f0f860abc40a901f10751fce400880f102a407c0d9884f10121fca407c2a5101d202602e8219109a152c42882ab0cf220746728f6f046a202241ec5cd0a1120ee1e8884e90032004418c01d037a20c474787b090631ec402788309003200402e8218900321343d8805d0b0e01f411588091076213c41e881d100220940c68187107e0f443e14801855621442a58800907b213c3d8805f1bce)) (q (ReplayFast.packedGroup 6 0x26b64d689b113ba273415389ce93bb0ae415689dca6fb34d448b89230782243a47cc66b11f14dee290849aa6f3188c758537786ca434a9bad05b00b14dce26281bca32b0dac31b8b4480c704240314f498b9a057a373c20523291b3e36786e71e914dbe1a9835105c20b6c30f4df78dc243ca116d1110e4e055c315822c81c73d947c5800701c52f1e711812126d92ea613182571bee2f1c25d81f48ddf1bbc5d48bb0a6db168c2d9824504960ecc0545365a19a1c9c3f086e31c07001470152af8b4616cc1d9911481fb0fbc123824b01f943fe1be8f14978f0924122821703812e2e122824b255d1bbe87f8bc70dde4d9425d8bc28ddf098c12b8249048a49240e081dd03ea080410b86ef17022ddc01380650d821bc411c821b04423c3c5c546ef804a098c1308227175a3c3c55286eea6cb098c12b84e103ea4924131825709c207d41248247048a37dc0dd807b0a8e154446e88e9056224ba6fbc249048a085c0dd46ef84721bb437786f10dc61ad4396803d0706002c6fb535d87ae438a9aac11926a9491e28f836b21a5445606b9246a1ff2ea402285a30b66091412580d70146491c09183b2a13f01dc1b78e349ecf239c46d82b112493a4e3d18e930f413cee090882a918f098c12b81f5118d2ea65e38ba91ffe2de25d4cba926de2e3a752c47317a12ea601c8bad04c6095c124824b00c22ea403d9149178607d40f0879926ba3d9a5d4c20126c9231e1248245098a06fa07ec13b01f901164638b8f008a2eb45d48bc704263a943938f6500ce43fc07f909f174d3a967778ba8954b08845e64599873a1662077c0ef025101165d68ba905e6231c022826104ae0bfc03e93730a9623d2464cf3b215901165d688c717522324130825705fe0bcc75288b5008a0202464c2031759231e9b488c6808b011455248c780fe098c13082271c5a2eb4130825705fe4db42d885a30492091446381c10376132427f88d1117e08cc47a48c79c5a4db41008bad04c2095c17f85b10b5a168c46393770a5244545d48bc305e64dcc9ba88f4918f091c12288c5118e0a94464537784c2095c17f85ad0b46088488a8ba9179a2f0c17993731e324dd62c4863aa6db4dbc5d68ba904c2095c17f85ad0b460bcc9ba936d26e54dd69b4807ea6db4db43205373848e091446bc8d711c20ac447c5371857a0aac57a536f842e4d929b6c3ad222d4dae1a58404a6d301749b053678a26082c29951f180461f8284fc26104ca091c12580f5213e47c29b2c249048a13140e0507b8492091483d536386d640f288bc127222d4d860198e94a6bf27d415889dca6bb00a40104045808a3a529adc8e711b60a94479535990e221bc1528872a6af037c051535587d247c29a9cdf320fd4d460528281015140be1b5902f0c7215626f8cdf120a14d3e006910ea65712741cd831ea05737cc105932b1f55101e08884069d170f74745837700c60044815534d9fe210729a5c49509bd370e6df84591b851e0e25f8782a69312748c35347810e04a29a2c72921994d0e1ab841ca6831a043b3872aa2ab12748aa5307a1961d74983533f852603f2980c6232601101e3158406a67b16ac31d533b890e2d8a897cf65225d4ce63ae9050a66f146483b4ca386ea0dcc6515335818e0f52737c5a11cdd3c8604f841c9b9b11bc6e64db988e236e2613c3a701120292611cc23021e040461340e986d63c82072c0e501d2003c1a581fe9a53041c0868d28a3cb048c8f25333a13e03ea998c86909ca21fa997c7851a1d4cb628e871ea6570a5c994c343068a3d22903d23f0152092c13851c587c6048c8e24f0b804e044c90386271e154c9e0968cb6a64b24241e78862a6470d7420e532186ea343a897c727225d190e3218fa6a63f189c203531d810e0454051530f867a0cc23c4c7890625169e2d383b29847308c61543878e520e1a8ffd30f0eba47fa98dc2e10afd4c66122824903754c5e0698fcca62b02342da53139fee0a4295dc24525754c4623c8fae8d77009c35d4f5b8c8a3d6c3398675124549462cd85a50bce49426a3c113020e351a7facff521be26142ce8666a5ef045497b4ac995522b343398ac8a61f1894930530da5561db4985c72d21994c2639391fea60f188c930530580660cd2981d05507760cda980c5110a614bfe2f3857aa5fb0f641ff4f739ee6433297dc34b07fd4be67148534a5ef021c7cd52f58c4a009c75852f3849e41528f2c3e9026e048c02f83e91f86021c8f252f187363ed2977c4730da94bb619383bea5d7083476552e98c421aaa973c80904e14b9615e88b0a5c70d0448352e1867a00cc78152dfa02e03f296ec39b21df43bc1c152db96b20e846834ff9a3da33d20fcc297020e07e47fc4f9d9eca1c447ce4165820204b40b252d9804e105420d839b01fe3a0a96bc62125a54b561cd92d388f64182356c2130d594b461ae83991e594b3e3109060a59b0a5c0fc52cb88e64512964c37308b61a3e102868ea58f3f9420a52c586e6116c34752c3804e0194778cf651de103e608c80f8a5830b6c386506182461062745c1011d16418295fc1a30041286e2748a1aa0c3040483052ab86ea4aaa95ec37523dd145e28a8516a037406c86652bb84fa09c295cc4f50b1d4ade10c8ab2a56b02241d952b388f60f8c3b952b1852e439a957c12101454ab62ba85770a15) (ReplayFast.packedGroup 6 0x18ec8b6849b0656240447e83cb12110fee14082ff2576035c2c6817302fe203c0c5818706023d8c04f83fd253e17942f58b9d17ba2dfc5eb8203146a06e40d9898303c22f7c85a869517b210641fd8bda973b4a7c083810b173a2ef42f58e23083218dc5d08b950432084451a4b9d973a388c5fd43fda53e17942f583fc8fab0b7411341f9841207e20ebc2dd03ae4aea1fec7d507fa0a5c5ee53bf9a6a21ea3e8c7d10fb94ed615a89b6946719c4519527d942628543358a1693c300dc1bd927c8fab27844f583cb13c51f463e883cb0fa926fe15a89be9a5331740858c96935334a44d45385a362012406f488b835a46c2444c8890566222a999c8bb0566239a991c1070226354a968c353264528164358871056a22124dac9b513c20ad45025275a4ea23b415988c2a4eb0b2c15b88b2922f0d3c1994891924e245c2158890a40b4c14198837b03a934fe69f81071909422e2f285e70d4140ce0fb89b29adf12ec2864d27a5a215fa511ca231a4e042c6b749af852e08244d74a238222040c6a949fb9402277c15a89b29043137428f837b1ec615fa3efca2914462692183c307100a208415987de933b267427389fa990f01246434fa78732187c2da4f638bce0b8495d40f581ea051218bc545062e0dc2643c18b01bd29b60268de09353317c0818c6e932f29b44cd89a9056a265a536c44918b628d416582b314d9228648484e911412dbe4ce84e913fd2db606b8340950b20043ca4a1f8fba13a43e44a0b89d22b0a4dcca2509ca269a07ad33301e9265650f89e5056a26e24c5ca8516de2db22c6c28105b60bfc0b9817f05b616347d38e428b1b0d5c2c6490f85b60a7a1fec3fd121e281c2158a16921f10a42138a0a87fb26344c5842513290fee233892110f6243c34a83fd110a244c1fd89248c17084464341d183a2083c10a8d9883a331e41088ca0839b07440e642d98c161e1c11082d89e63468c70f8ff7211515d69c293b4845315d41144e3987b63d8c902459fa67243322c6c35120d1124e1d69274881b00948198eca864742ec0878f308517220c191887d0b761fcc2f9886909c2138c43a887f0516217c1e4832710f10a2e14581d300a207d2191c8830f2a22049df886f1d0e1384191887722660f2c1e7887b10be21d4206886909ce0c9c43f440d817217ac14580510682037c194883b098e0c5c0548e9501120e54217847d21061632191c87509c221bc3ca8319278a21fc27388691c72124c2cf93c110be0f441e4887b10f21034204832306c538e60da886b063221bc71c854327854f1618c84911c72151c2a1886b27870b1c44253c180a20d020e6c1cd00414efe44181b710d24f042f985bd277e21da9e0c88309ce21d443f93bf064e44ca9dfc795013e026442f9063079221d419488788cbf185432f53a9823632ca81bc36b07c618dc81b841b07364ea283ac30b20e937c66f88066a18b0d4c8624b6b8762476a543cb05054a2cda2d7c5af0b520fd22cfc5af0b3e0eca542cb6b150a138c5434b6b89d2139c5b553bd872a0cb401050699c860a7c04383f320d11c660128718a7771b3c3b250bd8d9e1cf2847c3ef217a40540a1908ea773055c29c53a981fe3a129c7c19126ef04f409f821e9f4b4ea47d2510f81fe20aa855c367106138fe06b885d80660cf442e4ac7a21e42aa55dc2df06012ade99c9160953b3cb49bb4a97953a2a5c16582c515fd2a5e54e8aad05922a5a54ec2bf05860aec54e427f848a09fc1384a3b858e0ad45774a37884234d251aca35156e28dc2158ac6946b2aec51a842514752aee213842915752be615382c105722be25bad38f1c7e2dd459f53b784b609b406f53b580660cec7f180571c8e13c498253b39c5a40fc092807ea7630cec0198058a71f19149c7538d8ce64e3281ac36b206947f623791fc9e9b046c7a653ab88f64eaa9bdc4b526f513ee14484faa0fb021c83e506787d6419a959c13f256548f6017923c886b173490040c1818210d25fcc6ef17f12a7e1bd8a9e9fbb10347ee506980be41a2540d055150118661ae8618a21311ac88453af810e41f42d353ad87d20eb476b8e3d02ea3ed29d5c3e321c54ea67b2872724c94e9e87584009f9f0cec01981f1097e01648de831f069e3f3a9d2c2050fc14e8e39290cca74300cc6fc539f867e3b6a9cec1e1226d4e6e10b90c0a6f7068c26d937aa733048481f53979cda089a885c51122150d661ac855696a72d4c7f8503b9dae40ec8364435886a3fc29cac259044d4e4e2f78b4e85d715d417586608b37166c4d8821ea7230b741748196a71f38fc9c78b758ce62dd29c7c66b16792dd633c8b74a71b19ac3388b368b6709942d983bc9f7f1af43898fbea093021c82450358c6e40d2426c45507b221329c5c49d23b54e2639381570b0237f29c3d20b0c9546e61f7805f23713c461f18f10a70b0de49c1c033066613c402b4701804e0c2c1ed87010d72018a7d7c47d1f5d42261f583ed06ba0df43298587168a156c2bc863321114e060ab8f228dcf1c9c7b286e6a6ff11bc856925f8e4e3be40ab925ea28311bc76690ba9f4b04247d250a986ea440281bc36b21513eee09080771f9113ee34d84fb0bf9277627d8e1a8b4f021c7cc805f0b3626c47c385a701a63eec13845a7810e29dc81b83b3071e45022cdc59b0b4d26c62d985a30765)))) (q (q (q (ReplayFast.packedGroup 6 0x27c48980470502010c13382ff0b1a027c0c382b711c9011e02380430502099c17f818702fe062c04f80df10f5011e140804304ce0c0417f817f030e1a6c4404043808613848d18043112a026c04881d1008e01241aa812f20c609e2097c1d10122026c0218047025e04c41958892825f0a0404f858d03a2024444a809b008604bc02380490faa17640dc89fb190e106418b815e808f138471b804700a206a43e780208093010c44a809b03a2012413cc893130601342484131826226e450e41318262268427189a28263139c2748a188093222444a809b025e027c09888b90832010c270809103a20fec16f826b1ec616340dc804904f214bc2b583291356265c27389e7144e0ad44dd456b836246c2297c7dd0fb21f22248c187010109e62ec824509221d2c19583270ad6418c1af8fa6809317640dc8131117204bc02184e10136074404f831b133a394c3a58b45060a035c0244131825e010c270809b03a21f5404f82810fbe04c42ec81b1037212443a587db21ae057c8d884c9190e0c6a098c1d10136010c2978a710fbe027c190812f0086138404883fb04d61f547b1809f050204c464382788a5f287c3d8427984a609148d881d5064e0c9469341318d422db4182412f813e074404d8043026204bc27081a91c6e011c3e891b0825f027c3ea81d10136010c2ea8131025e057c5388a6d1101057e2708f63036206dc3ef849109be2084729837b0fa215fc8d8835306560c6a097c04309c2026c0e88695060a04bc2a18594825f027c270828101ae07d44498341109e1652021c28100861754097869102bd04be0218131112a026c0e883fb04d60914097852f1d4201f404f82788a5f010c098812f0136074404f8305030e09e643d83cb10ed04c60c58697060904be0e8809b1426074404d8043013e037c0c383050d2a28a206fc9df10ed010e02181d10a5e04bc024809f035a026c3e880332361012604d809f03a20fec14080df1bc20bec4fc4043850214bc44a809b03a20fec13582450b9e06b40af8ea101be010c75791b08087010c0248874825f14bc444809b03a20fec16f87d51ec616340c588b9060a19a434e89c9013e0b3c0dc8a2b026227944c78a21140628742de812f03662682098c2cf1456170451489e9132228b409781b3134904be12085df038e09e43eb87790f0e1ac440d90dd025e04c41108d1e8a5f222444a809b03a21f542c68995093a170c4df89af117215644e089bd0a5e082463e49af813e26d42e18419135227041fc8c77135e34c24e0c9ed03ee27024dfc203013e16340e8809b136a26fc4d583cb136e22e44de4887910a221c3358882939708c443449bf937a21ac34d81870609265604d81d107f6163404f8995136a26fc0c582fb1352407c1e589aa937f06c42c681d101360c1c14080df236201244fd49ab93d626fc51745c39386272c15a89aa8b7b16f42e18a2e83cb09e40e381e4912b074404f8895060a062c0c3817f13f321dc80f913093bf0f2c44149c58cee19b45184895813627e43ea81d1112a21b402689c4912b07444fc809113be026c44a887493bf074404d89f90b1a277c02e804d008646c40d6903293bf288c037804d13bd288e02e81ad2362010c43849f9850209141fd826b1d42037a4d4c9e3276a28524cec99d13fd260e43e888309d221a244ac05d0092013444a8020926b080c63e48898136222248ac45908aa356245cc18b2519224e5b789f89117284c50684e9133d22262c683fb05be203a0e8c3fb05be163407f880f013e3d8c3ea81d103160c1434f86971172024434e8889218203fc02e806f00fe012c02190631125222604f8f630faa07440c583050d3e1a5c45c83fb11160a040dc809f1ec61f540e8818b060a1a7c34b88b900ba1a740d681b31112321c8d8488b81fe01741b691391c66010c44548b981fe3144968888f0afe22e480181b906d61572447c34f2685074607f83fb05be1f547b1858d013e0744182880f111e314420c90c51f1e18dc34a857f117308644d4820b1172245473a8c53021a347a48acc61021a34aa45cc20b0206041c6328e7518e1105e1aa835f082d223e2c683fb05be03fc40781d11ec6027c02e888f208e00cc8d888b9009a03fc20c81ad00ea22347b589151237116c740491595620b2c5a548b981fe22560d6806e911f01744478e23218206b48d880431bc1223e07f81d1060a1a54348858d07f60b7c407888f112a012c03f489587f60b7c0e8858d01fe203c18286910d2a223c02e80911126418c021807e91272224026807e911f03fc140805d00de06e40d981ad270a2226538850d14451096089810b18a507462c68f6307f609ac16f818705f6074480f809f084a056c4468889111e224c72a83790c1d224e4898891879624ca447c2b711ca0f2c475488991ce0de422583ed1caa2222446c34f06a2112a212c0ff101e109462d90f50c7e34d4446442587fa37742d085ab0c7a1094446c8e711130adc4924425884a10a449a83cb1229109644683cb11250ff6448891b112a109444741d1a03e03fc04f82451c4610647c785d51dce0ff40d681a31ee203a40e843fd81fe027c7c78ee708321754711901f07fa03a410c81d18c7622242d593331bba246c0e888b89237109c214891a87fb03fc04f84190baa431480f824506be18441f28f712362) (ReplayFast.packedGroup 6 0x158c3318421060209cc0c6814f0d1624e449d82810a96151c2b6843b0392251c16982410bc625344a280af04aa1b4c09980e114120f1c50642818d1a0b844e0868b1c423a64182814f031a061c180827305d6198433184211cb205dc2b18939127601b401e82191dc2165431f84d30ada072416982410bc610842f3843b0502251c2db84bd129a251405786f4928b26241648944929b259c16982410bc602bc12a86d3026603844e883c713a5251e0e485e30ee21d5c8b480af0162251c4b2406d80da153410c49478ee21d4437b85c7049924ee4a3893b055e269a49dc2af12760f444cf49479332254c5308a570396054249cc939129a290c1e88a3e92730abc4c6899307a224e20e3c6610ade198c21082eb12e2071c528895107a2293a0e3c1c714fa2a241e88956838f25a40e382af1449071e0e382af128d071e0e383d1141d071e0a881c707a22ba24b4cad9160e27544b481c702a125c64b88b2907a22c7a4e0c27d060126fe06880428a07140c90d49918af207642bf45978a3e16142bc44af874e0ebc79744a98952165c257498f9322263a4ddc0271f7e454a4dccb5f16c219e459949b586ea33024d7c45b0bfd26ae2b786a493470dcc23085fe9343084c3f045ff8bfe454a18ac39b062926767b8921e865f17ac2f4832e932f2d9c5b486791671265626d92708a7b14f42a7836293232644556866b15552646339866f159d263e5698aaf0cf22b424c1c27d050a06fa4bdc02523b1245683691a686070b6c1814531869614c2489c3d90c464102476c60f1dbd2396133825903e922b628982071d2110f621e914e91571c543898e0f0e5246841ff48a787de03da452c11d07d23b5c83e814a913f00cc19e8058912b073c44a81f4913b0edc19b428b8dee1dec145489b88f240da44ac259045d224e01b84dd0665224623393a691130f647e982c307fd213e3158fbd074243f241bd0b90ec120be289820b1bb50eae1d58fdc9043081470190189037009c08483db21ed1f7e315914a8083081402047db8a3e120c24487d986fa161c78a46838d0643523ebc2890bf91f46144869d1e911f3e1708e168f93173414747bf839a01623cbc687060103b607681588187030c4bd40b38166010a3c3c38d21451dfe32f8e690ab91b7e10190e68d9b0e6c9c546b386ea3132358c6ef17e10c5624e83148d37194c789469583022cf22dcc26304ae07d498c403d8b722fe4105803c8b7314ac34f4507893a4ce2123c221047105c62dc81e50cd61b7c3bf87d6807b2ed412381dd02e21bbc295858f257213fc28381f10dde14ac5bc803d17623b6c10c920e807b009401e802906660d6c74a403d807a1ad49a28bcc8c7712343a88749095514ce17a823a848f091c5da424981ae01f2123c24902e20114377852b0b1e14cc091804502e21bbc29582490b1e14cc1318261048e0914125911b0c762e2c7118187045e492427e8aa515ae2b8c1528adc8c7705c402285bd048a092c054839b0c762ddc5ac8b848c772e3c5ac918f17e516f6122824b1c1514ce02285330d2a1bbc5fe8ba30a263ab2299c6ef008a16f434a8b990a6603fc31d8df08d2b048429945bd8dde16b6288922d0b471d8c985424982e22fbc5f286ef0a2209243b1872d219a2f92299d07b26d9092631d853282e305c434d8ba917f216f45e1825704c61a6c2de81f502e2092434a8b87008a16b42d1824724823c747e48b890c82045c3158ef316f91a560b8869b0b7a0924358859504ae098c0fa8247048a078444d889d054a0ac444f869511591ac62d685a3048e2e045f2804521b22f8c7e48071022e2fa43208bd50c563bca124cbad04ae098c0fa8249048a49240dd849d00d62de40f086b1246a1aca358c24504961b3234dd36902e316f42d1826304c2095c124824b0d362e3c5da80450dde14ac2ca837b00661ac41b98bbf0ca611f4300936102be25fc11385831fbe1dd4193882f0f4e20dc1e881710f7d1ac601986ef1d2a017c5d380e381c6441a34dcb8f0d361a7e3778bb48d372ed42de8bad04ae098c0fa8b791dca008c36087e10c761d8c867463b893a49222efc3730fc117660fa92488b9f22ac45384e31149170e7ec8bc68b7b16142c487850b7a2fe45da85cf008a16b42d18bd10a26170c2368bbb06da049431d87e48b9f2efc5e884610a26170e1c4872702ae48aa2decbb5171e2de47658f650e4e3a941c4458d91be0a94476456b88e63392297c2d7015e1ac2248c43b1c2d10a649189250cd6249a20bcd5d122a356a18ac0271d2e0c521fdc86d139621aa1fcc1f710e10c5e17086628503185c704427986a20d3c16f82e1089d074634f859482bf0d84010415b83ce477a098c3f91ba1037e013927a80930d541b0855e808f477444691e70895010e14080430b1a027c12280470092024406f412f9a66042c0838d931c4631e206fc26705fe05cc0bf880f03420c043438187031609bc82a87af004201740ad87bb082e1e5c2148c5a8093011c140804304ce0bfc0c383010b1a012434d80df056e23a206fc2810086099c02483010d360a04021826705fe061c49740498092037c140804304ce0bfc0c3858d11d60a04021826705fe061c0c5858d0796239a06fc047056e0a04021826705fe061c0c5892500920a04021826705fe061c44840498502010c13382ff030e)) (q (ReplayFast.packedGroup 6 0x2abe8788c44955b18dc23f90609557048c81a4aa58c5a1a8a544c62b26d63ab23ecc51f0fb129f6109813294f70f6422a918122211a6e293869a9303388c4c0804d12e129b615d89a494d73d0465f4a6181ae4a747bd4a5d8a26082c7094a59a54a425a4e5c4a31395295e9cc896694a343c46824a4f86a20d3c32e813f089d29369788a42949304dc97b4a4787b618ac77b4a438c564bec916452786fa149a520c3ed06c509e613c8480947f179c043884b25bd27962448305141a23ca0cdccb900ba046c04390151f3241f41498f8721e6066c010452787da149c1b1405b897e0cfc18f81f100fa27644f2805a8a631c9c77c81570a621b342034a3d8e4e3be42034a3b8cc24332518c6f124a9289e08d8cc08a6318ac29889fa944b02d465e40e58d921b8c0724a2386fa0f8c759836d00ba434c09384af218928863938157095e398a50ec51f2001286623a8ab6941f118c3634a0d85e60bdc6724a098cde24c2017c02f04e1281e315846f215a1c9c77c81571f6d2326464915c94070f5c84349fb8c563b724fcc37d16ae3aca0b3c2f302cd27b6110908093d70df430789e68cc30bcc33049e786fa2d54704836293cb027c82d49df8ca6120a4ecc33f1bf12456149891493ab47f46ba49d3a19a274639388219eca1b8c41049cb87420c3a4e4cc511e89270e87c830e935702d465849a7842e46424cdc4a325220e0a4ccd087220d14e63668538869b18741514347868e0d324c9c3a108ce43da1cbc39722d926362f492fe89270db4249498987c6430a4bac07f1c4525ce15590f292e343041d68127213a3cca4b7c6251e4525b60898f7492d718ac29a8eed254125a62d083f4843b1dac015821c92cf01fc716496587b632c24b1c38312c31c9c0ab882e9267034c02145d78bae3d3a05ac127218201741f480b4853b120c49040bf8cd2121a05ac087202a03dc83e814b016a02fc14e80a2921f19bc339893291df203c7e183f3121d23ae47388ef0ce223aa4adc2b1055e2212173c2e7248e1be24abc4f91d391f9e49484e9125904063f381011d551f9e3f38cb083b700c40ed495593561aaa4a9cabf157a1394529495188aa0f64563494f821a3df24a6c6152555252e88890750e49251e0e7857c928b013c0fa494384be09ac18047558c1a17243aa4941852e34ba49ec02714f524ee12b826105fd24e68d181be9127009c83948498442336237bc25d04da07d237ac10b0ded11161ae844484cb099437a45cb810a172a414c20325611e5e17087968f9b0dbc8d54779806648123b8c2c114751d5e25990208e9b00dc72644418b92110221ec39308791c0e1bd88928dff0d4484446f78dc240aa37ac25d260518661a986188da74d548f2469d8bca4942348c11124211a3616d89c08bab1754414468b85ba4c6a33bc17f00a51986945872c8c970a5c69d461599e2088466b45f384b638922e8c5e904d609bc2f38eb88993174426445cb81a6215a2dfc033261d15ce9af82a5057a27b22b6c05f07d24d8a297c5a1267913ee09d864a89cf194430f424b8496414a25ec4150142106a253c0ab256a028a125c24b011a45b2220c6910fad10ee99288fc8827083c67243c583aa1d2c0df42eba346390405342d786723f52140c4131fcd09de16f816d05fd09ce0c38f0c84ab184c320424192b60f341e88ab4847f356c2338d5881173d4400f8f98805f017c017808a845f0b6c1804229824636220e5c3cd16b1072634e828e838f05fc78641518b9613ea099c7cd00cd038682a833681631ba44bb40af8036028a036c2e10d1a270418283010d16388474c818d030e05dc12d8273109602c430680e100da02bc099815115e6278c1648b2282a3178c0a889cd13da24f44cd823f0b7e19dc0e484e70be61de42978229138505461e8825512c502be57b89eb05922cb2036c0e10162185430b82e10d1a27047108e991cb20c140c38177060209cc3458151015e01b433240af8c1a19642f185910b2614ac2a384e1038e269c4c98a1d13b2252c0e4848d0b8e02bc3a684a6838f0adc1578b0a82a30384170868d1c42270472c830104b602c430b86150c1a3a64182818702ee06341208665038e10841b18441045e05440e582b7055e25aa0e5c941078a250a0a8c15107a2072a057c0af22d1072e1e48a0682a3072c0a883d1079229320e5c1c903960f4452c42418c2a185c03640e185c21a3471089c11cb202c430b861501c201b62b9806d06c50386170868d13821a2c7108e99060a06340c3817706023964425825b0162185c30a824112e218343328421045e0384520896914b909062b790db06f20d8c0e3c54d0b2102c6170868d1382388474c8305030e05dc425818d0d1602c40e340e1855e0ac451340b185c21a344e08e211d323964182818702ee212c175866100da198c1808273031a1a2c07080b10a8e212472f8b1715e2090449e8255859225d2120c3d1162904ce5248a4507a2253a058c563026602c451e8a49148e1dc43a886f704ed02c60e485e30ac602c45938af712e62b843b8823f015e0902058c0b115e60f444b140b18392178c2b1823f016202bc1e88b1d15be1dc4120c2d70dfd02c60e485e30ac625bc4b0877105ae15b43ab843b0e0602c44b6413392aa299c1e88a6a81c30b8434689c11c423a6472c8305030e05dc175866100da) (ReplayFast.packedGroup 6 0x1e46127824520aa15540d68dcd1aa915563f5802118a21e52062c37b0a3e03142aa826104b22a144ed87911d3a155428f837b018a09844ed8791006601f46f488c700a23a344ad80871a4221d24adc0a9160a155c2ac83551bb1231e28f80ab2072129c53b8d210ba635d4400c86f12b621c23c8c37b11ca38922aac37b0a3e2d5473f8555118e276a2aac37b0a3e2d5473f88010f221bdc062937b26da318c98e80af014602ac5e6801f0112390c0e089cf087a15542e9860f0b691e461bd851f16aa49240df89db18c61e4273fcfff1cfe079c0f692070b3602f601980bc9cff49240df801f0342028c7cc9056900303141bd88012492276c712c1c320b606fc100925706820e6c7128a71191e2d646d040c586f6147c29586ef13b6031412c8a851cfe3a0474ec0d70146007c0df8e9d009e063c755c2fb251e3a96170909a9d3b035c05580af263a00cc1bd851f1cda3a3421a8a77160a4ef46ba85570cba0d442bf865705ba2dd474bc9cd08793a56947857e9d0301ec9714e7f86f6031412c826704d214ac37789db143601f46f48e7f0ab2070400f925701462c1402887789cff0dec29586ef13b60314134826704b2286c019807d1bd2069c70bc7eb1aa91f4e1bd8a850cba1f4a6f4c51f150a06fc92b8a771aea203c6aacc5111012a1617682e90afd286e0fa81bf003e4d5a062c52b0dde03144edc37b0a3e2d549bd8367107646f45c08557075200740578573037e264471b40c5818a14ac377837b0a3e2d5463180a30156005c00f8085037e087c4e789db00f6063a4edc37b00f606640608770939f2d5478482fd1d42251e6f58946939b273450d8c9c939b044c0838d548ae7174c6f4443d8ae6273c4ed82ab1399031629586ef06f6147c5aa937b018a0d9c8de8b8101022a12062c52b0dde0dec28f8b55087a2004019821f017b021405e80d301760312400c0811102314440080870146202471b443d8a561bbc1bd851f16aa416c0df801f0342495c53b8d751a8e203c2d380fb068210f47464d4798a2385c6a389249c2f02ec1388d479f32020470b4bcd9a8e2f346454e759a6a0b1a731cd3511b5318e5b68c6296cf322c5b38c8c81ef405c07b4e5f84123202729ca771c9b175c3b84e39a4020312712c4350ee136a62a78e610c1e00740dd4c638e063afa589c65308fa1aa2582c5d324012a665b18b5f0ce62cca50dc10b18c51f764d28a1b14511f4e1bd8579064e113a3dec7dd0fa60f243de4a01901224961389055017a0cc491e83408ee30d0419840b7924a02dc3b88aff055a2c4a4f7d2011d19092e0438dcd049629dc05449b3940226cc16089ee858f2a641638b0505722cda5a1cb431b510b1e16382c115f52a6654c8ac5057a2a9a57cc73722e23c12492c2f115f202da473c087275e02a246dc8db11760b1c15689250e1a239a70bc34110e9382e97990629c1345f482a8e8c9b9b021c02f8253049e405c83e904b20aa418c2ac49d59b9a27524e1c3a11385347e6758d1f19e5380e30e829e9bc333942f78d948e0b1c148884ddb80fe120c48d890092d3161c4b44d759096204c14f4d3b827e19742244d338ab6398490148159c3a20ac08b807e8937046c40a426d84da0ef44f041a586f6136c24d81a50af934ae80b903c9a4f22c445982a511692e061b38b810aad1a46313869105ee04ac99f82cc9a3f0bd42308ec8990f3b446884c7186821e9a1ccc3e30b6a0edc7468399074a0d025fec58709010106233804097f70dcc73f838097e721446064bf188860cda5f7c10907b62a3a5f4cec707112f96040848511451b9e3738eee97c7025c1df4bdfa3da354a5eec3af08312f6e64785ef19252c361f7888d10964e1a578c13d10ad2b864f082709123042c1ed83a1112129960858002932709741de4349852e0d22200cc0318ea323c62b8c9303c20a5c17a8a65050a2c320ecc47d06fa147c2c390ff0ca62bc40ec9391044d000e1ed83a108ce264c00184008e0b1c9c77c8ae08693080c0858349259a1c125eccd7f18ea166469746ff8a3e0df437f836297af214465b4599804e07e21d1c3a30b312f563078e54945b19cc5164ba786d604641f48ba70aad1cd606b91c9022a447c09c85a680071cd40019352979b042c62b4bc788be1b1a5e1cf8901692e9e31c8631262a412a5d1c3570f9e15fa18ac36b0aae0c5420a481f996e207c5ceccf90bde33fa5c5c1091c712e2603d87a697032e041904b8590a234ba5c0c60f1f71146e28d932c96ff0d442ab49e78a4e279a5b3c457192513061b3851f0982156c2af858716cd2226229888896fb0e6c087910896ef022404383f48b5f16bc1b146858c1a1a1431e4b6f82521fae02f87ea96d31a1486a457da72e15f24b4c60f12d218f252cc0a7268e29625b3c60f0c792d5e1018d889697080c6bf4b2d840630fa594c20319b12c9e22d8c18963f043c7bf4b1da25e253a58bc2131eca019400286e302ae3c8c15b90f2962b08149b24b0b840a47ba583c00b13d92bde1d7907095e3147c2c3857895d3149c2da4a1d86d6161c50e4ae3874e048c77f4ae188aa4bf256fc3db253529062918a4095bb14849384ad98a3248a21cec3a3073a1daa56bc86512452b4e4288cdc81d30e6c074495f9bea257a568c85119692b3e15e88d8957f43c466d4ab58742336a558c47f252d))) (q (q (ReplayFast.packedGroup 6 0x9849bd84810caa15fc171808f130a17241e0408f811e02243d98dd911a9023e55290050d45015e1bd851f038a39b40628155079601541938261150a4dec0948087128e235c2ce8d75241620941a884830aae1724319937c80ab0dec28f8261150a00cc9bd8f0300aa015c094808f00be251c6ec859d219235d490543cb82aa0dec28f81c5006639b4062807d01ae060c1e58095014215cc02c91a325d90f2e06281550066147c1bd81c5150a01f40c182691ffe13dc0278e8d07960e341de8b050cba22342ab43cb82aa00cc27b804f1d1a03141bd81c500fa060c12c8eab01ae029c1ca865d21be180c5a38b4107962d3a34bc2f51665198e23984671ba113de06281550066147c1bd81c500fa060c12c8eab01ae39b47ff8059225a0c9c53b84f71a7635d471882eb9a6a0a044e741c582aa00cc7ff80c501fe0dec28f8b5526f614ac175824504a6093c04a80a1013615cc3f3805300b2468c03e816b0306133c26e8991131618340e285b520ce1a5a267c03306f62d542be832712bd07162b181c5101213743d885c5099e1f141e6884085d705547ff851f11b6261c175859b86f62d540198fa31e06079c2be8327247a166a175c98706f6147c5aa815511b6035c7ff80c503020bac2e586630b37087c2cd91148cc749240df912d0342089c13887d926250bae06288db030606041bd851f16aa055406b80331ffe4dec3aa81e7009e089c746909b0b660e5410f80a705d60ee453b81d70cc51d5606288db030606044c3837b0a3e2d540aa81151c86035c0198fff01fe492402c81c3037e44b4100801f03420e6c113857d21360c9c4af82910eaa273c4aa89db13623a1466b49b19cd6213463b498786f6147c5aa815511b6031408a8e4301ae00cc7ff816b02da3e8c94981e70afa261c05389b1127f24fc46acd2711aa0ab489348d591aa0ae4470493f9d26426246dc155006603141bd851f16aa04a402f80870fd64d844048af911b624fa4fbc07d00a525564aa89db93b62cac4fb82a5167927de57f8a63046a2b6a4edc9db05620aac57e49db93b60af458849db95de296c11a8ad4939f273c5438b22939f273c15e82b1161d273e57982ab15f524fe094805f26c2021c7ff837b0a3e2d549bd8a771aea24fa46dc0c502aa04a402f936106f6147c5aa8087101200cc3f58af9013a0e6c7ff80ff01da01f402981ed043e426413b81410906236c48d8d2716963a14646845f18d1256e48d892092ab35fc63a91ed1b110556062807b02aa028404d883b234610ee1a0843a928f2a145aa92df053635d20aac1550a3e0dec03d88e501a62d549bd81bf003a2e0497148d78252147c5428b5511ae15fc171893fa5be482c2e98b7e91af147c32a884b0cb6482c1408b7e8d0b17643cb8685032d1f9e2ab855906aa49fa0aac0d302aa3a023eec7e7115116666a78da70b32324a221d17d0f86110c4c840d384c6034a2ecc991044e15fa2c6d37116120a9459543c191ae163415582bd11a9075e35586512009034e12b85d8818b0dec28f8b5526f60314122825301a639b454281d70fba021c0448099012216d432d857f05ba0f040c7819323462a944a381b3009e24fc55982bf165d24fe49f89ff079e27da4a3c01b06f639b485083270902293c4f343c1806601f462883c120b206cc19385592192113c3168483277d1f76062824506f6147c5aa81d700663ffc0698a851cda093c129937b01ee15cc8d183c101ae0164052839b07660e3c3e987dd18b63aac5e6887f86e62a140c9845109020e0432a86a30e4e1884388870519d23e8462247dd8fba1a5e34b8c8f1d0a368234bc6971d0a36b44268daa8d2f327c4268c96878331441e04573835206cc01083550ab50f0603e91a30066015c0298327013e44ca0ebc0d30a3e0dec54280c5049e094c1228b5526f615cc03d83c103ae022404885b5031e1a5c9b785568783147c1b3883b0aae027c34b41d7a6f60314122837b0a3e2d540698a8504a603dc03d857311ca39b443f832b065a075c0c7809f092e23f447f83c11211075e134851f16aa075c752487f8a3e01ec1278253110221fc93f83550aae1a5c5b687a690ff01ec12782530a3e156434b8b6d092e29c43c8d3231a511a5e0c8818f0d2e1a1474a457381a6147c1bd8a85018a094c5aa937b010215cc0438d548ae7020412280f71aa9034e062824f04a609141bd851f16aa4dec0698085011209c42da89e1132219641ca40d3818a09141bd851f16aa093c0aa887f01a615cc06b90551f461cd48d18253014a0e6c53b920113c20cdc4af8f9b044e04ac09e817702f2426c322866312aa18843c88c5b179a231e382845b22262fec39383dd0e2234f47d08c588f231f745088791191e36348ea8da08f23116c6e440d3849e091482a82530352087c0d980d3247e156c1aa80851fb638e22b9c07d0f2105561bd851f16aa4dec1b3883b1702155c1d4857302aa15fa43fc0c5049e09141bd851f16aa21fc042827106821c0a43fc0c5048a093c43f807b06f6147c5aa9055118e0914127837b0a3e2d54631801d034206b450082270ab2426c6f787970331231e3d9802090ff147c1bd80c5048a093c43b80810f2121de37b894703e91e46062824f048a0dec28f8b5526f614ac2b18791010a021c04c827118a221dc0e284dd10fa21fc2e29331099d) (ReplayFast.packedGroup 6 0x45428f80f300aa161c01e837b1c860534713807b038a051487481c12286007426083411d1a2c141e041c5813a20ec631415587da496a0a6c14d00ae02ec08a8e430a3e03cc02a8587007a4dec1bd81c3037e416c100854d0a96007c00e81a1207a3afc896839b071e01ec11381551d360c0412e8289038a160c0fb852708923ee41938287085209d46738b5908010a1e7b3827519ce2d6464942758cc62284481424d9a6a10a20fbc3bd1a6a2b5a0e2c37b0ade124419b4155832e3fdc148827110ae12020a6c05701760454721805502d605b40b4858706f605140e09143003a0f042a4860f0501052e1bd856f17e102ee28f805700aa161c1bd80bb029609a447281c3037e01ec2a6854b003e007492b80a3207a0e3c8ce814d069a0f0417088b905ba160c0aa8449064e07140e7c90b121219ac48641c5939a20020aac3bd1a6a0ff462d887a829b2144477917a829702ec28f80f300ae01542c3803d26f60dec0a5814d038206fc2a58e2700f60a1c0c78e3718c613740e7883b1f7212042c1861724b5053600f81a1238502ee02a80bb11ca0b9416f81c300f605162a583c0817702ec28f80f300ae01542c3803d01da390c07781c1037e15342a58e270a0a00f405d80ed0256161c74b807b029a19ec81e843f0862071207dc0f1087a2f342308c5a81df007c8b240ed80be021c40492f680af015c01980ed01de04a404d87eb035227da077c0ef00aa00f402b837b0066050c2c380ed1c9e094c182937b01f603dc03e8c5107f221cc24481b3141a21ec4e48203047d03ee1bd80330286393c12982e505d203ec6288145036601f4438886d03ee27220a2c37b0066050c17282e900fa0f2a077c055007a015c1bd8033028603b412780ef0252026c3f581a900fa3f32078c997271a2d943378b3481df0dec02b8033028601542c380ed1c9e093c1298fff007a4dec28f80ef01e2314403e83f90f2a087c0428a00828717ac8fd40f18a3e00f47ff80ef18a2093c03e81450f2a4c5c0d48fda81df093c02f8087101203cc13885a7247d03b602b803300aa161c182803d26f60dec28f80f301da09a412c80ef00fa122430181430252017c04381551bb2093442580f11f26112c2a48e74849b04a4244920b104a0fcc1f891e9077a0a049be415580be00cc01e937b0386014c2a6854b013a40f42ee901682871224182814318a221f4437887310f6220c13a85c7049a19f4145414389120c14043880f01ee229c05180a91096174c69a8e47038a27941fe8d7881df03b402a8587060a147c1728143025203bc02f8f9300fa15241e0414381da0b9402a8587060a050c628807d26b1050e1728305028601f42428d3526b503b628f80f300ae00cc7ff80550b0e0c1401e8e7f0252017c04387eb10122be404e80ed02aa121407a8dd9043e38e453b85d3053e47a490540f59ffe070c53b8d350a960a7c4e740ed80aa00f402b851f01e639fc094805f010e20240198587060a03b40778f930a9a070c0f68e09009e24fa079c37b0ba1015e02a8587007a4dec1bd851f0102015c129824f1c9e03cc00a803703ea3d2c2e8854d20aa40f480b834d02520f2c17483f881e701542c380571c9e094c0408305007a4dec07a826b11ca03cc1fc8129012a028402f8a3f25be49fc14d91e10b6a419c1fd43f9860a03dc628887310fa21a44418a0d09d2357c17a8d7a81e703d4472826b00aa161c02b8e4f04a60204182803d26f6147c17682e505d20f2c09480ef012a017c0a18f9324fe12142a480f287970c1407d8c5110e621f4434888310da283427482351abd03ee043901701f503d602b824f0102015401e937b01ea1bdc0d481b303ea1fac4e4826f039e04a40a28c5110da052c1fc40f580aa161c02b8e4f049e094c0408305007a4dec1bd851f0796174407a8129012a026c02f8a3f10124b7c93f82710e1a215c1fdc48901e734d40e280f319c90f2e2c38e4f049e00f41bd851f079604a4077809500be40a4404917d0ee10f2e0408587060a00f49bd837b0a3e17441e58e43028a3144042887310e21e5493f82a713910f2e127825301020c1402f8087202e202493f904b01f6089c138884b028212140e28ce507f603cc4ea920d16cd03ce242808117ca23cc11b88ba80af01542c3830506f6147c02b88e501e6005c00a90e9006e17442a68e37207a296405181290912413c1f980f105d503ce02b88e5010201542c3803d26f60dec28f80f30ba203d4094805f010e37640aa84851cc507167ad88fa82ab12245868e0481eb020407a814b853e390c2ce80f7810e03da07ac305101e31444398871141a469a079c0570dee239404080550b0e0c1428f814b028a017c0438e051012152471b9039018b03b41e04057810201542c38305038606fc2a6854b003e00740d0903d00ae03cc12c82691435015e81e80810b0e00f49bd837b0a3e174402b8489018a0d0441d83b11f72405c293812918a24efa062c081060a0dec7fe80c501e704a407883c0818b41a44078d4680af03cc07780bb01e9015628f80c502aa00cc1e580571f46015404a8572811f209c152881680ab055401983cb00ae3e8c062837b038a035c28f8e6d00aa0c9c0478a4f03b21f4c2ab87cb07da0a044968867079e2442047c3cb00ae147c1bd81c5150a055406b82591d56065c0198fa316aa)) (q (ReplayFast.packedGroup 6 0x8d4434403780aa161c00f8e4f00ae0dec01b854b0a923954306860f003a06f402380491ffe29dc0a540499c4e1e6c73b80c0808f15241bd85871caa183c00a86130c2218342d2803d0a96393c1278e7d00f63ff48bb87031d1a15c402380491d3205ac411844b1a6a03043ff404980362c140524047830606340bc82ef124900de02a8587003e393c127825300ae00f49bd837b0a3e011c01b80950142045441d816f01e204c402491e9101207d47a58771059605b418082e10ee6093414342cb81e6065c09f87c305da0b2a098c01f008e00dc04a816f01e2028402b80550b0e393c127803d06f6147c079813120aa4e4417482e105b90ba69c8837b032e0bb416ec58303530cac1968976826306cc0d68e4f24fe1ebc3d887990f6e1eac3dc84e90f5a04c20b7c03300a606a40d98049004103c601b8057030a05bc00f80a11076025402380550b0e393c1278253007a4dec1bd851f01e2419c42b83410e060cbc13885b50cba0fb40a5828b1f2603042a688b685970a1c145c8fb121e23e447b42878182345c460889709d222f20a5c7b70f560f3c3c94037808e007c127825300ae01542c3815b006e3ffc01987350296120201bc0550b0e015c00f824f008e056c01b80f082b7064455d8198806f093c129803d26f6147c428814b002e005401b80a503ea3d2c079854d207a149c706414b8b0e00f49bd837b0a3e050c09f837b028600f40c780bb0d1a05542da40f197fa0152036c871110a0aac439404780aa161c00f8e4f04a6015c01e937b06f601b404a80a11d3205ac0c1807b0066050c0a58049004206a407890671e7e011a078cd3502b603c40608d1714a6282c55e415b8ade212c0ad828705162cdc1538b2285170ad41608b0e850f2b145618679154d056e06089531a2d052e1bd814304a606b493f897f01ea34d48338f3f089503d641c8847079e1f02036c0550b0e007c727824f04a6015c01e937b06f6147c03d8033028603d4036815b23d205340a5813f03261dcc180414b849e00f41bd80330286056c8f4814d0092147c2af803904a6161c9bd814b03263944180928f05c24dbc2da8089014a00841c681a91a6a05c40accc5b146a0acc145414b849e00f41bd80330286053401c82530b0e4dec28f81771cf6052c0ac861f0b6a022401081a91a6a03c44e68170829b021c321414b80660532036c0f500aa00f403d837b0066050c00f824f04a6015c9bd851f035a1fac143806d027e112c05d9008827f056409f813d02aa09c42da83b713c101b6036814b03250a1e03d8033003e06cc02c81ad0fd6015407a837b00ae00e42c38e4f0a3e34d40fb819313820b8416e8e510b060c9c0b88c5b0f222734143828b056e2d942748b5c85172c94522842b16350a1e53382b7150505c64cf8a151426285c4458171138d0a0604c912083ef34d40ac8177029a03c44e68a1513c60aac4f8414d86f615bc70c833681eb015401e807b06f600cc0a180571ffe161c00f8e4f049e094c9bd818d02f203dc07a815b0902172c05d8271076616d432d9011009e26cc4e6898f05960afc59840f586f600cc0a18fff04a6161c01e937b0a9a120405d83b30b6a0316052801b0a4d02ee1bd83b707d60cdc2b7844e803f015c02a858701763ffc06b801f018a152c8a18a77050103160a68055017607dc02b801f01ae4c747ff80f5228629dc15182870b0e0314710816d008e0a2a143c185078103d605d803300ae07dc781814d00aa161c70f801f01ea035c28f80f31ffe0a1a14dcd35139d0a1e2a68587007a0dec28f82872722031471082db0b060c9c69d828b9a6a3d9a062c0c5032d0a1e98e937b030a1204143809714ee376415182898f4a1e8c15587b8850f029c2ee906700362ba20fbc01f029a03d413480570176035c98e803300aa161c1bd804f1d3205ac0c191771d1a15c42b782ef069a0a8c22585ab077903061018ce4803f05340ee80f500ae02ec06b931d0a3e3ffc02a8587015e028c055801f038208042a68f930182387c53b8b77027e063c0c882f108a210bc0fb4275804e3a0a0fbc1c5179a3b242128cda838b217c44183c910f1030602b80bb01ae4c7428f80af00aa028c00f81c10a9a3e4c1a6854b040202ac0a681dd01ea00cc7ff858706f6013c8bb8e8d0ae215bc21a80c105e206340e28bcd139a11cc58c8b00838b071407dc0fb24f90716672823d0dda3d940338c4e81f727145198a2e81833a5c177813f018203ea0a6c0f500ae02ec06b931d0a3e00cc7ff80550b0e3e8c0e181bf225a29dc100854d0a96007c00e839b0546028c7c980ff1d3205ac0c1838f07ea1974177821b139e05342398ce717b22d6462b8349191505362cc814d08ce32720a6ce8519e503d602b80bb01ae4c7428f80f300663ffc02a8587007a39fc72180f503da087c180893f22e205ac0c185cb14ee0baa07ace7f01ae00cc01e8fa3037e44b47fb8e9902d6060c0d0829101ea172c13840bb80ae01542c380bb029a23940e2817f225a3fdc0a688e5037e007402a81c30a9a40f402b80bb038a05fc896838f0736147c16e837b05c2160c2c38e9b26f603cc2a58115069a01ec1008269007a07dc69d83ed064e3ee4143842911d609d43258b5917b624220e2c14d11ca015402b80bb037e070c2a6854b022a007481e834d00f60f020a6c0570176) (ReplayFast.packedGroup 6 0x2b82036c37b006a00cc00f84c3098a4dec045806d017a06ec2c385450a8627740a9812901ae03cc00d80a724020cdc2b782c081e7161c07941bb806a00cc045851f26f6007c261806d017a45cc0fe81bb1c9223520ddc06d006a00cc045851f26f6007c26180bd22e607f41bd81ba83fb0dec019814300be1fac04393610356251c029809d15f102f60da81af1f462dba036c08b006a007c261937b0a3e01b405e85870a8a150c0a981290306277405b884b069a3e4c41181c781821fe43fe82bd100902f6036808b003e0dec03e8115030602f40e3854f1b523984146860f1086030440141c786f6147c0ddc037016d02f603e803501ae01b41bd80330286007c29580bd0c5a06a434f916c835300cc26184c50112029c1c792010a7a0cc400e804f037502f6045807d0306045403686a710b602da036c08b06f600d40198143003e131428f81af0aa615442a387eb006e04a40b58183017a0a6c0aa92af09864dec1bd851f13ce0d7c036916c817b130c35386ab0ca2180412b916d01120084047c08f03f9022e1bd80350066050c00f84c3098a4dec05e803d0b0e151c2a2854305da022c2fe813118a201f43ca80f385ba0b0205ec01f098a00d41bd8033098602f407984a701ae071c0d4854f1cc2183c53b801b015106a628f920311ce06a20e3c1af1c2d04c606b84a681e7130c2628249094d02f601a801f098613149bd80bd094e125c06b80f30a9e054c6aa40f38d56277c35140bd803e131401a80bd06f600cc261937b0a3e03cc8b9808b0262153c0a981a9806e26b20a9c37b0066050c02f936105d904c61bd814321ae3a7c13886550c021a8a079c4c3098a0dec2a884a7092e035c02686ab0d461f6c2bb9176806b00d42c380f3128600d42c380f3060a389c00f81510a8615142a3803d098613141bd851f02620fd474d83fb02fe071c1278301251e0b842c181530352418a0a9c79b02a61e64118879c838f13149bd837b0376029c00c801d1c9a40f430e86170562030447582ad056a237a098ce2700f604c43469275140904c6918813081e7147c079801f006a071c03d85430a8a151c2c3803d09864dec1768129049a093c04d80951c9e0a1c3d2879b0f721edc33c80c0850f00d401e85871c9e007c9bd84c30a8a0bb42a185470a3e40f4831834d20aa0b8c32e848105d109369bd801f098600d42a2803d05da01ec2a185470a3e02dc143834d1f2620643d241c7803e00d42a1858700f6071c2f285e705162f4a0e3c07b003e00d42a185450a8e161c01e81c70036022481e916d0c3a185c1268e4f05c50936918828d0581071e9bd801f098600d42a2803d05da01ec2a185470b0e13140988e4f054e0934425828b139904c6054834101461c0c71b81bb003227ba036c3b7088d00d603683c907ea147c1bd868b038e00d400f85b907e20fe496081310376006400e82b887f301b401a851f06f60f242dc83f107f61a2c5aa801f21ae0d54705806d006a147c1bd83c90b720fc41fd868b038e2d5400f84c526f60fe2158c8c311620ac445943fb812a48c21fcc1bb014e006472943f5830202021e5c45b12010f2603d806d0792093c04d80a1003e130c262860108750f2601a85b900f60dec28f8b55003e130c9bd83c90a9e0bb401b88d485730dec28f8b55098613149bd854f0a7a27ac3078b771c9a029a01ac06d06f6147c5aa801f0986131424e937b0a5608040d781b90aa6154417582ed025200dc1e581810d160d2481e89e705720dec3458b550042202401a82271d422e8a1a4c7a30f420ac43dc42b996ee185c2ec424b91ea2824497406d80f60d241bd851f003e16e412582b900da00dc098c24f0a3e0dec34582ff137e130c1f9879702621a121f9c51f06f61a2c5aa90d724060d54127851f20aa0c04831808909ce45b2036c01f069216e4125807b00da3924153c2a707e60afc15988e087e722cc15488b4854f21c443582a710e501b600f83490b72092c03d837b0a3e00dc93a806c85730d242dc837b0a3e2d5400f84c526f60ae41f881bb0032394c92b43f191ca0a1443b42b9803e0d242dc807b06f6147c5aa84c50572153c1f8916d0c5a183c3068da9102201221f8c08901520d041c787a70a790ae61a4807b152e0a1c43982b910dd092e1bd851f16aa130c262937b202e092a1a4c01f098a0d241a0883286930d2400f84c3079617cc9bd851f0aa614ac24e84c504020bac81e89e70faa2e8a1a4c07b0a3e0dec9bd801f09862d542a9852b093a131410082eb05da00dc2a881b906920f2c17d8c63094d0f2e00f81b90aa20f2603d88f511ba0af4497434998a22002196c66b16c50bb602f8d2a85d71bbc3588b97081a2e1a171c28b018222d446182ab11650b0614582c085bb00cc1bd856f0f020cda165c8f5125a19cc49842c181820a1e45a92e5118509364398885058221aa0bac92f125a19e447a416f8a9615245ea81c28263264473d857e81ef1a1c2ec40f1872a3a3202bc58d00ab2c4457e82b11679011e3818e08806f212c4098e42803f0dec02a803d0b0e015c00f8253049e393c01b809b137e027c06b883b06821c0c1978ebf03ea011c2a585491caa06f400e860e808f035c03d937b0a3e011c0ca82ed05ca04e414589cd00d9011e06b807b02ea120407b90670cba16d4145815519ca2734171886d10e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23a00cc4c30bf60054019801f0ada0dac86b80191f4606dc05b885b058100661bd8019036e013c8bb856f0fd2071a00cc01901e2030440287fd05561fea078c14903060c1a00cc85b1ede1fa400c8ce481230dec00a80330286007c2b6836b26f6147c8098f93012200cc0a18f7107ce00cc0a183e522da1f3403e80f28123007c1b5851f06f60054019814326f6404c7c983e707ca45b42af8a1d1ee203c4949860301ea06cc93f809100a503d60ac801e81e300541bd80330286007c1b5851f26f6404c7c983e707ca45b450e855f1ee203d46ec804f01e103d61f3803302860f948b680f504a605620d4d11900ce041c6a24159875e177207ac3e70066050c1f2916d1c9e180c7fb81bf04b6096457c4019803203d43f682330fdd03d611b82350fed00663fe87f10462201a00ac52b0d3e056400f8019248e0dec00a8143003a006c9bd851f01ea396c0aa8399098628744c1830525660c020acc01f0032491c0ac80f50352161c98841a9803e0064923805d00f606a47cb8c708353007c00c924700ba01ec0ac80f506f600540a1801d003615b49bd851f0732055472188e50bf631c40d8937282df491c9598e430511056602e807b007a1eca07ac37b003e006492380150286006c9bd86390c620e6200cc01901ea24ec00f801926f60dec28f816f0b0e28745aa815882df006418280f482b301fc2618f710f664d8a0a5c7a50f4628348d440f3869a094c1e040498ada4d8c3dc87a5141a32c473c8107057a1e543d08e4f013602840a54019803e03cc50e80f50032095c1308300803303d40798049003e147c50e837b003218c42a5831701671a2c2ec4019803e03cc50e80f51c4e012410b837b02b216847cb834102de0c0413483bd00f60cc400a801920b602cc2ed88fd11fe0f0c431415981e6147c00f836b0aae287407a8e27009205649bd8f7126c6402c09180151cb20d0420e89c11d1a09a47f840f581e6012400f856d02b206ac13081a90c72392407a41a98356096400f80f3143a180c47282610092085c2b681b10b3a3e5c15181a88363085c00f856d02b24dec7b880f526c6216c7b7807b0fd21e743cc87a5046a33920d5c0f301a603cc024801f0ada390c10b815901ea18e47cb81a9868201ec47188f10556242a0b7c5a104ba09441de905b066103d610b801f26f63dc49b1807b0f461e9415587b30a961ee2024c01f0a3e05641b58a1d26f60dec2ad855f01ea00f4809801d00ba01ec0de88e521aa01220acc26b02b103ce26184c5003e4dec079826b04c23dc49b1805d06822e22079c4c3098a127400f937b0a5605640b780f31ee105be1a0801f26c601745c4415986f6147c137822712f103ce5d48bad04060baa062c0f3018603146dc8d6882a74c9c664415199d6331c0968cb4828f03dc672413f86f600cc0a187031bea0162098cb5f065a2d8207bcb33158208dc53f40f59c9e387c0e140f393aa370c6b540c588ca115c6b340c388ee47f42308d6c817b22a445f823111a102ee20b8463248902160428920812b24b4498866b125d0216498866d125d007e9bd837b0a3e007c02e836f1c5a085c81e809500664da40a180850dfe0fac2938d3322da16d43e682530ba605bc0259142810b007c04a8e2d00ee4da4019836f00ba40f410b903f06f6126c1a681470176021486b8b4505ba3a6424280bd009e0fec69a9063058d02f61bd8033028645dc3818e670ae20bbc82b8034810b0dec0198143207a183c042916d036206a41c9804d1d1902ee10b836f00ba147c3e689690ab5025600f903f0242259c00f408586f600cc0a1936100420e5c81e406d96261aa42d986551be900d61bd80330286016474681ab0186087a00fc0350066007c0368085012a24cc0db8052812b00d4042806d06f600cc00f84c3098a147c04a858702a20c1406b8fa325263c0c2538e71035638841808e9b0b060c9c69d8d35077e025c3d7409586f600cc26184c50a3e1a2c04580d72526129c13b859a81170bfc7869006810b01b401a8033003e0dec28f80850372093c49981b7036201643f5808b0b0e150c1828e990d1a0c04947818d02ee0b842c183271a7634d40ac89a8811700cc0d887eb06f6091412781b90a3e1a2c01b830101ee0fca042c06d006a007c26184c5010a161c1828e9902610216036837b003e130c262851f0d1609cc253818100f901b601a8033003e01b40db81b1010a014c7d1809b01221552042c06d006a007c8d1803303621fac122824f037202142c385430116026c04a80a1025200840c1814901ea0304120408b8a8615142c3837b0066050c26184c526f6147c03e80d7011604fc05d916d07660312045c48103ee064a042c06d006a007c0db91a3006606c43f5837b0372131424e851f006e0214310808b013603fc04a80a1025201640108183077e210c07a8327048215e40608653017a397c5ab91f5138502f622d8467168639aa045c01f006a00cc036851f06f606c43f58037010a153c262808b1cc2183c53b801b04920292045c01f006a00cc03681b70a3e0dec0a1824503621fac01b80850c42468c12784c3098a18b48b68089004201f406b8b13014a01641cd920113c21ef45e68c5b10fe133c113812b213619144634085849e06e4122837b0286147c86b920306aa418c044808522da055430f83950cb6) (ReplayFast.packedGroup 6 0x15642ae814309860d840269031013602da042c01900a20dac00a8b750efe197c2ab81b91fe6048c2c6808a80a300540df807b03ed0136291829f05ca3b5c94040398e8a4a4a017c48103ad006600a802f06de38b481f915f042e1dfc2ae8181022e156494084c300322dd467280b7036e34d407b402f805e02140198051012200e49498d3509020c0413482db009a06cc7b3404d80a6010c7b3403983ea17cc00a822b1ffe00cc374866500723c240e1826922ee0cc48128dde807306340c080391a6a05c40268735139901360c0818d02ee04540264091805e01440428fff0066130c0dc8d35090202649498090813306040c384a680a302147ff8033002a00bc49b8559098602649c18fa309e206dc02880a6813300cc0c081870be61d2c19b839524020292042c015005e1ba4713807b010a02643ee408580f6199468b81d7010a221c0bd81150f21026603d84c525c5013607d8bcd18b61184098402f805e17942f3804996ea2f4a017c04903ca013404c81a7036607b40f381ad09020a6c01782e51f5106b60f381a703ea0054019804f22ee0cc49a5855706aa4ef204cc015037e12047ff803301ae1cd40ed81ad045e0e5404c83be845f057c3f341db89020a6c8968a770545013600a804903ca06fc7ff81af0aa614fc26181b5037234d4240892109020a6c019822b009a0d6c010839501ae0164148832503b600bc1728be3032500be0178e42809b00cc117804d0466099c3a580a7866e0e5490080a68467380c721805f06c508be0199192837f386c0fa8e1f1c9e00cc0df81d50bf6180c19b85a113250796024807b03ca06cc47286f7078203b472141e580f60794117817504631f7468b422f83ee07f67fb883a83ef393c0a341f5869e0d620f2c04900f613140dc814786820072024c5590986051c0db8048828f17ec69a84811372051a042c181030a02120ecc0230bbd075e490892d0ce224c201bd281006d045608a88ee8203018408040c38cd2030a0e3c5eb0bad070e1428944837b0de413241bb9bce0b9a0d8c4b515b906ae00a902682fb00c43df416f863215d20b4c05f211d0566137815882c307c45a68f871bea01f46fc415984d6089c4c6414b80f6052a0aad01f082207bc0e1414b890234d449041499c922a5207ac2bb160503ce12f826f03e903c67278e7320b63ada070c07d1241033e82d9292815f026489540ad83da3e1c84c409b8112418a048c22f1ecd022e59e89f3056e2c4202ad12b0145012e17a80548093120473a401f80f6241a00ec90b159e23c200cce4f0fae02da00ac51f06f600542c284d71cda006400e8263153d00761bd84d70b2e18342c2851f1cda2d5425d937b003a099432981e90a16407c2e4905b113a16d200ec58506f6147c26b8e6d0b2e2d5425d8f0f26f643545b486830d0e4ab40eb81ef03d20ee40704019802a161428f84bb0d964524295855706d6006437786b1172e3cdc5fa4019802a161428f84bb0aae0d541bd84d70b2e39b45aa937b00320994329865903d2142c80f912b20b60cdc1db88090bed006600a85850a3e12ec2ab835506f6135c2be89e1072a202200ac52b0d3e007c00c9247002a00741bd86310c72006c1f1803302864dec2da83a720c90076295869f003e00642b6801d00921c2c4c481610fb1012600f8019248e017400e807d0f720c1440887a50f6e19e45068cd4803b007c1b58019248e007400d8015006615b49bd851f25661f94721815500924a4c02581d902d21c2a025d2b3060205ba024c3e308f610543f292b306f600cc0a1817d02d62bc47c0821f097a175c0df40198a561a7c1bd80150066050c00f836b26f6147c00c804b0c7218dc31890130b6a0c1400d801d01164a4c1808eab0a86152c0e089bf02460122045c181030e309a025c019002a00cc00f837b0a3e012c1828587232a1a2c10b807d0115012e00c837b002a00cc0a1801f06d64dec0258a1d232a130c0da8f71011e19dc81a404b802a0dec019801f00320dac02593631cb6023c94983011d56024445c8e9b00a60c1c0d980ae8123023c72d841b082a02841a4408f8302063420d404b80320dec00a80330286007c1b5937b0a3e0f9c1f28f7122da157c2ab804b0dd2023c45c8409208a014a047c01f002a006401983e500961ba4949830104d20ef416f87cf07fa3444214847319ed012e00f837b002a00cc0a1801926f63dc474c818d17b9006600f856d0122017400c86371c92012c03e814a80970dec00a80330286007c00c863926f618c42da809100362b8a024c3a701490066048805d0032161c753801f003202441af8aaa803302441af805d003e0dac28f80490032157c04781b300961e943dc82bd0f41012e02e835f0092005400f804b0136060c057409b86be0dac793408f803e0dac00a809100ba0d7c0248019003a00cc0df808f015a014c04d8f20815b007400a81bf1022007c1b5851f0abe08043d8835f1ffe15b405684bd030610741cd8b591b6635140838a1e815b0174627408f8122007c1b5856d002a01741af80490a3e00642ab881106f600cc3f4884b0ade0cdc7d1881102920ed422887e3029e0d7c01c836b030610749a6839b015a023c399872b0712207a047c3d307aa17c43fa85ef03ca1b140674049803e01f402440198122007c2b6837b0a3e00640dc8547006e)) (q (ReplayFast.packedGroup 6 0x1a5a029c02f009e00540298dc11ad232346c580b185f20266110820510423bea029c02f00a6005468780991dc61cb437880b124aa31e2058c10d227d026664180991b05014e027802f002a31b46bb8d5d1aca014610292bc80970824560402f809e19a402980e101e200bc18289a70cd228341b58465002a430410080510c920ddc0258d2f1282040c096842d01ca1d02028cd910d8e3532017c0fb01e20dac070846500a6013c3348015022a19240178305141a014402580b118e9012e3348b3f1fe6197c02540b1840219a4506830507d202fc00a812e80a30dac33480150efe2cfa017c04f00a6038407880fb022a19242328669002a0c14506805118ae04b401780b1167d0146029804f01c203c407d8115026234843348a0d04020ddc3248465002a009c03486b90e4210b40288d2e82630454324836b0cd200543bf8305141a2cfa08ac015022a3242097cb390cbe39a418a4115802a36440978d4d05f211940988201022a4462098c2f90cd20c141078aa8825f059472b913a822b1afc36c91f3242503ee334804f090e014c070866908ca00546d2864905ee00ba078c0e100a6013c33484850cd2005417b846501e203de00a8cfc81e3192401740e1809e3324029c05308c2013c33480a7890e029a06ec669019f121405340c1816a3302029c0c10c92013c02984610cd20054243866905ea00ba060c04f016f0054669409b8c922b62029c09b00a64e6c61f40b18872292a029c04f0cd200542428052814f0c145068b3280a711843348ce30c92014a04dc09b009e029c66b864906d60dcc2308669002a0e143938f65223208043bf933a814f0054678802706e6118400a8cd3021a44f204dc04f0cd21214230806101c102668b58b151b61012e734804b0372155a028c22100a2397459f85f30442474c57640919afe022e83a91ce810b0a5c5904053805e2d8c1788e690ac226e2028caed0cca2b92027c04f0cd22ed400c404f8cd214ac3778018807308ac468402f96c61994599401b93a20e1200cd3990032030402980151ffe024200cc053002a0064734801b0072035c01786310c72048c613804f0b6a45b40d1902f14c2103c7c6898302b5013e4a182ca8087010c4de8a9b055e2a82021c043058a0acc57a404393d20ab44eb402f8032014c00d8039002a39a401740398072010c0f88411203e033a021c6dd01e100e625d8551051a39cc72780388037014c028812301ae309c00d81f1009e010c0c68f0904d20ef4058404380320144029801b009e00540458e690109006e028808b0246014c06b8c27003218e431880151cd2006c0c6894322da16d402a89c104d2214c06b803305024afa00dc0510116048c02980d7184e402c00c86390c620dac00a8e690136103c2058179223e029405591e10036428444f80151cd2010c04c9011040215041b183250362262c2da8bf71a7e2e7c9628bfe8133154404c8ac88117048c02980d7184e006431c86310bca40c48b685b524e2255c045409b9532026c33e867516e5026e54c8b3f0ce22cea04cc2bf05662c42045c0530032026431c85fa80a3014c00c801500a24b040c6818102ee061c407809b014e013c734808a814f026c44f8d350be639bc00a80a700aa39542d484df13161e4450840a7898a130c1d9923f224101460298015003239a406b80510137172431e84110bf6407c0f784bb204629dc896409990aa227a029c07b002a08ac0a5900b00a633940608cff2496026a029c14b003218e43188015045601ec7348099014e02dc02982ca814f402c97140998296006431c863100f6029c04c80b78112250c81887570b69026600c807b0296029c25d80151cd20b2c80f809902a9029e80581230c7218c400a8e69014e110496080891286389c440906d22da40bc3ee812f1a7e08046c692c518f5029e2fd82ca813732bc6eb92c51b6d014e02981ef0821026600a80191cd201ec16585e50a8212ec0a58757174e0522044c123184e02241d389bf0151023e01180271861022e4838b4f16a206343388b46810b2cbc5a7867316a1014669a84811531010e5148a2d13e5006600c84bb010a3ccc00c808b19ca12ec042836b0aae0d748a680150456085c10081f50e9a010c03d808f00a20e6c9258caf16b236da047c35d00a607bc0d983c1250204640a6408b802a006425d808506d6155c32f835d229a085c0fa804300f6022c028892f126219ac336892d0fa22482045c07b0495021600c914d042e12ec0fa80430295014e45488f5046a2342021c33d006616fc0f880591ade03748e88ddc803300640218049824a40fa021c01906d6005402184c5107607f41d28f970aae40c432f8943009101361b5835d07ce0f948b685568087013400a866500321ba404282010116010c0478090808717cc1b5803325260c04134809900a605fc0c580430832106c1e28e4706ae0cda04cc1b5034e07d42ab815f26964a52047c341039d022e1b5808f00f60d5c1ae83e707ca00cc2ab814322d902162f9801506d624dc2ac92030aba12d43a5808f0a4601440e3833700664b8a028c415030a1072026c051010a006400a8099011600540268147037206cc118404d86d61dfc2ae804d05c502660428019002a01ec045c08b0402024667f8ce50122313c9628d10812336dc644916b1629022e019836b126e) (ReplayFast.packedGroup 6 0x3be41038f23036e305c68181e1024205e441541b78a6e1b3452141799d920b0c15e89a50366275a08ac37308aa0f6488885ff0e4e001c84340d3a2521c9c7b2894e803f034c00f40fba70605e2069c33b0432081c559401f80b604c400f845b0102057c1b991031e6502ae8248ed6803f016c08a813101a6302c00f911319521ca40f086b50002031c07d8f33075a048c05581b9036e084452a40fb88b60dcc64e848101f5034e09880d300b5045600f811483cf0dcc4b141e5a0fa292208ac05b026204540edc47f08b6075e103817d84322b0208ac05b02620454228817d188a11441b983850e4e0f64843807b0f6905f61b98161870a1c9c7b28213162e019a08ac05b02620dcc0698115180a325c5cd8b9908b607844228a7f11ca1bdc07691b518b104561b9845501f70f64422899881a70dcc1c1872704262c5c09940bf88b62d1a038c03307220e343bc802080d70d3c418405b99f601ac07d805b00db049441580711e660eb44b89117037202a40c48a79002e3e3c0a1405b80da305403580fb042201b402d8131017e36fc6e2863f0c5607845468acb11ca06cc7138b09167a0aec2c68a2b022e390a05fc211024220ac67c81e1017e114467a862b01a612740dc81b5244a29b452f40d38c560f648ed839b07fe045439d40bf824220ac10880bf093a06e40da8a5f134a0aec1649224817f0da4090821100ba378c8ed8b6b01a60e6c1d480b305e208f40be86ec81671a7405f80b302c229bc4d282a9058629a412a8a8c817f02fc78986ab1096468c41e8a5f14d20a9453740b386f63cb4328860f01661a9a0b0c8e51fe903ee036821101f50556089816080db01ac02d8131067600cc103806d063e46f41a7835506620e5472393b11bb22aca036cfe1067600cc03693051d1a05fa036c4c7096e0cec01985eb072a05547d693b11c8e062424b818706360d3c1aa8ebb1012137c5a3806d146d05868b7896c82ab37940da8207100501ae0b081551c4601ac03f4155826201ac03f8154839f0da48de8e1d036a3eb2035c161026201ac71181558906075c490406b9302120c67a84531992055403581111421058602d813103b602040b08c8f1806078445486f718d2300c22680cb10cd05860e783ad02c1073e1098081117e05841b281cf115233e40f08c1482c3075c0b041db9fc20cec0988483168e075e22f84531acd073e0da832080b7424402d417d9df233d4062c3d908a618ac1ff405b80b604c40628c4282c3020414e40c5867212fc18f81711e86058477286b900f6031467e4161986a443461940c599ea14443da881c81430314490405ba73e016c06b833f097e0c7c8ab835106aa07c42869249216a1e0c9ba90a102fa0a0c0b080a120fa2f344fe418580660cfc28084f9122e455a0bfc4f101ae4ec2098ccdd1a1a05fc0c281311a1633ac7f58c1882ff343467b817f039e34445e08bbf01c9073e68081c992c249920d1cf2d1329061667b817f026206140d18d0d1a163e246758d01037f119c0d6c3a1139618ac45541a39a1a061409881a2830b05fc7dd8cf7026234346858c47042600cc19d8ab3106606141ca80211bb206bc9d88a71233a0c7a0c2c2131d1a0cc4687834f219a141c18e417f9a1a33340bf8cf7037e11d4675923b071105fe67b817f037e06b40c28c2d17c201140e4845112363e5c799897d092507260f083890e4e1ca40ab86b50002031c4b8882f1ad906160d68184838737949d841ad999a11d419d81ac837f04c4685417f82fe34320d6cb471fc2120a0bfc13102fe068e6858c47235e33aa0bfccf702fe04c40d141a79d9a3b920d1cccd1a1606169ce8c1882ff0cec03e890682f3391c18f4147875e0e9c4ce413199ba343467b8179028e04c40bf8ceb030a0c2c7c48d111832343c23f802506ea062e877899907364d720c2c36d1f1204946888bc1177e306423f84d3042206141cd921521c50616289802522b243bc38b87630dca14d4310841b23ae0d7465d8ee91e3105fe67b8179028e04c471f8c47042633ac0138b5913420e6c6888c190eee11fc967417b842647ba0bccf43028d05be03b92e0828f05e40b7813119ee051c6808c1924ca1c9c3888fbd19d5051e03b814682f342440b741718672135c1bd8b5305ad05be6868cf702de05c40bc8c95190649e46034179842634048f68cea82e305bc00fc339003d05be67b816f1942372c3c28dd506ea3f3c8dd8dae82df3f3c6808c47137633aa098ccdd1a1a333467b816f026225d43c28211067a34440b881f108ea127444f8b470a1a0bcc2fa81c9165d05c650c8d0e82df33dc0b28cf7067a120c48d8b4682cb01fc0afc48312b505561038ac0826333740988d0c829b0cf49d0414ba2ae1e140a4c16f106104c667b8131188e084c67592c31999051e19e8906826301f419c8906825f084c8c7412d8ec6160482841158ec620ba07dc07b1e0103c603e8f0081cb11fc53c40e184562a4a067c06f230e298205fc64114e63e52053c2110c563d7a04ac367237a05bc855405396ea063404a402f8cd2013c0178053014e35a46c582f9017e0c144d380151b823524110829701c102fe6b480c5019d029e05f8669009e11dc05340bf80a600bc0278669002a35dc6ae80bf060a0bd44d38d2504420386588919f15c902fe027802f1aba19a40628485060a))) (q (q (ReplayFast.packedGroup 6 0x109477c83ff07363ed406880ed20be41f2047c373041a08b46c091f1185e083419d92b6811331d41068d8907b2114c0aa4055803e04c40428055187d021600f8cd880b7362463a8d5907b2083422c815480ab0834962404b8c5629ea00fc01f00aa33bc0258089011e25d400f805519e604e402d801f00aa04c4025847f010a1854115845b15d5021623f837b006e32d422d80848273007c02a8cf30096054c047c08900aa007c09c8081011d04e602d808900aa012c00f813100f62ac4679408f8c163c02044c04b011e3e2402d813100aa007c09c8151198e44a4044872f0db6118c794413980962f0c04740f1843e04fa070cf9925cd023e047801f00aa182c078408f803e015402d804b0262182c1b9808f08b60e143938f6503ae11fc0d48c88811f182c9aa811907d204dc10c88bf011e28e409c8177155203840ac821f14aa08d45498e7b006206843f540e18c2a0382044ccc7020632d202dc05b00ab012c098808900aa058c0cd807f19a206940e1ce231895069623183730d1d066e044805502c630745fc813106e6012c0cd812506da346c23f802517960e0c4bd90ef0e4e12741cd86e30832431c87190c5224a32fc7b88829034a34620cdd2c91895058e02a80890262012c0b18cd108c60dcc1c1872f0db61a3c625818ba45e02d465f416386e63e245858c4a80ab0224025813100aa058c4ba83730616062c61080250a2626641c190ef07ba1c9c1cd8cc302ae424a0c5c373061611fc0cd8025031506e650190e283370dcc1858153236a30320b1c08900aa012c09883730616058c894872d0e4a1bc40cd87851786144c8fb92551981066e894872702ae3e2483c8195a2521cbc36d8463245e28920b1cf8906e60c2c07c8ccf0f0a334c288845b06fe1c948fb89aa81f3128c1c1872702ae4d9a02ac089026203e403e816300aa30f460080cb10ce44e461e8f0d1eb9058e04480f900fa04c402a8c3d22521c9c0ab8907067a051e83c8c4881f30224025813103b60154627408f825643ec07c81470df22b34215808e828f04ac87d847f1582109c047c3951571022667d804b02620224047807f1c4630540128cc900fe310c10980650d7e1b640a38163196d051e6218ed719923d5c179810d023a21ca047c13100960224664808f178e32da07ac45f245d023e05a807d188646bc0a68cf8811333fc07a808f0616012c098847f011201741b6812502a6144c65b83dd028e33f41bb81799f9620a20a3c4d309ae0dec0a38f930afa0f94136414797722ed40a390c4811330540128bb9176a11fc03d8c43042601945ac86c107361d8c09190611f1e431431086350c5e1b4c3ab910b1ee216d467e8089203a135c73687c30329054e092836d08fe0fa481d40f5811e30547f58cf8811f38fc0258cf909463e243568c428097007c0258cef0096341407a8131011e012c66883a10222213207ac131011e0dcc02580f5235a307207ac131011e012c00f80f4822b1cd45328cbe81eb0e844268735021632fa047ccfb0097007c025808f19d1001e0f08007216d033e1b98207068e1cd465a408f8262079c04740a98f0a33c2025c08f0262012c05480cf02ca03d466591290f0a1cb45188d0681eb340c05ec2070179033e054830b011e04c41b9804b17762ef44cc83d707ba32e408b813720fa03b205ecbbd17760c2c1b984a320f242143ad83d707ba1b840cd40a98152023e00f8ce719ea04c41ec808f182a00941d084530c561ce2047c01f011e339a059c121019d023e67a804b003e04c4047807702de18ac67c84a3125224bc78b84c8811f332422c83d9042218ac4fd811105e6485c39d812b02a61c2416682932431016e00f8ce68097023c622805b009602a692e8130811f016c02580550261016e00f8c41009604c400f811519d101561b98027135d012e025803300aa0cf40f88df90492227a02ac01f19ce310c10991190d821d8c83c8cf88097007c6218ce7011e454c35e871319ea3ef460a401f803e04c402d804b00aa073c03b8fe1067608bc91940978066025c04e81c280ab012c02a806d80da25d202ac04b2122016c0b2805b003e04c40258bf91a36344c22d805502423f64415818901060e6c05481e1183902a610081790e0a3412041c82b213a476a02ac45b017a0da402e808306322d6c09083a9076220ac10080a903ba13a45af91a3092e0152054c0b305e23b22041c3890e4e1b248ed81211e9a20ac0da81b914fe02a40f08083186e41fc61440bd9bc62d1c4838183031a20ac4fe8b2f037203d2025c1ef1fc207bc7a1804b00b6007c05e8c6f18124e7465240bd8096016c00f81ef026202045fc837308b624842438385017a07f439340bd86f63e5c3d9836502b20eac18d89110462219c89c93b71c6e089c10c80bc84631ecc1e183cf123224b419383950d12180440493950af5012e00f81ef17f2012c6568ba101c9012e02d801f03de04c422d91130e4e3d94025900d1871012e23f8219009508be22a84631ae107f64108d1883df016c00f81ef02620dcc68283850e4e3d9489a8c4a83df016c22d8130803f07bc7f081ef003e016c0e781fd067601dc91941fd839e01dc48d41f78a5a4412003c007220907d68ed8f85083107be00f805b03de01fc711815e83df007c036801f06d23b6402d813108b60dcc1c2872702ae) (ReplayFast.packedGroup 6 0x31841c187271df21c440458c9b0267119c08583a11e8d034600c8047006e00544e98cf1004e226c053d27b1a0d020626c81eb1bea4ec201bc01901ae00dc6728bad014e3c440408beb01a102060538037175a339400c80d701022fb4068c03306f20cec75d93b102720cc427883bb01a1020601b8019008e029c6728851084a11f45d680d702662e54629813907b6119c04041338c562eb410680670d821afc3b18e0f24c200cc1bc81430272291c69c40a7806e338401b8c3f01ae083442e876e80ab04fc67440378032214406b8047006e0154788863f139a34247f18d1b0c5628ac0c1846716c1015601b8d1b00aa00dc62780370422011c00c885101ae06a435e87131a12048c6798cc3004e1b540838311079a252202ac03700aa32b46da841323d901561fb863f014d00de02a8019006e3c4406b803306f20cec75d93b10662050c1dd8bbb02a613c4068d1bd06a2195c10f4055808e00dc00c847d00a9015e23390eb15bd015619d8467168d00de01b801908fa035c433892107a20f1c1e68907125a2464488883d06523e8a021c21102263ab41a28132806f006401b8c4b19de083c23e80d704322b040e5895c806f00dc00c80470086310406b885d042211f462280550d6631241c187270e22128c4cd830f0c420342021c043042211f406b81070432015a09fd1af1a05015e560895d137a0f340918b5919d1010e4288c3b10a2035c42e804300aa26d40bd8cb480ab048c2de80d7184e21740198379028611f4428865325661c2c4c4817726ee015c09f8635064e3db2021cd3d235e354a01bc3f706e2011c06b801902d60f6c085837910ba00dc021805519de01368f68c4a808708440218c4108ce0552021c62b04220c2c4dd86b3133620b4653403787ee11f4428804d043200dc021805502c9010e108804282d7214406b885d02d626d40be8c5f237635020bec3f7042218ac0be8c55221a350a0bec99b17be31720b5c85106f20fdc23e804d0432447401b804318be47b46a0404387ee18ac02188031596094c293864082cb119c4db4047808e427c023801902ca3e246df8dc700ee21440908d4f0c7e18ac085888482cb006402380bf88fa01dc71a80d70242170c1a783511d7a06640c8865705fa4ddc7e6404799b2011c621406986f23aec0bf91bc80af1a9c355885b2346015a023c047003201a407f816507c640d405f416580d2054400c4069808e00640348cff02c70f8c55540698032011c00a80d700d20d9c1bc8ebb276213c48de406999ce083c5eb802700d21b043728015105247b46de415982122e12023c04719b1054e06b8138808f011c621415190a22f320a5c62b07b6270a09cc7850ca600cc23e833b27623a3438190df07763a82023c04719fd02fe08388511a9d011e67d8047017e0062078c18521c102fe05f8cf501e2041c5eb40f188fa0f8c67e821300ce1b043b1910b0c4203c471e8ce681e32d64068c39b20c102fe0898213017e019a023c01908fa0df44fc865301a203c45fc8dbb0e16262495983e3076e011c6d19377027e0c9c2bc836106a6462410492d8808f0cec02381ed027d03c600c80d10f0a084c7d8847d13f22ed467a8cb719f21c2c9598107027a04c4673833b01e104c6251889281a3006467d862b07ee3ec45e6821306fa32dc1ed8219006e144c14b86cf0e7a035c5c58958817f33f4360876324c633ea048c5110e01021679685d880ab083c49a404d82d606043ba835f0d35006600f909f003e3ffc00c8c410032013400f80151946021402a8c4708b60e043938711011718dc23f812320c24d2485940558032311c00f8019009a0054626894b1889013662180198116007c02a852b0dde0064091852b0dde11fc31b90352116013202ac0550116007c00a80911b36360c8f18d92812301540458cd706e6116c01390f10f8e0e6c8e4913d020e34c202ac08b003e005402a89d31a1d0156045809122261c9c7b2873500aa083c0334091a592022e00f8cff002a022c6c88d8b0122362431b8be7175a08a402690348117022c23f836b0c6e422c6738bb5009a081496c408b802a02fc67a8ce7011633da05fcdbd1b8236941d0845310361cd46a64085974a006202ac113020e34f200fc055003e338202ac05501a202cc0428fe112e9021604280b3026203442418165067602fa068c01f19ae04c400f80550166034466c8cc519b603ee185837322521c9c05a929919650346098801f01a23362059c055003e33940988cd9016603ec66d847f024a0dcc22d83810e4e055c4158201075a07d207dc131003e01540598cd901a744443938ef908aa0f6431580d30806080488740d382ae3be43158539018902ce098801f19ca01540598cd719b203440698cd906e62a8c1b9830b0e4e1c448ac839b19b611fc0dc40d3985e116c5c1830b06e60e0439386d325323092068d25d19ad02ce098801f00aa33647c4807706e605bc0f38d811b2a116c251837f0e4e1c440594081908a2b1c63f405b9fc600cc19d878502960d3c07d833080ab007c672813100aa016c66c80d101a602041058f0081a73f8463980d31aad034602d8cd90416116c23f817c811f08340ec40898bd20cd202dc08900b60dcc0478c65119231da047c22d01a6356a044c089175a0dcc0478b9518ee31cc1ec862b08aa0e1453d872701fe)) (q (ReplayFast.packedGroup 6 0x1f8435c834306e637cc0268d0d1f621c2c65f812b020e039a026cb590736009c3f08373235e454496b8d0a8063009c01b8019009a33f442480770062162c0298cfe80630064013822b040a33f4424859108fe2ee47c48019007a08643fb81f9196e0fa408c813701ae47340f280ef010e00c40104077809e163c23f863706d6475c0fc8cb6809b0054013801919f60814456851319f2162467f92f519f500de026909f009a00dc00c807719de33a4233816f009e163c108862b019e04e4675810b01a101de0268077029a00dc026803300ee006401e804f0b1e0dec0a180f71a06341405e8d0108fa035c090938f1f4503de01980190b1e0dec0a1804d006e013c0378114815b18ac41b922c80df01dc02e803d1c6a035c0908fa30e6a0d4404c806f015a29840d982fb0cae29dc0c782a101ee042c21e40f7a4ba32ea068cfb1196901360268ce9009a310401b804d01a233c406fd0a90e4e3d9489a40d1806e013400a8cef0426119c1c487270e6a3d947e28cb4809b034462280d1009a005401b80272036341a068c04d002a00dc06886b30e6a224461d40d181be00da034ce290a6d013671f804d1a0a04fc622404d817e00dc39a804d00d2299461d406982263ab41a58068817f081c104893480d318ac1d084050e761cf43b186c30a6e44d42518c48806f00dc84f806881331a4c8c1406980d205bc01b4069806e01dc00c858f009e017401e8e3502421cd41a7835300de1744530803314ee29cc7d182a3015a06cc17d843d196e042c67a404f8b2a00542c9403799ce310c1028ff8803302640348037002a006402780bf1f120dac1f1847b19b2034461f80f702a1034611580d082a3361c10492ee81ef3e7498440bf806e427c01b801900d2005433480bf0ad603dc6398c7718fe1acc185837f0a321c9c853873518a503de01b8015003208ac05f806901ee361c6c0861506ea432c28c880d0e4e429c39a8d2c81ef01a405f80df19b502fe0348c75006e006402780691b12056479a8d7e80d301a404ccfff006d01a601b80150032013c03480991f1211ec11580bf01a318542398aea817f11ec05f847304422baa05fd2cb1899026601b909f003201a401b8015013202fc6208375061631142368519215e1cd41ed8c3a817f006401b801500d2026405f8ce910421c9c86540bf817e01a204cccf1189a037c6834069806600dc00c804f06f2050c00a8669013201a41b5847b07c608ac424880b14820d8c2908445076e4d840918e0680d300dc84f80370032013c04c806910920342034cc81191600dc00c804f07420264645846900d20bd4945873a81a3054417a820f1ec2019a04cc0f7006d01a60a8931e80a70bd404c4037803201a401b833b0cd2054c02993931a25014e19d817a808f05ac496403781a201a47f080691ff600dc00c8669008e15ac034816500a6188c6f0833b02fa2d1a029c047006e0064334856b00d20064334863f16c20624019833b276203c40294047803219a40348165006e31d46c48d8d0c4611a42f78113008e05ac31f8b70808f011c8d28b5f030628a201bc069003200dc0ad86210cd20594019833b08e605fc0bdca7502f505fe5a380538cd21204029837908660cc20becb4f031205ee07893b082cb0cfc0a9415b803219a431f82071ebd00de00c8165003219a40348037125e05ec19f91a502b505ee00c866900d200dc0a9919902b7056c496416b94ea3cc201bc037003105963118cf482b719a45ce415383e212fc8e0850d203e1f249ba40378cd218fc31282f5167a00dc0c681511a6a2d8209cc96b1dda0d2c8c0837e81170dcc623406980d2022c7c48153027236146cb873514ca34da0a9c1390032022c17a8f890cd201dc31f892f11ea189c0b78dcf0dd23e4209cc08b01a300647c4807701a104ce56f8cb48073185401c40d18cd218fc312892e8117022c670808b19ae022c61f806900320834977408b811633bc0458069189602fe9658018811701a4045801905ea0cf442e93a10312061c2398b32811701a4045801905ea189467684730bde4d04768408b80d2022c103801925de47fc3c28c4c811701a400c821125de312423984a30bde0bd431280bf0d0101a666c806901a201dc71a835101ae3e2400c81211b7619a431f82f50c4e28ac59e810b0116352a068c06900ee048403780d71c6a00647c486690c7e0bd43128a2b167a1cd45308a7705462cac1578b0904a609f44e0920104f2056a045d31d0d1a4052034ccfb1886084c67380190c4a035c6218069011632dc083893c80d333d40348469241232da05fd3b90f19022e334885120da4c7437c901f0baa1a345ba406990a233dc6738f0b19e9011e515818316c100de34a8a2a803300dc7dd8037008e00640348cf31f123424233830b17a62f4403b805d1c6a2144090835106a60dbc661806f1a360f6c5638d1d00663e8c78187d3015901a600c80bf006f011c00c803700d23ffc6278ce5002a022c1f1847b0826274c6db80e916b1022e6798d1d23c63422034c019006e005403480d1008e00dc00a8019026631fc3598c73219a1c9c38888510116314c4488c76826704cc44d8cd68267338c1ba8cd7004e2afa068c019006e0054068806986ce01a2068c019008e00dc00a80d110a2310409c90cd0e4e3be4388808b187604cc62241398d66) (ReplayFast.packedGroup 6 0x337200ec057002e0074032c39b187e01945ac408593120e341f1847f06fa3acc329870b2566026431a808481330e347d8865306fa3ebc35082fd0b9a3cb4221401d83060f8c02b801700f611fc05280d106fa4acc759801d0b120c345d6812318c6026200ec18300ae005c05280d10e161624329807b08fe0c3420c816d0d4a0d048d1801c81a3009461f806501a102960c1807b175a04f4052418586fa0edc26b8f6c827b1c2c09e847f13f2194c959837d238a048c1a989911d7e4aa2052c05703064b4c03d8025187e18bc1f191c5024621441a786571eb2220406882b311d101960328c3e802f060c0c880570326066c0d18015061a33940178593024a009400a818521de0e6c71190c10a9610644478189014a005c1ca833709e60cc20cdc1830322015c00a8193030a066c4ba41a3830625d40c8419b8c6e0094092847f0335039e02b802501cd066e96e84188327064402b818312ea0f8c00a8125275640d41cd80cf19ca456438983868323015c012801501cf039c61f418f8b1215e20c6c37319b9061e2c88920830b0dd41b98d9a8307015c012927b19b5060614b820b2651052e23d83e306fa3acc0a5417f8e4e3d9408690ec80ef311c045807682fb0f7439140778a262e4c185845b07021c948fc807682f70dd4866872702ae0094877839b08f64184310820b24c1038e28980e282df0dd468340579822015c66b414b86da0174869852506f604949d5847b0fca186447683b71311023e7658f650e4e1b043b18f33093a434202bc08f00da015a047c07b00ae05bc00a8c3f19c2052c0478cdc829730fc5d6801519c20dec5d783e3041a47c40a582190f3505be02b8bad175e30fc67180231e8603441008e8f19c2131441d90b10355015e02b8cda82d7158c270833905ae135c76c84bf09a60edc4828903091a13343a88749095616dc2dd85c70b6a242446c86591d6a407a055c11d0155059608a8d0082bb08546a841158a4e04520a5c023041a3e2c7698f650c421c9c775803e826f050c5d580290d6d04161b283ad1e66455420e40898bd6022202bc0571821038e08283db0416038a02bc05719ad04560a580d3a0ba3ecc1d881a31f7102ce1fb80b2812f02bc95f4057812e015c00a8ce101a604dc66240d3802a338404b80d31966042c03782011e75034e00a8ce101a62b4a02bc097019e015c03f8e1d0402331408a8a0719c104564b38096816711bc11f4057819e025c671811519c202cc02b8cb28167338467188150402214466e8455260e2adc059849d237e163a08ac09702ba0454659415d842e205204bc097187e45046624097812e30fc7d28cb2812f025c5698015187e08b4670415b8436493a04bcc3f019e025a0accb1f10b1036606c914904b609741b38159072a0ef401083a9049e1cda0acc33709be4d2c2d74155853e186c1194153909a33320a8ca3d22c1052e1d4906681c7038c4fd40d78216035a09fccc1002a32fa05bc0b719a104e619c8de30962451c1b4805d05ae05c429381c6826f11bc2988858822b3eac9d140e3852e42f206bc20b00dd03561058346817b1ea488240a18412057204bc113107d02060278485014101ae08d93ae809719a42c4801e806f0b6c16f882480331474939400f9c7e04540078019006e3ffc2c740378032013c0078037002a01ac1bd8ebb0ade0cec7dd8033007a472c04b808118ee31f463c84250095020666d8209084a019c3608f650ec61c9c888882f1b3101ae01b8cd88087083405e4037801e01ac08a8043001e006401e80150f0a0dec0278ebb0ade025c019833b23963eec05f8037011631146258347187500de01b8d05197234041b980e280d73ffc007833b003200f42c7859101ee4ec406a806b0bd213bc04091bd063e0d3c1a885bf0cae391a035c33b00663aec982878700d5025e019833b01ae01641bd81431d1a1c0c23e937707761dd44468ea106be46f441880970325010e007811519ea3ffc0078fbb18860cec67d8113041e019c36086bf0ec6383c02141159fc2003a07bc4f509fe3aec1a791bc817b3ab41a5815480df18ac23381388087044c29b932b151100de02191351eca1c9c8888d0c801f38fc0078cd700de427c0078037187d01be01b800f00de3e2461f406f801e33840078cdb017a00640078037187e163c027803306f6050c03740bd806e003c63a909f001e00dc63a8d8d1f1236246c784a30e6a34bc085814a806f003c01b8cd680cb08346704037806e003c0138065017a0054073c20901a31f84067c37519c502f6104877d19c101960078cde806f3364007ce3f006e3e240078c41006e0064027847f001e01942c7836b0c6e18548eb8205196a041c9668fc080cb019401b800f002a33bc019837b02861b4c65a82131dfa041c14b86c10d7229f43728df326510196673800f9c7e00dc00c804f08fe0194007830b1f1202f4359858f06d618dc8eb8c4d1876146441486e50e360f5c55540bd80663e2400a837b028602fc6258c4920f2144c3ad8e910dc20014879829700ef1b4c61d4065801e00dc018cf891885003e71f800f006200dc00c804f0b1e0814013889b231a1f841b98d0e80a70dcc990404d84423452007c7850062009c01b8f89002a02fc03286c10dca006402787e100a601341a28373001e34340ff8fb1052e32fa029c02700ca)))) (q (q (q (ReplayFast.packedGroup 6 0x4a0410088e91ef20b54250878b0ea613320b6c017003201fc02a80ef00a20de401280a7008a0e0c8ec90ef026e1c9c24e839b02ae04fc83384d70ca63f942c4857900e6143c79682010a6a17d412986210bb903be012927b1996311403bc47504261b5202ac0510092005c00c80b700fe01540e1807588ea451202ad2791a0900660248051002e006402a807500ee03bc186837b02da0d04197830b2182080486c8d0b06e61b4c8da8cbc82db014400b80490032015403a80ef06f601dc02584d702e600948ac90ef0e2e0dcc3b1816c82e703bc1cd904d02e60dcc6888ed502d905ce860820107061c9c396872502ae1bc43a1816d08b605cc0adc62505ea14d411d867f0a1e056a0b9c30b254e330a0b6c96f1a2101de077807702bb009477289a1235e3d941b98d0b0e4e012c64340ef86162f3c68791130e4a1b4c9538cc080eb015400c801700ea11ec1f1836d024a4eac20d839b0c4249bc8ac407580aa005c00c802500ea084486c815d189101d600b807b00a2006402a807506f2009426b847b07c63acc091815d171e134c077839b074e0ebc8f586190b6a11cc32c818f189d03be95984d7037a048c5c780ef08f6471c7f28c4f08e60bd43c488f3093a260c180407588f60f8c1bc802502ba313402e836d024a4eac03a836308360e6c100850f0c424be48ac415d9342084c8a88b590123188496a405580aa005c00c8049004a014405392791a02444c1bd813d009604fa02ac05500a2012400b8379003200940539279012204f6012830d027a340a048c1210122342409f8ed08123135c02e847d0b123f1c7f280911c6504fe39381571eaa3c8a09ec3410e32128c0f0802924da1d62048c1770d35015600c801700a201ec012830d014e49ec62289a100aa084c8a884d716b21b549778621079a34242c48fc71f5e05cc43340198092005c02892791a0a02446868373027a312c1b983830e521ad401290ef073647642e2872517922f14185839f21824134100813f23ee123c28d81e11ed2490c06480cd003104f601293a48123012402892791a0a34645fc847b144601240288851027e49e468281230092005c625807b00a23464186820525de041c68d888110ea16241a04051812201fc0288e2302d90246048801d06ea04f40ae8c190616254460b8179181a2dec36941798a220c2c1ee817882bb01440ae807f1c4605740b6c01d027a02441ba8c0f26fe305a0aec01d027a01440ae812506da1f9431085a31e4505760488bf30122305c09e8375061646da09ec049183a024602880170092024403f813d1c4643341ba80250e4e1b8c2d68ccb160e1ada09ed0cd0e4e49dc7118d04812300941ba90ef0736433439381570e4a024409e928707ae0c2c7b9413d804a0dd4877839b219a1ca435a87270e221c9409e811700ba3c6c0438029269e00849a883d70342190a09ed0cd0e4e1b8c0ab9263105232e2048c39b24ee34149d58d0d0122413465f409186164cda028c051012201141ba80490616009400b90cd12f61cb4877876d0736171409e8b0b1726312c61e8fef0942057461d805f87d2017c08e808720fa20249a88e4b1c8a09c20aecc4b17222e341ba8f7307be0f843b587510d6e00b401584d1255644dc11181df0df50246024801d01220574600802700920dd44d08c1c82bb05744e98b930da5057686687250616274c6258c3b0a2241dc0bd8c468123012400e813d1802009c0488049003a04f41ba8851183a305c60c84550bfd024600e804906ea04f46008c1d182e0244606413da19a1c9c7b2802506ea2abc8a98a508093295c02440e781ce3002024c015009204f460f4151840614640be413d8092014660080510039039e4e9801c8093039c0a8897501ce01240a840e781ce04f400a8c4c81cf05449d98017219a1cb43b686f106ea25ec01290ef0e4e04f41858b2d0a56039a0a8c1510406005a0a8c01502a249e46834151802e0094295830b06ea43344bd90ef0e4e1cb4378876d01cf171428c80e707161c72073c6e30442090c90e823909ca039a09ec017027a08144e980150a563b2c7b2872702a202dc8948d0f11363b8c68e415196b20e6c4e9836b002a4b148e28d0e827b005c4e98015040a4b6a073c0e70a2e1c742b385650c12123438f40e78bc2178c2b440d186e6306204cc46f02a1019608c83e920da41f414f85a50da5007660880178306007403f80171c4630fa00bc057002e01940c686bb19c1007600b8065031a007467281830132049467083830e4e055c7eb820125050196032818300fe388c032801d19ca015c00b8ce1187e331423b820d0da901960c18bad08f60194511809980ae005c00e8098814b013c971409999c2339461f815d0d7501960c1847b003a339402b8017004a033c877839b275601ec2398186803b060c00e807f1c46015c00b801d00ca063461f838323de1c9c7b2809921d9019602b801700ca060c0738057002e0c340528c3f19c208343b740a58b120f8c23c837d1d66194c4c4870b175a029431a8184814b106435086a70bf209da04cc20d021a358200ec66900ae005c0c18025175a11fc00e81250132063400f90ef12f60e6c24e90e3218a106431a8baf1ee226543ab858e813300945d693ab0736052c06790ee803b060c23f8057002e01ec00e80d10096015c18683410796) (ReplayFast.packedGroup 6 0x64014805100720ce40b891c080a300a401c8f43067201ec0288021012e027c28880bd1889027e01480391e86025c19c91c1073612fc03d80510042326c38287a903ee240a04bc029003201446234029a1220064010852b0052135c025807306f6005c02b802119e6116c88987270e5a055c3788743040e056a014d091003213840298073002e015c0108cf10052444a039c01719d5006600c8039002e01ec039837906720cbc483803d02d501ce00b801900723b64184872d0eda1c9c37181571e8601442708c4508ce01cc6264019812e0084295809f09ae00644ba409f80ba0f8c1bc836d06c608ac3a6897508f64eac0928eb30fca183c47685290cae16c426a84b3093206f413881e924a5025e8488017004207246744085802e015c0108ce900aa331a014c7270e5a055c371876d1bfa3c8c2e089ed00524872039c3750042005c02b915b04423c8c840921d0c5200a60ce802880df008400b8057070a017e3938ef902ae06da028c0610072008400b80571dca3d9439383091db100e600b8c41002e015c01080391dca3d943938eef198d00e6010801700ae00e400b80570042084c73291f0807304bc7728f650e4e084c8f8838906122ec4678877708a218849328ed119d233cc1f18589010a1052014c63b22c500860148021183900a652b8021002a039c60f4021805200e403680290072008400b805706d23b6402e86ef1796341468981e124ca4e7423387270e5a1ca46688ef90de21ad400080c7040604847648239010608841cd83a90762346444480d321060fb46864039804200a400b805700723d0c6258d13040a4e748f88cd106e63c446864039802e015c0108c4b00723412010c021201600a2024c2211899008652b801700ae01ec00a802906ce01bc262883b1ffa3b6402480210dee39040288081089a120c48d8669123a017c49184e3123e0c9c432405180520d9c76c883b002e015c03d806f002a13147fe80490042239437b80f300a61bbc04b804d013e0e0c39687290d5e1ad400080c700a2164c03981b1002a014c00b805707061c9c77c846710760e6c262836707520ec47dc90310c5a157c100801d1d92222462340738cd23ff41b38ed90996074c6ef84eb09da09fc24585a90b764c7425686671c8601cc3a387bb05b21e8a04bc02906ce3b6441d8e41002a08ac46885930cd2005c00a822b0f3a00a41b38ed911ca1bdc0798ffd1076131437780ed00e6025c71b8093039901ce192832b01b237aa010c01506ce3b647fe883b098a08ac3cc88a91132164c026809f08ce228c34c85cf03aa0cac057802080df005c02b807b002a08ac01483670dde01cc262883b1db2012403786f7089a390405280a70b2619a404b804d273a08846694097919a234c467809710c216ec13d848d0949029e11588d1125224b449584e3009902961b38ed91076390437b844d1ffa005419381d3269646e40948c51038901be1b38ed9002a08ac44c806f009901ce1bc801700ae01ec0148367002a1bbc262883b1ffa3b6402480510b2619a423e805f00de390400b805711ca014403d801502aa01cc04f846712462474271891e813f05bc6228b151a0d025e46688d309c6233a039c8e50dee03cc00a859300f607540e9827f1d4205140e0406f898a1e6403785e90bca173a037c37906ce29047fe883b098a3ee40d8832b012d017e00b805700f608ac02688cd1132232c2548e410e92234c3bd8e8707a2231404f886080a3005c02b807b002a08ac45488d112523904496908d0099012611581dd03c2012446688d10952164c3a387490cd21d3c3bd91670fe6233c46981d5127101260f0804c8083194c87f857b06ba0c9c7ef403980460102014c0170052295c6774029802e33bc00b805700f6005411586150f3e33c40148c4106ea208481687270ed233ac1c2842315b100a600b8057002a33c403d80390c2a08ac1bc8c4106ea1e7c3ce8205205a22bc1eb853b0a9a0d8a00ececb1eca1c9c8f8838908ce05ba00cc36d024a1f949d5837d00ba052c77088ed04c600f473d8dec802f012400e80170032034460e8051183e0e0c39381571e4641e43128c1b0096308200cc0190092005c0148c1716f2014460f814b12e900a600e8049002e30740148c0f00ab2164237925e8053012400b801d183a0844037810b17e500660248017003a30740288c1f1802009c8d78c1b0032306402589a3184100660248017003a3074600802722a63d9439382130fc22d641c49151073649ec23a8621182e4b4c60740178092005c02a8051003201fc03980a7005205741bd8e23011603ba014c30d002e006403f805500e60de402f8341014a11e44808475199e1c640f08e2f005249b202fc07300a2005c1bc801900fe01540538045004a388c077813708ea032c77791eb0e4e1cbc1cd8f650db63b945c9805e826f0f8c61e82050eee1b549778b590c42114466a839b258d03be022802513420e0c8778137187a1cbc1cd847501961b6c02fc05f02ce30ea053ccd31dde1c9c7118f651dca3132039c01700aa006403f802500a20c3405380731bb6246c0af83410712162409f4073804a005c02a837900e649ec09e4073802e006402a805106f2009405380ef00fe05b41a2807324f6332c09f8eee80e7135c27084210cd2194c7f285890af224c48c580731256)) (q (ReplayFast.packedGroup 6 0x22dc0da8dd901260c7a014c001001e001c022801d187a01f47f08c4508de2e345c88785189200cc19d80891f5a3a3482c80b9043e0b3c0ee80c706f63aec26583b50ac60e240788901120e1cb439489090912120c21986930d5e1cc42f78421121a242c27583d50c9e181424f83a30f15007e0008007001e011400e8fe1187e33140ac8cda803b0dec75d84db00660cec746878500ba0da46f19147038e01c42938e47233600d200dcef1129d001e0008fe1000d005e1c4872d0eda0dd4110921d040e456c2728be8800f010401c80490002001c7ff803e800f0104003803908de00f403e802901ba007a003c039003a00040038057002e374c64c8d711b2e0dd423a801a802f015c01c801d002e01646b080df1af9016601c801d00ae005c02c86e71b3d016600b83750141005e00b8057800200e4003807d0129005e01c8001000e005c1bc8ebb099600746558c7d00430dd40104049803a3412020cfff000100fe01c801d19a100e60078000803b00e4029801d0a5602ec1c287271df2055c01e807d19b614ac014801f00020cec8a3839b007e244c6cd403d807a000201fc52b00020cec6f18029093a4c0400f40398002001c01c803f193605bc58e8d72807f00fc01c8001067600cc1bc8ebb000e0074295905900fa358c7d69383021e4ae418f809d110100fe00080070072007463f40398072007466d403980020cec019837906620eec75d8045000e0074295808900fa02cc7f18fad2706458406d92b915020c7418f87250f6a0d4404e924d20fa22040808c52803b00742958001007201f401ec05b0b1e0204334801e80730074029852b00020cec6f1849d0052007c061915a8053000419d91471bc600cc2c780f709de01647239304804348e48b0401788ce005a00ec001000e0cec01983791d7614ac103807d1fc63eb49c192b9063e024c3d98dd9117d005e23a8c6a800f0cec01983791d7601746f1914709e2016404e9123035e20aa000c0170002001c6094019824e4292003c0070002034400c8041000e0004068801d00333c4400c401d800e00040688019000e0d1400b8057003a0084109800107c60e243938f6502ae02ac01c8066803300a4003800101a200640008c17003a000401f801700ae007401082131d9d00660008c17002e015c00e80210426000479c8c0e800f00f400c80491e22001a024c0290079001e003803c8083000423a8c0e807b005c02b802102c2007200cc001164d001e2288019000e010407f803c80830f8c1b28e3a807b00f400e403f82122fca01ec01700ae29f4010403981fe0414611401d803a00e40008c00807301b400080d11832305c22a806e803b0004600801d06d201740008b7916f60452014c001007100761b4805d06f20004010801d00520f8c09287e506c620ac310850f040214d43b1872d219a307a014c001005200e62338c1680530004010801700ae0e243938ef902ae06dc60b401d80fe388c03f8fc901fe387410080010042305c2338eed00dd0066000845b08ea30b2003c00108ce11d46154001802e015c01080070426008c77286c10d7a1b9435a8001152247c478f8ec3001625ca000c0170002017a003c0010052005c62040018002005c02b8021000e084c8f881a706e6119c0478d00800f001c00b805700420004014808b27120e0a003c0010072005c02b80210052022c1c187290d6a31146238513000e4412000c01700ae00840008073003a00041bc83e31f2e00a400b805700f600e4010852b009211ec0208eb3007a0864103879b007d0006014801700ae01ec01c81e1004200641098ee5152247c40d386bd05e20d0c22886b50002031c0288197033204ac09d80ff151e119c65c405188ea119c6654019803a00e402480190082013c7d880290042311406b8c3a808300a400b805700f6078400c890711520144329847d008239c486f40518052005c02b807b03c222a400c8e1f125a17bc62740498052005c02b939d187900761bc8029002e015c03d803903c20064010852b0b1e1ecc48388a9003a0f8c7cb90e50a12143c49680490426008c54881a7231a3ac4178867d08a24ba468e40498052005c02b807b004214ac00c858f0072078445488950092234200ec01700ae00a403d80210a5600642c7803903c222a444a88d10092008400b805704260072024c029002e012402b4039802e015c0108051007201ce109808e807300a400c8c48805301cc042812506da00a401c8019002e015c010852b19da2ec40f08207029633ac68f837308fe0e0c393872d0e4a055c37186f11e4608f431082ab083643cc1eb80131f3d02164ba8073802e00a4674801919da015c0f08021010a499423387270e523be40ab86b50002031c5268132805301b400b805700a20784010821100521c9c396872902ae1b8c37886b51e4608f415590f3000a4252014c03900522ef45dd836900ba444c0b24051803201449338d0280a300844178d02807f0dec1f18a9d007e0edc4c4852e8073008400b8057007201441ba8615040e01cc0f0924280e7005c02fc01919d90146028803980da005c01c805119d2005c00c80210a2214ac2c792e300fe0d0441a92a3220a2b440394051802e33c201cc019002e015c010802902de0e0c39686f11a0e340c0f08211048d00a600b80570042119c02f92648033) (ReplayFast.packedGroup 6 0x1b5a032c46b0236269c1b78111138e120c85f843702d1007600e80b480bf3c3479280a2803b049c1b683e3217e021c0b4904b086e007202dc141010e046c0358f9911ce48841388f87034246c202cc0cb08d60c8a02bcfe91fa501560888690800f05248de4005806200f400280070006295c86082010042005c00d85111e860114185802500a2015401c806506ee05f40204055824a0db49d587e507361884937831080030004594405380022e72028c001109101360008bb6809300045dc40458002339a020c001196d00fe0008cfc807b00046644039800233da01ac00119f100c60008cf4805300045da402780022eca010c0011829006e0008cfa8033000467f401780023362003c001006100160008cf50002332400085630246000c7c4903f00da08ac42483410b1e2b9a001cc430003001400b80010a5600e405b8475002e0014003801519e2082436a40018036005c00280150a560004626800f016e00646838111207e000c513401b802e001400a8040802f006c01080272036005a010c01714760dd400d80290002003c002852b0dde014461e8ccb207e0e8407f8153274e00844b240298002003c002939b1879006e00b8a3b0079005e1ba805b006a11d400b805b003611d401a8375000a30fc81f8ab519b603fc9d383db2751006e01a805b06ea00647bb8c3e80334e6c002401782fe0e02002c0170032006c03a8001001e0014668401b80320014000800f00521e1468c82210a320dd42708cd124aa080c37686eb0de2006c371873f0e5a1b7c0fd921d15b244a414a8299033a067c2688ef50c9900a600b80050002003c6688c4b0dde00a4682811110b21c9c77c803f2366343201fc02114d500a600c8001000a003c6688c4b0052343423191290e5e1b6c0c54029800a0004625836d0032003c66882f300ba1bbc1f1837906c611d40938021197e4a0414b810324d2278c0e889e8804300cc1bc814300ba046c85f808707de41f40a080e08037465c00cc00519c1005e002800719dd001600d8019000a01dc00b401b800a00e40008061003e001400c8017004e2d2466f4019800a005c01c800100c2331403e91af029a333a00bc0050002003c003801b198d00160038001002e0014007801900521e1401f8513004244a439386610152341c185841e8043001c6638021199500fe01f8ccc8053005c66e80190a26001c66b8cdb00430c2c8824019802e00040078019000a00843c28029265e334c50780c0805300a402286612251011691180b5197500a6000878500a6001c6638ccd061608840a889aa8043006402d801719ba000400780fb006900761b683e90051006600280570001001600b800100320c2c00e800f000a0dcc010804522521c9c66f8195250a340a022c4a322521c9c0ab8711061e01146fe8ab4808b44a43938157094637f4000800f01f5008600b8019003a00140108001001e333a010c37301f1001668580010042003c66e8005007f01546804005842222b483c80050eb61b8405a90f3052e32ea010c001001e333200ec0170116311c22d837f0e4e055c6248a5d0033005c01a801d0032013401e4019803200f4894872f0db6118c000800f000e48bc05a8cb48033001c6754017802e01140108001007e01241bc85bf076a2174063846f0032216202bc00f003d01260248017008a000401983790f0a0cf419984cb00ae341a024c03f002e0114010800119b61e1455a809919c500fe00b80450042000400783790f0a16fc1da803f0092334a01fc001001e1e146ad80b3019e0e84880872910ba1cc499a4021807e0004233800700b200cc1bc833d0666132c01080a880b30004233800700660de43c2833d0666361c26591610e5a1db44a6404580b2005c02f806700aa011466f4067802e016402f8cdb246e340a02fc05f0002003c0df8cce80bf00040078cca80b700040078cc480b3005c01e8035009b015401f403d8002003c01e404588de06b201fc00719d10066394873107420f5200bc039002e006401f805d06da434c28783e306fa0114000804d00b200cc0a18eef0e4e055c7918621095e496202cc05d06da434c2878001040e1e146678e131d221d6c00289151bed01360008cc50f0a082c66f84751d8900fe02e836d21a6143c1f1837d000201140198143007a0db402e8a211ddd00f60038cc68033005c000801d00321e1461f92371891006601c8c3c802f00e400b836d007a00fc669847507121c9c0ab8f230c42189400c8d1c807f00f40208d63019e144c01f8475041636741bf875d1c2501060038cf0807b000401e804106f249ac024804d067a45dc265805784424c32026d0cd0b3e1cb425186f1009a3d4a024c00104423c1c9868ccf09960cf48bb4041807a49ac01f859f0946337a01fc36d00ba0f8c1bc83630002217419e85bf22ee1254294859d0c1e3cac23c84330b223394182828f16e900f60038035198e11d41c4872d0de218547a94035800e335a014c11f0835005e01c8001003e313400b90cd0e4e055c0a38c3e803f01f40a640178072001c6338c73002e321200ecc41000f001c000803306760074030800f00fa41641028034800f001c00f801519c1007600f8001001e01140038015003a312a00fc00100660cec003800f008a007403e9059003e00a41098035800200cc19d8fad0f4e))) (q (q (ReplayFast.packedGroup 6 0x8c6918f3d001600b401581e321e607ec1688224808f00dc01e8003003a00d400a801b008646147724037803a00d400a801b001e00c401480490086005c7f5804501ca004e00780130061007600a804a801f00dc00c801d002a003c01a804b000e0fdc023800f006a015c02284bf006e006400e80150096016c00b805501fe006c02191db073611ac0658066801f005c00e8015003618ac02181e1001e00f4179808900a34e04376400f800e00e400e80150036005c1088043001e000c0118050801f015407f801d002a006c08b800f0081015e01b8019003a005400d804300b200f400380170096015c01a40598086007400a80590035015600e80150036010c02a803d00ba0164022405d80aa00f40888009003a005400d801700fe08444358fc90431014600e801500360f64028405580aa005a028c0510005015600e80150036082c2898007007218ac01b801900863c8c025875f0ec21d9401a86b51c1e1b0c7158ee5008a000c7b480c5018e0e6c0414037806e00f4003803908ae007400a801b0c4619a41fb802900ba011424080550c7e2d8409c804e80bb00dc01e80070072007400a801b00ba1c5470783a1122501767de804280ab007400a801b0086000c011806e806f19a400e801507ee18fc0888471003a005400d8623008600dc00190bb0046452c10a808d0d821afc1eb80410e121b640438054806f0bdc0888471029e007400a801b0c4619a41fb805d0082021c08d8a1513ea12141f78037202a37fc18180a280bb007400a80e30035008602e803f000a000c010801b00c2410c0224061800e00f401f801d0062001400180210036085408685811be1008601f801d000a000c003805f00620174003803d09c20084065900b008a0d0444d886300a645fa02ec021007e00740028003000e00f4018801700ba0114030801b1dca084c36086bd0dca1ad4837917480c3011400b8007007a226c058801880bb00fc00e8005006a00c402e84b90035017600b800300423b94109812d0d81016e003803c80a3044c22987de800f018c02d800300a20424004802100460fdc003801500363e0c36086b90dca37cc042405b80b600640288469002e018402e801b0a26081c7e887611c1e001401f800915be01d4020406180ba006c2898051040e3f443af8713001200847de804480b7001401f8fb10082017400d8017040e0144085800e80a300c402d801700a2006c004821300c201ec018885102460104083878e80a300c40b1803100a2016e001805d005200140a5803e80a3014400d805b00c72144020405b9e220114104847b07c6041c074827480a3016c00480610a56158c2c8807b04560144468405b80b6006c1068513001200840118f11008a2d640488eb080bf002403c400f852e003a02ec00500b7005401f4013801225d2002c0610012004c0188e23000a01fa02cc11108d6213a02bc4a300d23852021c009004100761fb8006801f144c41783db27750026007803d001200740214047807a010e018846b000e005401880030086006a00ec00f001201f4001803d002e0bcc086801d0082007e08e805f10e5007600f801c806701b4035401f801e002400f401d801e002400b803d000604347f0804521da1afc36c80f50072083c03e80350262006c44d8053009e011a004c00900620db4007803d002e00a4093903f0036144c00e804102060a5c3838019178e00e423c90a514461884019803e8013003c01e83f708d6001c00a801b00120fdc00380150036005c1038513001e00f4024802900ae3aa401c4057823601741be816907de42fc1b4907d00b500ce00b800f007a0bcc10892610eca1bcc835401387ee158c0034005829e0012006c649251224c41788e690ac205d2004c0e30081001e0038009002e00c401f800d007a11ac02b80410026006c7a6839b0065015e018800d007a11ac00b803f07b6015c00d92631d4627ea02bcfff14ad003600b803f001e0034428803908a60f6452b801b0a223d341cd80ac801b005c01f80412732022c00d4009806201141d08007002e00fc004803d08d600340208013003600ce2038ea324c5004e028822b00c90036022803f001200c401e846b0742489c39d86e5002e20a401f4009808a005c018800f00423ef4387800d00120102006c85120ea00e2004c04500623ef438b86e51051001e00180170062023c022800900fa00f4006804100260084019833b000e1fac1a789d922f1004e1798058801b0f6c00680210676001c04a834f00364e0c1098b7d063d003623580cb21761af435f86b51c1e3da49138035073601ca004c031011e01140018017007e003c01080090082214400980388013008c0a7804d004e018c3608763001200d48a492630035002601180630d7e383c35e86b50d7237cc08481e11ed22fbc70080cd01922e2c004800d005a3fb416986070df61bf43688135103a015c28a839c811f0e8400191d5002d02367c18e1115bd022e93186f50eb5004e102802306ee0f648169019002637ea044c211047902160c080d48103084429940779fee386c8ed407586d20174293837d022e04ec07e83ef09f63b04453829f011a3ecc82e80af02722392039c339238101c6289820d1d6101be289820d26f1017e1f4811d010e41f402f406d860a140c385406b843202fc45a406785e6) (ReplayFast.packedGroup 4 0x2400d851100220114185801700f6454c1098eb10d72188483b80410232007420c847f00190076000803f000a000c00d8011008a010c011801703e6454a006c0190b220032008c001007e006c288800b008600140018023001e00c410a8025002200643128e89020e0072008c00f00620d94005847f218e01040218001007e00140018023020e3e0c35c8df300720f741bb851123ee004414b80ea804b003c1d680308017000401f8039000a000c0058041007a043402180230a323a2a005c00f006200f4000803f000a000c086805f0086229408e8e450196217a000c0170016006400a801b0072009c02680430002077c31282f5005601140128f230ebe1d843b286b50e261d9c379808108ba19fc34083130622191c2f683cf09420e7c10e803a805700ac01a800f1e8600c2000c0170016006400a801b0002189417a8051047900ae00a800b0056000c021801703c21384027801b005a00dc022807700a62a2a01bc01b1fd6010a016c00f0062430400b8043036a3ccc7f580448057005400d804300160064011862500e100769d680408017005400d800f006200a40248043003a00d401b8003001611fc00b8ee50d7a1c4c70a8a790089002e01b8003003a00f40238043002a006c01a92eb0d7a1ad436086e50ac6009c0268513041a)) (q (ReplayFast.packedGroup 3 0xc408682f3003e00ca002c001000e004a000c011073600340058043000200fc0028003004600e41bb800f00620eb4091804506160c443878019206a0f5c807401980360034007803100220eb400c802f00721174000803f0c920114014804915ee0e6c1b580050006002403d804f16b22434493820109fa103c2af401b801e00c400883ad008a0e6c000803f000a000c021802306221c3c185800d007206ec8369337008100460088017000200fc002820500050046006800b000200fc0028003001e00c40218ecb0d821db45568039002e000401f837701360062006c00b0086000401f80050006008c01c800f0062) (ReplayFast.packedGroup 0 0x28003001200040108015002e001c02f803d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28402 : (runProg 6 (evenMask 217) (s28402,get4 s28402 0) p28402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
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
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h30 h36 h38 h44 h56 h71 h74 h82 h85 h88 h94 h99 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s28402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4346,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z5155 u36 36),Z1095,Z1095⟩,⟨(R Z2351 u38 38),(R (R Z6713 u7 7) u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3102 u108 108)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4764 u8 8) u56 56),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u91 Z1423 91),Z5400,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6993 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R Z3290 u56 56)⟩,⟨⟨Z673,(R (R Z4861 u8 8) u36 36),Z673,Z673⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5610 u36 36),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2688,(R (R Z7158 u7 7) u71 71),Z2688,Z2688⟩,Z3578⟩,⟨⟨Z817,Z5026,Z817,Z817⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5982 u88 88),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2857,(R Z7646 u88 88),Z2857,Z2857⟩,Z3866⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4506,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u21 Z1152 21),Z5182,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2382,(R (R Z6747 u7 7) u71 71),Z2382,Z2382⟩,Z3158⟩,⟨⟨(R u74 Z504 74),(R (R Z4789 u8 8) u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1496 u94 94),(R Z5450 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2547,Z7028,Z2547,Z2547⟩,Z3311⟩,⟨⟨(R u74 Z708 74),(R (R Z4885 u8 8) u56 56),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z5689 u56 56),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u101 Z2732 101),(R Z7299 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3668⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5082,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u44 Z2128 44),Z6092,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2933 121),(R Z7744 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4654,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5242,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2425,(R (R Z6891 u7 7) u71 71),Z2425,Z2425⟩,(R Z3209 u94 94)⟩,⟨⟨(R u91 Z557 91),(R Z4810 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1515 30),(R Z5490 u56 56),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2584,(R (R Z7066 u7 7) u71 71),Z2584,Z2584⟩,Z3378⟩,⟨⟨Z763,Z4913,Z763,Z763⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5757 u36 36) u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2788,Z7359,Z2788,Z2788⟩,Z3752⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z5100,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u44 Z2226 44),(R (R Z6152 u7 7) u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2951 57),(R Z7810 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4094⟩⟩,⟨⟨⟨Z247,(R Z4737 u8 8),Z247,Z247⟩,⟨(R u91 Z1383 91),Z5349,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2443,Z6930,Z2443,Z2443⟩,Z3259⟩,⟨⟨Z621,(R Z4838 u8 8),Z621,Z621⟩,⟨(R u91 Z1586 91),Z5529,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2647,(R (R (R Z7115 u7 7) u71 71) u88 88),Z2647,Z2647⟩,Z3517⟩,⟨⟨Z796,Z4967,Z796,Z796⟩,⟨(R u101 Z1903 101),(R Z5848 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2805,(R Z7431 u88 88),Z2805,Z2805⟩,Z3814⟩,⟨⟨Z1008,Z5129,Z1008,Z1008⟩,⟨(R u37 Z2296 37),Z6332,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4398,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5166,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z2356,Z6728,Z2356,Z2356⟩,(R u57 Z3117 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4769 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1427 91),Z5409,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7000,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3296⟩,⟨⟨Z680,(R (R Z4865 u8 8) u36 36),Z680,Z680⟩,⟨(R (R Z1658 u88 88) u94 94),(R Z5648 u56 56),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2693,(R (R Z7162 u7 7) u71 71),Z2693,Z2693⟩,Z3603⟩,⟨⟨Z821,Z5045,Z821,Z821⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6006,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2890,(R (R Z7661 u88 88) u104 104),Z2890,Z2890⟩,Z3881⟩⟩,⟨⟨⟨Z88,Z4542,Z88,Z88⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5187 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2392,Z6776,Z2392,Z2392⟩,Z3175⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z4795 u8 8) u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u30 Z1503 30),(R Z5460 u56 56),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2564 u18 18),Z7033,(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3315⟩,⟨⟨(R Z721 u94 94),(R (R Z4890 u8 8) u56 56),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u99 Z1800 99),Z5699,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2748 u85 85),Z7304,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3691⟩,⟨⟨(R u82 Z911 82),Z5086,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u74 Z2152 74),(R (R Z6110 u7 7) u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2939 121),Z7754,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4011 u8 8) u36 36)⟩⟩,⟨⟨⟨Z176,Z4666,Z176,Z176⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5255,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2431,(R (R Z6897 u7 7) u71 71),Z2431,Z2431⟩,Z3219⟩,⟨⟨(R u44 Z574 44),(R Z4815 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u30 Z1519 30),(R Z5503 u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2588,(R (R (R Z7074 u7 7) u71 71) u104 104),Z2588,Z2588⟩,Z3443⟩,⟨⟨(R Z774 u71 71),(R Z4917 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u37 Z1883 37),(R Z5771 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2793,(R Z7372 u104 104),Z2793,Z2793⟩,Z3776⟩,⟨⟨(R u27 Z945 27),(R Z5111 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2233 44),(R (R Z6159 u7 7) u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),Z7833,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4126⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4752 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1388 91),(R Z5359 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2447 44),(R Z6938 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3264⟩,⟨⟨(R Z642 u5 5),(R (R Z4845 u8 8) u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1596 91),Z5567,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2662,(R (R Z7131 u7 7) u71 71),Z2662,Z2662⟩,Z3539⟩,⟨⟨Z804,Z4986,Z804,Z804⟩,⟨(R u101 Z1938 101),Z5852,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2831 u56 56),(R Z7463 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3820⟩,⟨⟨(R u82 Z1019 82),(R Z5134 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z2311 101),(R Z6470 u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4414,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z1110 30),(R Z5174 u56 56),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2371,(R (R (R Z6736 u7 7) u71 71) u88 88),Z2371,Z2371⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z488 74),(R Z4777 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1446,Z5417,Z1446,Z1446⟩,⟨(R u121 Z2516 121),(R Z7014 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨(R u30 Z687 30),(R (R Z4872 u8 8) u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5659 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z7166 u7 7) u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3633⟩,⟨⟨Z825,(R Z5069 u56 56),Z825,Z825⟩,⟨(R u121 Z2100 121),(R (R Z6031 u7 7) u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7665 u88 88) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4566 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1202,Z5191,Z1202,Z1202⟩,⟨Z2412,(R Z6840 u104 104),Z2412,Z2412⟩,Z3192⟩,⟨⟨(R u27 Z531 27),(R Z4800 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u30 Z1507 30),(R Z5466 u36 36),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2570,(R (R Z7053 u7 7) u71 71),Z2570,Z2570⟩,Z3341⟩,⟨⟨Z737,(R (R Z4900 u8 8) u56 56),Z737,Z737⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z5715 u36 36),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7337 u88 88),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3727⟩,⟨⟨(R u82 Z918 82),Z5091,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u74 Z2163 74),(R (R Z6130 u7 7) u71 71),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2943 121),Z7761,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4026 u8 8)⟩⟩,⟨⟨⟨Z187,Z4686,Z187,Z187⟩,⟨(R u82 Z1348 82),Z5304,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2435,Z6917,Z2435,Z2435⟩,Z3239⟩,⟨⟨(R u74 Z592 74),(R (R Z4822 u8 8) u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1564 27),Z5507,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2618 u35 35),(R (R Z7079 u7 7) u71 71),(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3463⟩,⟨⟨Z778,Z4932,Z778,Z778⟩,⟨(R u101 Z1891 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2797,Z7383,Z2797,Z2797⟩,Z3786⟩,⟨⟨(R u91 Z970 91),Z5119,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 Z2242 44),(R (R Z6166 u7 7) u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),Z7839,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4154⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4756 u8 8),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u91 Z1393 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2451,Z6944,Z2451,Z2451⟩,Z3270⟩,⟨⟨Z654,(R (R Z4849 u8 8) u36 36),Z654,Z654⟩,⟨Z1606,(R Z5588 u36 36),Z1606,Z1606⟩,⟨Z2677,(R (R Z7135 u7 7) u71 71),Z2677,Z2677⟩,Z3550⟩,⟨⟨Z808,Z4997,Z808,Z808⟩,⟨(R Z1957 u104 104),(R Z5869 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2839,Z7476,Z2839,Z2839⟩,Z3835⟩,⟨⟨(R u82 Z1031 82),Z5141,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z2320 101),(R Z6538 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u44 Z3071 44),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),Z5178,(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨Z2378,(R (R Z6743 u7 7) u71 71),Z2378,Z2378⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z495 74),(R Z4785 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5436,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R u121 Z2532 121),Z7024,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3307⟩,⟨⟨Z701,(R (R Z4879 u8 8) u56 56),Z701,Z701⟩,⟨Z1752,(R Z5670 u36 36),Z1752,Z1752⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7170 u7 7) u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3641⟩,⟨⟨Z829,Z5075,Z829,Z829⟩,⟨(R Z2112 u97 97),Z6078,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2929 57),(R Z7679 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨Z141,Z4594,Z141,Z141⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5218 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2418,Z6882,Z2418,Z2418⟩,Z3201⟩,⟨⟨(R u91 Z548 91),(R Z4805 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1511 30),(R Z5484 u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2579,(R (R Z7062 u7 7) u71 71),Z2579,Z2579⟩,Z3372⟩,⟨⟨Z753,Z4904,Z753,Z753⟩,⟨(R u99 Z1847 99),Z5737,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7341 u88 88),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3746⟩,⟨⟨(R u82 Z927 82),Z5096,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u99 Z2211 99),(R (R (R Z6140 u7 7) u71 71) u104 104),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 Z2947 57),(R Z7803 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4722,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1379 91),Z5333,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2439,Z6926,Z2439,Z2439⟩,Z3251⟩,⟨⟨(R u74 Z603 74),(R (R Z4828 u8 8) u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1571 27),Z5516,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u99 Z2630 99),(R (R (R (R Z7110 u7 7) u71 71) u88 88) u104 104),(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3472⟩,⟨⟨Z784,Z4954,Z784,Z784⟩,⟨(R u101 Z1896 101),Z5820,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2801,(R (R Z7426 u88 88) u104 104),Z2801,Z2801⟩,Z3799⟩,⟨⟨(R u91 Z980 91),Z5124,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z2278 37),(R Z6264 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2981 121),Z4170⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),(R Z4760 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u27 Z1403 27),Z5390,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2464,(R Z6977 u88 88),Z2464,Z2464⟩,Z3277⟩,⟨⟨Z668,(R Z4857 u8 8),Z668,Z668⟩,⟨Z1626,Z5596,Z1626,Z1626⟩,⟨Z2682,(R (R (R Z7148 u7 7) u71 71) u104 104),Z2682,Z2682⟩,Z3572⟩,⟨⟨Z812,(R Z5014 u36 36),Z812,Z812⟩,⟨(R u101 (R u99 Z1995 99) 101),(R (R Z5958 u7 7) u71 71),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨Z2853,Z7482,Z2853,Z2853⟩,Z3858⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5151 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2341,(R Z6618 u104 104),Z2341,Z2341⟩,Z3096,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4354 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5159,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R Z2353 u38 38),(R Z6723 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3103 u108 108)⟩,⟨⟨Z406,(R Z4765 u8 8),Z406,Z406⟩,⟨(R u91 Z1424 91),Z5401,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6996,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3291⟩,⟨⟨(R u30 Z674 30),(R (R Z4862 u8 8) u36 36),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R Z1655 u94 94),(R (R Z5613 u36 36) u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2690,(R (R Z7159 u7 7) u71 71),Z2690,Z2690⟩,Z3579⟩,⟨⟨Z818,Z5029,Z818,Z818⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5984 u88 88),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2858,(R Z7647 u88 88),Z2858,Z2858⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4526,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1157,(R Z5183 u56 56),Z1157,Z1157⟩,⟨Z2385,Z6764,Z2385,Z2385⟩,Z3172⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4792 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5452,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2553,Z7029,Z2553,Z2553⟩,Z3312⟩,⟨⟨(R u74 Z710 74),(R Z4886 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u99 Z1796 99),Z5691,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u101 Z2734 101),Z7301,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3670⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5083,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u44 Z2129 44),Z6094,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2934 121),(R Z7745 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨Z172,(R Z4658 u56 56),Z172,Z172⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5244,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2427,(R (R (R Z6893 u7 7) u71 71) u104 104),Z2427,Z2427⟩,(R Z3210 u94 94)⟩,⟨⟨(R u91 Z558 91),(R Z4811 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u30 Z1516 30),Z5491,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u82 Z2585 82),(R (R Z7067 u7 7) u71 71),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3380⟩,⟨⟨Z766,Z4914,Z766,Z766⟩,⟨(R u37 Z1879 37),(R Z5761 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2790,Z7360,Z2790,Z2790⟩,Z3756⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z5103,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u44 Z2227 44),(R (R Z6154 u7 7) u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2952 57),(R Z7811 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4098⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4741 u8 8) u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),Z5350,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2444,Z6931,Z2444,Z2444⟩,Z3260⟩,⟨⟨Z628,(R (R Z4839 u8 8) u36 36),Z628,Z628⟩,⟨(R u91 Z1590 91),(R Z5532 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2649,(R (R (R Z7116 u7 7) u71 71) u88 88),Z2649,Z2649⟩,Z3519⟩,⟨⟨(R Z799 u8 8),Z4979,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z5849 u56 56),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2806,(R Z7432 u88 88),Z2806,Z2806⟩,Z3816⟩,⟨⟨Z1009,Z5131,Z1009,Z1009⟩,⟨(R u101 Z2304 101),(R Z6454 u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4406 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5171,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z2358,Z6730,Z2358,Z2358⟩,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z443 65),(R Z4772 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1428 91),(R Z5412 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2488,(R Z7010 u104 104),Z2488,Z2488⟩,Z3297⟩,⟨⟨(R u30 Z681 30),(R (R Z4866 u8 8) u36 36),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5650,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2695,(R (R Z7163 u7 7) u71 71),Z2695,Z2695⟩,Z3613⟩,⟨⟨Z822,Z5065,Z822,Z822⟩,⟨(R u57 Z2070 57),Z6022,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2896,(R (R Z7662 u88 88) u104 104),Z2896,Z2896⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4546,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z5188 u56 56),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,(R u30 Z3178 30)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4796 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u30 Z1504 30),Z5461,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2565 u18 18),Z7034,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3316⟩,⟨⟨Z724,(R (R Z4894 u8 8) u56 56),Z724,Z724⟩,⟨(R u99 Z1801 99),(R Z5703 u56 56),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2753,Z7305,Z2753,Z2753⟩,Z3692⟩,⟨⟨(R u82 Z913 82),Z5088,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z2160,(R (R Z6112 u7 7) u71 71),Z2160,Z2160⟩,⟨(R u121 Z2940 121),Z7755,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4014 u8 8)⟩⟩,⟨⟨⟨Z184,Z4670,Z184,Z184⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5264 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2432,(R (R Z6898 u7 7) u71 71),Z2432,Z2432⟩,Z3233⟩,⟨⟨(R u44 Z583 44),(R Z4819 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u30 Z1520 30),(R Z5504 u56 56),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2594,(R (R Z7076 u7 7) u71 71),Z2594,Z2594⟩,Z3446⟩,⟨⟨(R Z775 u71 71),Z4918,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u37 Z1885 37),(R Z5772 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,(R Z7374 u104 104),Z2794,Z2794⟩,Z3780⟩,⟨⟨(R u27 Z954 27),Z5113,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 Z2235 44),(R (R Z6160 u7 7) u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),Z7834,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4130⟩⟩,⟨⟨⟨Z287,(R Z4753 u8 8),Z287,Z287⟩,⟨(R u91 Z1389 91),Z5360,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2448 44),Z6940,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3265⟩,⟨⟨(R Z643 u5 5),(R Z4846 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1597 91),(R Z5568 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7132 u7 7) u71 71),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3545⟩,⟨⟨Z805,Z4989,Z805,Z805⟩,⟨(R u101 Z1939 101),(R Z5853 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2833,(R Z7467 u104 104),Z2833,Z2833⟩,Z3823⟩,⟨⟨Z1025,Z5135,Z1025,Z1025⟩,⟨(R u101 Z2313 101),(R Z6472 u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4422,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1111,Z5175,Z1111,Z1111⟩,⟨Z2374,(R (R Z6738 u7 7) u71 71),Z2374,Z2374⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z489 74),(R Z4781 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1447,(R Z5427 u56 56),Z1447,Z1447⟩,⟨(R u121 Z2519 121),(R Z7015 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3304⟩,⟨⟨(R u30 Z691 30),(R Z4874 u8 8),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5661,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7167 u7 7) u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3635⟩,⟨⟨Z826,Z5070,Z826,Z826⟩,⟨(R u121 Z2102 121),(R (R Z6032 u7 7) u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7673 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4574 u36 36) u56 56),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1203,Z5192,Z1203,Z1203⟩,⟨Z2414,(R Z6857 u104 104),Z2414,Z2414⟩,Z3195⟩,⟨⟨(R u91 Z541 91),(R Z4801 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u30 Z1508 30),(R (R Z5469 u36 36) u56 56),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u82 Z2571 82),(R (R (R Z7056 u7 7) u71 71) u88 88),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3352⟩,⟨⟨Z747,(R Z4901 u8 8),Z747,Z747⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z5734 u56 56),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7338 u88 88),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3729⟩,⟨⟨(R u82 Z920 82),(R Z5092 u36 36),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z2164 u108 108),(R (R (R Z6137 u7 7) u71 71) u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2944 121),Z7765,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4034 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4710 u56 56),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5320,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u44 Z2436 44),(R Z6920 u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3245⟩,⟨⟨(R u74 Z593 74),(R Z4823 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1565 27),Z5508,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,(R (R Z7080 u7 7) u71 71),Z2621,Z2621⟩,Z3465⟩,⟨⟨Z780,Z4939,Z780,Z780⟩,⟨(R u101 Z1892 101),Z5789,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2798,Z7384,Z2798,Z2798⟩,Z3787⟩,⟨⟨(R u91 Z971 91),Z5120,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6168 u7 7) u71 71),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z7840,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4158⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4757 u8 8),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1394,Z5382,Z1394,Z1394⟩,⟨(R u44 Z2452 44),(R Z6972 u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3271⟩,⟨⟨Z660,(R Z4852 u8 8),Z660,Z660⟩,⟨(R u30 Z1620 30),Z5591,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2679,(R (R Z7136 u7 7) u71 71),Z2679,Z2679⟩,Z3551⟩,⟨⟨Z809,Z4999,Z809,Z809⟩,⟨(R u37 Z1960 37),(R Z5870 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2840,Z7477,Z2840,Z2840⟩,Z3837⟩,⟨⟨Z1035,(R Z5144 u56 56),Z1035,Z1035⟩,⟨(R u101 Z2322 101),Z6562,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3074,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R Z5179 u56 56),Z1148,Z1148⟩,⟨Z2379,(R (R Z6744 u7 7) u71 71),Z2379,Z2379⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z497 74),(R Z4786 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1489,(R Z5439 u56 56),Z1489,Z1489⟩,⟨(R Z2537 u97 97),Z7025,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3308⟩,⟨⟨(R u74 Z702 74),(R Z4882 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5680,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7171 u7 7) u71 71),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3661⟩,⟨⟨Z830,Z5076,Z830,Z830⟩,⟨Z2117,Z6080,Z2117,Z2117⟩,⟨(R u121 Z2930 121),(R Z7680 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4598,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5221,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2420,(R (R Z6885 u7 7) u71 71),Z2420,Z2420⟩,(R Z3206 u94 94)⟩,⟨⟨(R u91 Z550 91),(R Z4806 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1512 30),Z5487,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u82 Z2580 82),(R (R Z7063 u7 7) u71 71),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3373⟩,⟨⟨Z754,Z4905,Z754,Z754⟩,⟨(R u99 Z1848 99),(R Z5747 u56 56),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2783,(R Z7354 u104 104),Z2783,Z2783⟩,Z3747⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z5097,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R u99 Z2214 99),(R (R Z6146 u7 7) u71 71),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u57 Z2948 57),(R Z7805 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4046 u8 8)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4726,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u91 Z1380 91),Z5340,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2440 44),Z6927,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3252⟩,⟨⟨(R u74 Z605 74),(R Z4831 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1580 91),Z5519,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u99 Z2632 99),(R (R (R Z7112 u7 7) u71 71) u88 88),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3475⟩,⟨⟨Z787,Z4957,Z787,Z787⟩,⟨(R u101 Z1897 101),(R Z5839 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2802,(R Z7428 u88 88),Z2802,Z2802⟩,Z3810⟩,⟨⟨Z985,Z5125,Z985,Z985⟩,⟨(R u37 Z2285 37),Z6272,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2982 121),(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),(R Z4761 u8 8),(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u27 Z1404 27),Z5394,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2465,(R Z6978 u88 88),Z2465,Z2465⟩,Z3280⟩,⟨⟨Z669,(R Z4858 u8 8),Z669,Z669⟩,⟨Z1642,Z5601,Z1642,Z1642⟩,⟨Z2684,(R (R (R Z7149 u7 7) u71 71) u104 104),Z2684,Z2684⟩,Z3574⟩,⟨⟨Z813,(R Z5018 u36 36),Z813,Z813⟩,⟨(R u101 (R u99 Z1996 99) 101),(R (R Z5960 u7 7) u71 71),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨Z2854,Z7485,Z2854,Z2854⟩,Z3859⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z5152 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2342,Z6656,Z2342,Z2342⟩,(R Z3099 u108 108),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4362,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1098 21),Z5163,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z2354 u38 38),Z6725,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4766 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1425 91),(R Z5404 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2485 u104 104),Z6997,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3293⟩,⟨⟨Z675,(R (R Z4863 u8 8) u36 36),Z675,Z675⟩,⟨(R (R Z1656 u88 88) u94 94),Z5636,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2691,(R (R Z7160 u7 7) u71 71),Z2691,Z2691⟩,Z3598⟩,⟨⟨Z819,Z5033,Z819,Z819⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5990,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2886,(R Z7649 u88 88),Z2886,Z2886⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4530,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u7 7),Z5184,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2388,(R Z6767 u88 88),Z2388,Z2388⟩,(R u30 Z3173 30)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4793 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u30 Z1501 30),(R Z5454 u36 36),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2562,Z7031,Z2562,Z2562⟩,Z3313⟩,⟨⟨Z712,(R Z4887 u8 8),Z712,Z712⟩,⟨(R u99 Z1797 99),Z5692,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u101 Z2738 101),Z7302,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3689⟩,⟨⟨(R u65 Z872 65),(R Z5084 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z2148,Z6098,Z2148,Z2148⟩,⟨(R u121 Z2935 121),(R Z7746 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨Z174,(R Z4659 u56 56),Z174,Z174⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5251,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2429,(R (R Z6895 u7 7) u71 71),Z2429,Z2429⟩,Z3211⟩,⟨⟨Z560,(R Z4813 u8 8),Z560,Z560⟩,⟨(R u30 Z1517 30),Z5492,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u82 Z2586 82),(R (R (R Z7070 u7 7) u71 71) u88 88),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3436⟩,⟨⟨(R Z771 u71 71),Z4915,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u37 Z1880 37),(R Z5765 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2791,Z7361,Z2791,Z2791⟩,Z3763⟩,⟨⟨Z936,(R Z5105 u36 36),Z936,Z936⟩,⟨(R u44 Z2229 44),(R (R Z6157 u7 7) u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2954 57),(R Z7814 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4102⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4744 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R Z5353 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2445,(R Z6934 u88 88),Z2445,Z2445⟩,Z3262⟩,⟨⟨(R Z639 u5 5),(R Z4840 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1591 91),(R Z5538 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2651,(R (R (R Z7117 u7 7) u71 71) u88 88),Z2651,Z2651⟩,Z3524⟩,⟨⟨(R Z801 u8 8),Z4983,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1936 101),Z5850,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2829 u56 56),Z7448,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3817⟩,⟨⟨(R Z1013 u18 18),Z5132,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z2307 101),(R (R Z6462 u88 88) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4407 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1105 21),Z5172,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2366,(R (R Z6732 u7 7) u71 71),Z2366,Z2366⟩,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z450 65),(R Z4775 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1429 91),(R Z5413 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2490 57),(R Z7011 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3299⟩,⟨⟨(R u30 Z685 30),(R (R Z4867 u8 8) u36 36),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1712,(R Z5653 u36 36),Z1712,Z1712⟩,⟨Z2699,(R (R Z7164 u7 7) u71 71),Z2699,Z2699⟩,Z3620⟩,⟨⟨Z823,Z5066,Z823,Z823⟩,⟨(R u121 Z2093 121),(R (R Z6029 u7 7) u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2906 u104 104),(R (R Z7663 u88 88) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3888⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4550,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R Z5189 u56 56),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨Z2406,Z6788,Z2406,Z2406⟩,Z3186⟩,⟨⟨Z512,(R Z4797 u8 8),Z512,Z512⟩,⟨(R u30 Z1505 30),Z5462,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2566 u18 18),Z7035,(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3322⟩,⟨⟨Z728,(R (R Z4898 u8 8) u56 56),Z728,Z728⟩,⟨(R u99 Z1811 99),Z5705,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2758,(R Z7333 u88 88),Z2758,Z2758⟩,Z3694⟩,⟨⟨(R u82 Z914 82),Z5089,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u74 Z2161 74),(R (R (R Z6122 u7 7) u71 71) u88 88),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2941 121),Z7759,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4018 u8 8)⟩⟩,⟨⟨⟨Z185,(R Z4678 u56 56),Z185,Z185⟩,⟨(R (R Z1331 u10 10) u18 18),Z5285,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2433,(R (R Z6899 u7 7) u71 71),Z2433,Z2433⟩,Z3234⟩,⟨⟨(R u44 Z585 44),(R Z4820 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u30 Z1524 30),(R Z5505 u56 56),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2615 u35 35),(R (R Z7077 u7 7) u71 71),(R Z2615 u35 35),(R Z2615 u35 35)⟩,Z3447⟩,⟨⟨(R Z776 u71 71),Z4924,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5775 u36 36) u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2795,(R Z7375 u104 104),Z2795,Z2795⟩,Z3783⟩,⟨⟨(R u91 Z964 91),Z5115,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 Z2236 44),(R (R Z6162 u7 7) u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),Z7836,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4142⟩⟩,⟨⟨⟨Z289,(R Z4754 u8 8),Z289,Z289⟩,⟨(R u91 Z1390 91),Z5361,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2449,Z6941,Z2449,Z2449⟩,Z3267⟩,⟨⟨Z647,(R Z4847 u8 8),Z647,Z647⟩,⟨(R u91 Z1598 91),(R Z5583 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7133 u7 7) u71 71),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3546⟩,⟨⟨Z806,Z4994,Z806,Z806⟩,⟨(R u101 Z1940 101),(R Z5857 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2834,Z7474,Z2834,Z2834⟩,Z3824⟩,⟨⟨(R u82 Z1029 82),Z5136,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z2316 101),(R Z6484 u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u44 Z3064 44),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4446,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1115 30),Z5176,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2376,(R (R (R Z6740 u7 7) u71 71) u104 104),Z2376,Z2376⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z491 74),(R Z4783 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5431,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R u121 Z2525 121),Z7022,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3305⟩,⟨⟨(R u74 Z698 74),(R Z4875 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1737 u38 38),(R Z5665 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2712 37),(R (R Z7168 u7 7) u71 71),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3637⟩,⟨⟨Z827,Z5072,Z827,Z827⟩,⟨(R u121 Z2106 121),(R Z6056 u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7674 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4575 u36 36) u56 56),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1206,Z5214,Z1206,Z1206⟩,⟨Z2415,(R Z6861 u104 104),Z2415,Z2415⟩,Z3196⟩,⟨⟨(R u91 Z544 91),(R Z4802 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u30 Z1509 30),Z5478,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u82 Z2574 82),(R (R Z7058 u7 7) u71 71),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3353⟩,⟨⟨(R Z749 u7 7),(R Z4902 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5735,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7339 u88 88),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3742⟩,⟨⟨(R u82 Z922 82),Z5093,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z2170,(R (R (R Z6138 u7 7) u71 71) u104 104),Z2170,Z2170⟩,⟨(R u121 Z2945 121),Z7767,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4035 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4714 u56 56),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u27 Z1377 27),(R Z5323 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2437,Z6922,Z2437,Z2437⟩,Z3246⟩,⟨⟨Z596,(R Z4826 u8 8),Z596,Z596⟩,⟨(R u27 Z1566 27),Z5509,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u99 Z2623 99),(R (R Z7081 u7 7) u71 71),(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3469⟩,⟨⟨Z781,Z4940,Z781,Z781⟩,⟨(R u101 Z1893 101),Z5793,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2799,Z7387,Z2799,Z2799⟩,Z3789⟩,⟨⟨(R u91 Z977 91),Z5122,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6246 u88 88),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7846,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4162⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4758 u8 8) u36 36),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u27 Z1395 27),Z5383,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2453 44),(R (R Z6974 u88 88) u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3274⟩,⟨⟨Z665,(R (R Z4855 u8 8) u56 56),Z665,Z665⟩,⟨(R u30 Z1621 30),(R Z5594 u56 56),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2680,(R (R (R Z7146 u7 7) u71 71) u104 104),Z2680,Z2680⟩,Z3563⟩,⟨⟨Z810,Z5000,Z810,Z810⟩,⟨(R u37 Z1961 37),(R Z5871 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2841,Z7478,Z2841,Z2841⟩,Z3839⟩,⟨⟨(R Z1040 u88 88),Z5146,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2325,(R Z6606 u104 104),Z2325,Z2325⟩,Z3089,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1149 21),Z5180,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2380,(R (R Z6745 u7 7) u71 71),Z2380,Z2380⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z498 74),(R Z4787 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5441,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2541,Z7026,Z2541,Z2541⟩,Z3309⟩,⟨⟨(R u74 Z704 74),(R Z4883 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5687,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7172 u7 7) u71 71),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3663⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5078 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u44 Z2118 44),Z6084,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2931 121),(R Z7683 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4626,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5235,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2421,(R (R Z6886 u7 7) u71 71),Z2421,Z2421⟩,(R Z3207 u94 94)⟩,⟨⟨(R u91 Z554 91),(R Z4807 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1513 30),Z5488,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u82 Z2582 82),(R (R Z7064 u7 7) u71 71),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3375⟩,⟨⟨Z757,Z4909,Z757,Z757⟩,⟨(R u99 Z1854 99),(R Z5748 u56 56),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2784,Z7356,Z2784,Z2784⟩,Z3749⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R Z5098 u56 56),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z2219 u108 108),(R (R Z6148 u7 7) u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2949 57),(R Z7806 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4050⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4730,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1381 91),Z5347,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2441 44),Z6928,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3257⟩,⟨⟨Z608,(R (R Z4834 u8 8) u56 56),Z608,Z608⟩,⟨(R u91 Z1584 91),(R Z5522 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u99 Z2639 99),(R (R (R Z7113 u7 7) u71 71) u88 88),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3512⟩,⟨⟨Z789,(R Z4962 u56 56),Z789,Z789⟩,⟨(R u101 Z1901 101),Z5841,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2803,(R Z7429 u88 88),Z2803,Z2803⟩,Z3811⟩,⟨⟨Z989,Z5127,Z989,Z989⟩,⟨(R u37 Z2291 37),Z6276,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2998,Z4178⟩⟩,⟨⟨⟨(R (R (R Z403 u71 71) u88 88) u104 104),(R Z4762 u8 8),(R (R (R Z403 u71 71) u88 88) u104 104),(R (R (R Z403 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1421 91),Z5398,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2471,(R Z6979 u88 88),Z2471,Z2471⟩,Z3283⟩,⟨⟨Z670,(R (R Z4859 u8 8) u36 36),Z670,Z670⟩,⟨Z1651,(R Z5604 u56 56),Z1651,Z1651⟩,⟨Z2685,(R (R (R Z7150 u7 7) u71 71) u104 104),Z2685,Z2685⟩,Z3575⟩,⟨⟨Z814,Z5021,Z814,Z814⟩,⟨(R u101 Z1998 101),Z5966,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,Z7486,Z2855,Z2855⟩,Z3861⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5153 u36 36) u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2348,Z6666,Z2348,Z2348⟩,Z3100,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4378,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1099 21),Z5165,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2355 u38 38),Z6726,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4767 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1426 91),(R Z5408 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6998,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3294⟩,⟨⟨(R u30 Z679 30),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1657 u88 88),Z5644,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2692,(R (R Z7161 u7 7) u71 71),Z2692,Z2692⟩,Z3602⟩,⟨⟨Z820,Z5039,Z820,Z820⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5998 u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2887,(R Z7650 u88 88),Z2887,Z2887⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4538 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z5185,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨Z2389,Z6773,Z2389,Z2389⟩,(R u30 Z3174 30)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4794 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u30 Z1502 30),Z5457,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2563 u18 18),Z7032,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3314⟩,⟨⟨(R u74 Z715 74),(R Z4888 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u99 Z1799 99),Z5695,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u101 Z2740 101),Z7303,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3690⟩,⟨⟨(R u82 Z910 82),Z5085,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u74 Z2150 74),(R (R Z6106 u7 7) u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2937 121),(R Z7747 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4010 u8 8) u36 36)⟩⟩,⟨⟨⟨Z175,Z4662,Z175,Z175⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5252,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2430,(R (R Z6896 u7 7) u71 71),Z2430,Z2430⟩,Z3214⟩,⟨⟨Z565,(R Z4814 u8 8),Z565,Z565⟩,⟨(R u30 Z1518 30),Z5493,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u82 Z2587 82),(R (R Z7072 u7 7) u71 71),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3441⟩,⟨⟨(R Z772 u71 71),Z4916,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u37 Z1882 37),(R (R Z5770 u36 36) u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2792,(R Z7371 u104 104),Z2792,Z2792⟩,Z3775⟩,⟨⟨(R u27 Z941 27),Z5108,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2230 44),(R (R Z6158 u7 7) u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2955 57),(R Z7816 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4122⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4747 u8 8) u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1387 91),Z5356,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2446 44),Z6936,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3263⟩,⟨⟨(R Z640 u5 5),(R Z4842 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1592 91),(R (R Z5547 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2656,(R (R (R Z7129 u7 7) u71 71) u104 104),Z2656,Z2656⟩,Z3525⟩,⟨⟨(R Z803 u8 8),Z4985,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1937 101),Z5851,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2830 u56 56),(R Z7462 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3818⟩,⟨⟨(R u82 Z1018 82),Z5133,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z2310 101),(R (R Z6464 u88 88) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4410,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1109 30),Z5173,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2367,(R (R Z6733 u7 7) u71 71),Z2367,Z2367⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z486 74),(R Z4776 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1430 91),Z5415,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2493 57),(R Z7012 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3302⟩,⟨⟨Z686,(R Z4869 u8 8),Z686,Z686⟩,⟨(R (R Z1733 u36 36) u38 38),Z5656,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2700,(R (R Z7165 u7 7) u71 71),Z2700,Z2700⟩,Z3632⟩,⟨⟨Z824,Z5067,Z824,Z824⟩,⟨(R u121 Z2096 121),(R (R Z6030 u7 7) u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7664 u88 88) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3890⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4562 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5190,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2409,(R Z6823 u88 88),Z2409,Z2409⟩,Z3187⟩,⟨⟨(R u27 Z518 27),(R Z4799 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u30 Z1506 30),Z5463,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2567 u18 18),Z7036,(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3326⟩,⟨⟨Z731,(R (R Z4899 u8 8) u56 56),Z731,Z731⟩,⟨(R u99 (R Z1812 u97 97) 99),(R (R Z5713 u36 36) u56 56),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2771,(R (R Z7335 u88 88) u104 104),Z2771,Z2771⟩,Z3696⟩,⟨⟨(R u82 Z916 82),Z5090,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u74 Z2162 74),(R (R (R Z6124 u7 7) u71 71) u88 88),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2942 121),Z7760,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4022 u8 8)⟩⟩,⟨⟨⟨Z186,Z4682,Z186,Z186⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5293,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2434,(R (R Z6900 u7 7) u71 71),Z2434,Z2434⟩,Z3236⟩,⟨⟨(R Z586 u10 10),(R Z4821 u8 8),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1553,Z5506,Z1553,Z1553⟩,⟨Z2616,(R (R Z7078 u7 7) u71 71),Z2616,Z2616⟩,Z3449⟩,⟨⟨Z777,Z4925,Z777,Z777⟩,⟨(R u101 Z1889 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2796,(R Z7376 u104 104),Z2796,Z2796⟩,Z3784⟩,⟨⟨(R u91 Z967 91),Z5116,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 Z2239 44),(R (R Z6164 u7 7) u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),Z7837,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4755 u8 8),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u91 Z1391 91),(R Z5369 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2450,Z6943,Z2450,Z2450⟩,Z3268⟩,⟨⟨Z648,(R Z4848 u8 8),Z648,Z648⟩,⟨Z1603,Z5587,Z1603,Z1603⟩,⟨Z2674,(R (R Z7134 u7 7) u71 71),Z2674,Z2674⟩,Z3547⟩,⟨⟨Z807,Z4996,Z807,Z807⟩,⟨(R u101 Z1941 101),(R Z5863 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2837,Z7475,Z2837,Z2837⟩,Z3830⟩,⟨⟨(R u82 Z1030 82),(R Z5138 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z2317 101),(R Z6486 u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u44 Z3069 44),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4454 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1140 82),Z5177,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2377,(R (R Z6742 u7 7) u71 71),Z2377,Z2377⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z492 74),(R Z4784 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5432,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u121 Z2529 121),Z7023,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3306⟩,⟨⟨Z699,(R Z4876 u8 8),Z699,Z699⟩,⟨Z1750,(R Z5669 u36 36),Z1750,Z1750⟩,⟨(R u37 Z2714 37),(R (R Z7169 u7 7) u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3639⟩,⟨⟨Z828,Z5073,Z828,Z828⟩,⟨(R u121 Z2109 121),(R Z6070 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2916 57),(R Z7675 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4578 u36 36),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1212,Z5215,Z1212,Z1212⟩,⟨Z2417,Z6871,Z2417,Z2417⟩,Z3198⟩,⟨⟨(R u91 Z546 91),(R (R Z4803 u8 8) u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u30 Z1510 30),Z5481,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u82 Z2577 82),(R (R (R Z7060 u7 7) u71 71) u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3359⟩,⟨⟨Z751,(R Z4903 u8 8),Z751,Z751⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5736,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R Z2778 u38 38),(R Z7340 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3743⟩,⟨⟨(R u82 Z924 82),Z5095,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u99 Z2207 99),(R (R (R Z6139 u7 7) u71 71) u104 104),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨Z2946,Z7768,Z2946,Z2946⟩,(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4718 u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1378 91),Z5327,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2438,(R Z6924 u104 104),Z2438,Z2438⟩,Z3247⟩,⟨⟨(R u74 Z602 74),(R Z4827 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1570 27),(R Z5511 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u99 Z2626 99),(R (R (R Z7108 u7 7) u71 71) u88 88),(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3470⟩,⟨⟨Z783,Z4947,Z783,Z783⟩,⟨(R u101 Z1895 101),Z5799,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2800,(R Z7424 u88 88),Z2800,Z2800⟩,Z3792⟩,⟨⟨(R u91 Z979 91),(R Z5123 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2276,(R Z6248 u88 88),Z2276,Z2276⟩,⟨(R u121 Z2980 121),Z7848,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4166⟩⟩,⟨⟨⟨Z390,(R Z4759 u8 8),Z390,Z390⟩,⟨(R u27 Z1398 27),Z5387,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2455,(R Z6976 u88 88),Z2455,Z2455⟩,Z3276⟩,⟨⟨Z666,(R Z4856 u8 8),Z666,Z666⟩,⟨(R u30 Z1622 30),Z5595,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2681,(R (R (R Z7147 u7 7) u71 71) u104 104),Z2681,Z2681⟩,Z3564⟩,⟨⟨Z811,(R Z5013 u36 36),Z811,Z811⟩,⟨(R u37 Z1972 37),Z5954,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,Z7481,Z2850,Z2850⟩,Z3854⟩,⟨⟨(R u21 Z1044 21),(R Z5148 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2329,(R Z6616 u104 104),Z2329,Z2329⟩,Z3093,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4502,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1150 21),Z5181,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2381,(R (R Z6746 u7 7) u71 71),Z2381,Z2381⟩,Z3155⟩,⟨⟨(R u74 Z501 74),(R Z4788 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5443,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2542,Z7027,Z2542,Z2542⟩,Z3310⟩,⟨⟨Z706,(R Z4884 u8 8),Z706,Z706⟩,⟨(R (R Z1762 u66 66) u97 97),Z5688,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u101 Z2729 101),(R Z7295 u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3666⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5081,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u44 Z2119 44),Z6088,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2932 121),(R Z7685 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z3995 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4650,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5240,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2424,(R (R (R Z6889 u7 7) u71 71) u88 88),Z2424,Z2424⟩,(R Z3208 u94 94)⟩,⟨⟨(R u91 Z555 91),(R (R Z4809 u8 8) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1514 30),Z5489,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u82 Z2583 82),(R (R Z7065 u7 7) u71 71),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3376⟩,⟨⟨Z760,(R Z4911 u36 36),Z760,Z760⟩,⟨Z1860,(R Z5749 u56 56),Z1860,Z1860⟩,⟨Z2786,Z7358,Z2786,Z2786⟩,Z3750⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z5099,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u44 Z2224 44),(R (R Z6150 u7 7) u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2950 57),(R Z7807 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4733 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1382 91),(R Z5348 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2442 44),Z6929,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3258⟩,⟨⟨(R Z616 u108 108),(R Z4836 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1585 91),Z5525,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2642,(R (R (R Z7114 u7 7) u71 71) u88 88),Z2642,Z2642⟩,Z3515⟩,⟨⟨Z793,Z4963,Z793,Z793⟩,⟨(R u101 Z1902 101),(R Z5847 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2804,(R Z7430 u88 88),Z2804,Z2804⟩,Z3813⟩,⟨⟨Z1006,(R Z5128 u36 36),Z1006,Z1006⟩,⟨(R u37 Z2294 37),Z6280,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4182⟩⟩,⟨⟨⟨(R (R (R Z404 u71 71) u88 88) u104 104),(R Z4763 u8 8),(R (R (R Z404 u71 71) u88 88) u104 104),(R (R (R Z404 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1422 91),(R Z5399 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2477,(R Z6980 u88 88),Z2477,Z2477⟩,(R Z3288 u56 56)⟩,⟨⟨Z671,(R (R Z4860 u8 8) u36 36),Z671,Z671⟩,⟨(R (R Z1653 u88 88) u94 94),Z5606,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2686,(R (R (R Z7151 u7 7) u71 71) u104 104),Z2686,Z2686⟩,Z3577⟩,⟨⟨Z815,Z5022,Z815,Z815⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5968,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2856,(R (R Z7644 u88 88) u104 104),Z2856,Z2856⟩,Z3864⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5154 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2350 u38 38),Z6676,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3101 u108 108),Z4342⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28402 ok28402)
