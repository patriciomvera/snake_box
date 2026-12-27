import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s23060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014319756378152) (lf 57349) (lf 57349)) (node (lf 1080969475363537040) (lf 1144031966519083094) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1810525) (lf 1071933684510752780) (lf 1810525) (lf 1810525)) (lf 141304224522429)) (node (node (lf 1216014783430770694) (lf 1008923977362178134) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1126004372998078618) (lf 135799081926668) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930162520133) (lf 9445732868219250393148) (lf 59930162520133) (lf 59930162520133)) (lf 3227907)) (node (node (lf 1279072875734867994) (lf 131956428898400) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 17248559293) (lf 135805524607044) (lf 17248559293) (lf 17248559293)) (lf 68726792429613) (lf 3178821)) (node (node (lf 11342766217) (lf 1080990365681238056) (lf 11342766217) (lf 11342766217)) (node (lf 6375989319) (lf 1044909887320522760) (lf 6375989319) (lf 6375989319)) (lf 8389566565) (lf 3383707))) (node (node (node (lf 1335435) (lf 1116999921649516590) (lf 1335435) (lf 1335435)) (node (lf 12685090997) (lf 9150593983432754987092) (lf 12685090997) (lf 12685090997)) (node (lf 139103322218701) (lf 846761396904886298) (lf 139103322218701) (lf 139103322218701)) (lf 141304358985967)) (node (node (lf 116560313385106) (lf 1144039662764933220) (lf 116560313385106) (lf 116560313385106)) (node (lf 68723839311917) (lf 1112519959240359948) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608643271) (lf 129749620490308) (lf 128108608643271) (lf 128108608643271)) (lf 3162383)) (node (node (lf 15100797073) (lf 9150593950447406153752) (lf 15100797073) (lf 15100797073)) (node (lf 11953940565910645915652) (lf 135805524607056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8855504637150434525356) (lf 3342667)) (node (node (lf 1342104577880981538) (lf 131954818514988) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5839167571) (lf 8191345235418162102280) (lf 5839167571) (lf 5839167571)) (lf 991351) (lf 123158389719136))) (node (node (node (lf 13355901063) (lf 1144021520219095098) (lf 13355901063) (lf 13355901063)) (node (lf 1564839) (lf 135804450734131) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 1044919782925271066) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841345)) (node (node (lf 14429642887) (lf 116557896908828) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730668) (lf 135802303053884) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 136904835916005) (lf 1153052355081388100) (lf 136904835916005) (lf 136904835916005)) (lf 3440927)) (node (node (lf 12148088995) (lf 117661166649372) (lf 12148088995) (lf 12148088995)) (node (lf 127556839325832) (lf 5682227753418909384712) (lf 127556839325832) (lf 127556839325832)) (lf 8855513644349823500462) (lf 3514795)) (node (node (lf 15906349229) (lf 8265096207105371308084) (lf 15906349229) (lf 15906349229)) (node (lf 122609976631495) (lf 8191048000041778364428) (lf 122609976631495) (lf 122609976631495)) (lf 1121531563521933496) (lf 1135014318682636312))) (node (node (node (lf 900812294652559497) (lf 125357748936804) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12953526453) (lf 135798813491208) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329681) (lf 891816085681651772) (lf 70925010329681) (lf 70925010329681)) (lf 141304224751857)) (node (node (lf 50031738724379) (lf 1116988374764159022) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 1112518862949941308) (lf 17114325179) (lf 17114325179)) (node (lf 8855486620552901755048) (lf 1153043558988234832) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359031)) (node (node (lf 6912598055) (lf 8265105202209998159902) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 8559982879317617229832) (lf 1925327) (lf 1925327)) (lf 2056437) (lf 3309935)) (node (node (lf 16174669993) (lf 1144024269400817728) (lf 16174669993) (lf 16174669993)) (node (lf 8120868889) (lf 999876089398984716) (lf 8120868889) (lf 8120868889)) (lf 70926889492573) (lf 138547794247708)))) (node (node (node (node (lf 155655) (lf 109962706640940) (lf 155655) (lf 155655)) (node (lf 434227) (lf 1035953272043389028) (lf 434227) (lf 434227)) (node (lf 68725987057749) (lf 8707854071681992327180) (lf 68725987057749) (lf 68725987057749)) (lf 139104127525053)) (node (node (lf 1187977) (lf 1026943873429831776) (lf 1187977) (lf 1187977)) (node (lf 35738222026781) (lf 1112510063635562508) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307766132963) (lf 9445795918614033694780) (lf 130307766132963) (lf 130307766132963)) (lf 3547567)) (node (node (lf 6375596059) (lf 136355549151352) (lf 6375596059) (lf 6375596059)) (node (lf 2105537) (lf 140754065293380) (lf 2105537) (lf 2105537)) (lf 13429788191944845590572) (lf 3293509)) (node (node (lf 1908905) (lf 900818893063749676) (lf 1908905) (lf 1908905)) (node (lf 778319) (lf 891787498379329544) (lf 778319) (lf 778319)) (lf 7852564533) (lf 3309953))) (node (node (node (lf 1597603) (lf 109964250480692) (lf 1597603) (lf 1597603)) (node (lf 16443220149) (lf 1135039062526099552) (lf 16443220149) (lf 16443220149)) (node (lf 1135028616763703500) (lf 8707709964190497603610) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304358756543)) (node (node (lf 1677910035) (lf 1144040762276560998) (lf 1677910035) (lf 1677910035)) (node (lf 68723570810909) (lf 1112492472388780058) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143526599) (lf 1044956066809086020) (lf 131407143526599) (lf 131407143526599)) (lf 3293455)) (node (node (lf 15101075609) (lf 810742494416699420) (lf 15101075609) (lf 15101075609)) (node (lf 12027664488512300269574) (lf 140749501890640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1957999) (lf 3293521)) (node (node (lf 1342130966965370914) (lf 1117024660526923820) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14698586323) (lf 9445723832432693313544) (lf 14698586323) (lf 14698586323)) (lf 2040055) (lf 136352529252472))) (node (node (node (lf 1188963496369373188) (lf 963877535526600768) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2023591) (lf 630578722608611336) (lf 2023591) (lf 2023591)) (node (lf 9371954918371161194702) (lf 8707854079378573721626) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590881)) (node (node (lf 3825410057) (lf 136349106503708) (lf 3825410057) (lf 3825410057)) (node (lf 4362592303) (lf 103362079621180) (lf 4362592303) (lf 4362592303)) (node (lf 132506789404841) (lf 1153030364848586822) (lf 132506789404841) (lf 132506789404841)) (lf 3424553)) (node (node (lf 12148121769) (lf 139651399532572) (lf 12148121769) (lf 12148121769)) (node (lf 876623) (lf 630578719991365640) (lf 876623) (lf 876623)) (lf 132507192107241) (lf 3359079)) (node (node (lf 516143) (lf 9298276004821570879540) (lf 516143) (lf 516143)) (node (lf 1108007568553951382) (lf 9445426597056309575692) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389615675) (lf 102263909990428))) (node (node (node (lf 147336437276676) (lf 136352864755832) (lf 147336437276676) (lf 147336437276676)) (node (lf 16711622825) (lf 1071931485487259656) (lf 16711622825) (lf 16711622825)) (node (lf 8657838161) (lf 990895278289190972) (lf 8657838161) (lf 8657838161)) (lf 141304224686273)) (node (node (lf 10404369013426501156891) (lf 131953878761530) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9371810785588751483038) (lf 135802974158916) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449976939) (lf 1071986461069115472) (lf 7449976939) (lf 7449976939)) (lf 3359035)) (node (node (lf 15503581351) (lf 900822191330246696) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 846751501300236296) (lf 1925339) (lf 1925339)) (lf 2056439) (lf 3424627)) (node (node (lf 12953428137) (lf 9150593972437638709312) (lf 12953428137) (lf 12953428137)) (node (lf 6241869851) (lf 1152998479011282956) (lf 6241869851) (lf 6241869851)) (lf 114852675792889672658419804) (lf 109964250300446)))) (node (node (node (node (lf 548883) (lf 131954482970668) (lf 548883) (lf 548883)) (node (lf 1482931) (lf 1117019164847833190) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861204) (lf 8707863078881247084556) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513899808129212)) (node (node (lf 1728659) (lf 1117015865977405536) (lf 1728659) (lf 1728659)) (node (lf 68723570860085) (lf 1044933529236733964) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906709733) (lf 999907975236206660) (lf 15906709733) (lf 15906709733)) (lf 3227913)) (node (node (lf 12819095707) (lf 1008916277895102488) (lf 12819095707) (lf 12819095707)) (node (lf 680003) (lf 120952453726259) (lf 680003) (lf 680003)) (lf 132507057823949) (lf 3227975)) (node (node (lf 12416524425) (lf 900822191598682156) (lf 12416524425) (lf 12416524425)) (node (lf 16040845519) (lf 8781541966586139164680) (lf 16040845519) (lf 16040845519)) (lf 16712114389) (lf 107213659177000))) (node (node (node (lf 4630618117) (lf 878307492936286266) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123072213014) (lf 9372081019704308629600) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690034719) (lf 84667764604954) (lf 53332690034719) (lf 53332690034719)) (lf 9445881521099734106334)) (node (node (lf 10268893331) (lf 139654083993726) (lf 10268893331) (lf 10268893331)) (node (lf 95509714816837451367415836) (lf 84667764465690) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9076843046387410583718) (lf 1044957166320730180) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277083)) (node (node (lf 123158188507288) (lf 837768490630152220) (lf 123158188507288) (lf 123158188507288)) (node (lf 127007083520135) (lf 1071977664975962163) (lf 127007083520135) (lf 127007083520135)) (lf 13503584176538449985582) (lf 3195229)) (node (node (lf 7315234829) (lf 1144024268192858158) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 8707908112678497615880) (lf 1744981) (lf 1744981)) (lf 2039929) (lf 878296495538143256))) (node (node (node (lf 110511187370119) (lf 131954280783936) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825639449) (lf 1112473779482869768) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918370892693662) (lf 891816085010546748) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 14167680482238421467232)) (node (node (lf 1253513) (lf 1134999474738790440) (lf 1253513) (lf 1253513)) (node (lf 4228243487) (lf 1112510066856788028) (lf 4228243487) (lf 4228243487)) (node (lf 132506789388457) (lf 9445732873716808532038) (lf 132506789388457) (lf 132506789388457)) (lf 3195179)) (node (node (lf 98967590600866) (lf 131956428505116) (lf 98967590600866) (lf 98967590600866)) (node (lf 1486246157188972610) (lf 8707493781512778776584) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16175194345) (lf 3178861)) (node (node (lf 16040452263) (lf 131954818629690) (lf 16040452263) (lf 16040452263)) (node (lf 6510272597) (lf 8117414146134136815628) (lf 6510272597) (lf 6510272597)) (lf 16980599003) (lf 13423370268))) (node (node (node (lf 94567664820362) (lf 139651400097918) (lf 94567664820362) (lf 94567664820362)) (node (lf 4094124059) (lf 1112492471449255948) (lf 4094124059) (lf 4094124059)) (node (lf 17248821469) (lf 1071960072789819452) (lf 17248821469) (lf 17248821469)) (lf 141303419248833)) (node (node (lf 981871590588432522) (lf 131954281414720) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11806492703664705601592) (lf 16576544836) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726115) (lf 9445732885811436437596) (lf 15906726115) (lf 15906726115)) (lf 3277117)) (node (node (lf 57727112241161) (lf 1026930677478359080) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611405) (lf 8560136001704948105224) (lf 15906611405) (lf 15906611405)) (lf 2056371) (lf 3375481)) (node (node (lf 16174653585) (lf 1135039060378615872) (lf 16174653585) (lf 16174653585)) (node (lf 14832853203) (lf 8560181039900245147660) (lf 14832853203) (lf 14832853203)) (lf 141304224768221) (lf 1135014319085289502)))) (node (node (node (node (lf 1204359) (lf 1144008872681259052) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 1135043458961997944) (lf 1482805) (lf 1482805)) (node (lf 123709890978005) (lf 9445777877827245113356) (lf 123709890978005) (lf 123709890978005)) (lf 70927023825007)) (node (node (lf 14295670931) (lf 131956697292900) (lf 14295670931) (lf 14295670931)) (node (lf 35738221977645) (lf 1112518859728715788) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 1153030364848504900) (lf 1892455) (lf 1892455)) (lf 3244301)) (node (node (lf 10671562897) (lf 8265096191712208519192) (lf 10671562897) (lf 10671562897)) (node (lf 1859779) (lf 127555362160720) (lf 1859779) (lf 1859779)) (lf 139104127590573) (lf 3195211)) (node (node (lf 3959808045) (lf 9298023798844391161900) (lf 3959808045) (lf 3959808045)) (node (lf 22549241934) (lf 1044909887320621064) (lf 22549241934) (lf 22549241934)) (lf 16980549813) (lf 107215269789760))) (node (node (node (lf 581639) (lf 1116999922454822970) (lf 581639) (lf 581639)) (node (lf 1515671) (lf 1135043461646352504) (lf 1515671) (lf 1515671)) (node (lf 69825364451359) (lf 1071941381092048922) (lf 69825364451359) (lf 69825364451359)) (lf 9408965512754617893054)) (node (node (lf 10671546515) (lf 1144052856904466556) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 1112510064575086618) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500755045) (lf 1071984262045827140) (lf 66527500755045) (lf 66527500755045)) (lf 3391773)) (node (node (lf 319523) (lf 109963645501468) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 1062977062656868403) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203773452463) (lf 3244383)) (node (node (lf 1941677) (lf 9297996781644673400884) (lf 1941677) (lf 1941677)) (node (lf 134155184283858) (lf 693631312992616460) (lf 134155184283858) (lf 134155184283858)) (lf 141303956185273) (lf 963877532842246168))) (node (node (node (lf 756688309946753158) (lf 1144021520621748288) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8120705081) (lf 891811141637423112) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051153) (lf 1044938474622844988) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002305)) (node (node (lf 1269787) (lf 131952939237420) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 1044938475629772860) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803241) (lf 1071977664975962192) (lf 136905372803241) (lf 136905372803241)) (lf 3375413)) (node (node (lf 125356406571176) (lf 136355548954652) (lf 125356406571176) (lf 125356406571176)) (node (lf 1925325) (lf 693629113969360904) (lf 1925325) (lf 1925325)) (lf 17248952557) (lf 3342701)) (node (node (lf 11745468561) (lf 1008916280579457088) (lf 11745468561) (lf 11745468561)) (node (lf 6510272537) (lf 9445579719443640451084) (lf 6510272537) (lf 6510272537)) (lf 16846250171) (lf 123158389325852))) (node (node (node (lf 3154370567) (lf 131955624009812) (lf 3154370567) (lf 3154370567)) (node (lf 855787295844221082) (lf 1112497969007476748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789603) (lf 8781641074365243818044) (lf 15369789603) (lf 15369789603)) (lf 9482770504547611443392)) (node (node (lf 33537051025421) (lf 16107765904) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581247) (lf 135805256138820) (lf 1581247) (lf 1581247)) (node (lf 1126030764565946594) (lf 8707908159957497610334) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3408193)) (node (node (lf 10920940896786378440712) (lf 1135017068535447592) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436465223) (lf 891787497708224520) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450) (lf 3187075)) (node (node (lf 16174817425) (lf 1117009269243183188) (lf 16174817425) (lf 16174817425)) (node (lf 16846151899) (lf 990868890010124300) (lf 16846151899) (lf 16846151899)) (lf 141304224719085) (lf 109964250382376))))) (node (node (node (node (node (lf 155653) (lf 878297596391964716) (lf 155653) (lf 155653)) (node (lf 1080969475363504272) (lf 131956429357152) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 53332555816989) (lf 1152998479011381260) (lf 53332555816989) (lf 53332555816989)) (lf 139104664527069)) (node (node (lf 9731940489) (lf 131955758227542) (lf 9731940489) (lf 9731940489)) (node (lf 1548349) (lf 990868890009886732) (lf 1548349) (lf 1548349)) (node (lf 59930430971973) (lf 8707908141265799938108) (lf 59930430971973) (lf 59930430971973)) (lf 3252619)) (node (node (lf 1279072875734867980) (lf 131956697333860) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 17248559293) (lf 130849266237491) (lf 17248559293) (lf 17248559293)) (lf 1639378441399517284) (lf 3195205)) (node (node (lf 15637749927) (lf 1117024660258488360) (lf 15637749927) (lf 15637749927)) (node (lf 7449731143) (lf 1062924286098440200) (lf 7449731143) (lf 7449731143)) (lf 8389566549) (lf 3408255))) (node (node (node (lf 1597579) (lf 1135014320159031342) (lf 1597579) (lf 1597579)) (node (lf 1515701) (lf 9150593984532266614870) (lf 1515701) (lf 1515701)) (node (lf 1008927827197329612) (lf 7305757414586021543962) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 141304358985951)) (node (node (lf 14228553874) (lf 131956831969382) (lf 14228553874) (lf 14228553874)) (node (lf 68723839311901) (lf 1153019920293822476) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407277777095) (lf 130849266335812) (lf 131407277777095) (lf 131407277777095)) (lf 3211535)) (node (node (lf 15101075615) (lf 837761893560287260) (lf 15101075615) (lf 15101075615)) (node (lf 1630279) (lf 130849266335795) (lf 1630279) (lf 1630279)) (lf 9298240007368015970476) (lf 3178833)) (node (node (lf 1342130966160048162) (lf 1117002670294368300) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6107603027) (lf 8560280116893024223240) (lf 6107603027) (lf 6107603027)) (lf 1040503) (lf 125353990381668))) (node (node (node (lf 13356032135) (lf 109964048228416) (lf 13356032135) (lf 13356032135)) (node (lf 1564823) (lf 135805658841139) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 1062934181703188506) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808609)) (node (node (lf 7895918115861830975622) (lf 117657408552988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1135011022429913260) (lf 891816085010481203) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108608659625) (lf 990900775847329862) (lf 128108608659625) (lf 128108608659625)) (lf 3490079)) (node (node (lf 15369314467) (lf 126457259802652) (lf 15369314467) (lf 15369314467)) (node (lf 127556839325832) (lf 6936606350433440595976) (lf 127556839325832) (lf 127556839325832)) (lf 9372026984762365821102) (lf 3375461)) (node (node (lf 15906218125) (lf 8265105214304626065460) (lf 15906218125) (lf 15906218125)) (node (lf 118211661586583) (lf 8559982881516640485388) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410315186360) (lf 86865915133980))) (node (node (node (lf 1155211) (lf 126457260564582) (lf 1155211) (lf 1155211)) (node (lf 12416622745) (lf 990866690986631176) (lf 12416622745) (lf 12416622745)) (node (lf 6510321745) (lf 8117459208518689669180) (lf 6510321745) (lf 6510321745)) (lf 141304224751841)) (node (node (lf 50031738740763) (lf 864790094165835828) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 1071960072789655603) (lf 12819226783) (lf 12819226783)) (node (lf 9150666052579047833768) (lf 1062977062656868432) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408183)) (node (node (lf 15503532199) (lf 9150593953745941037086) (lf 15503532199) (lf 15503532199)) (node (lf 1695883) (lf 8707556831907562078216) (lf 1695883) (lf 1695883)) (lf 2007267) (lf 3482023)) (node (node (lf 12953444497) (lf 8265096213702441074752) (lf 12953444497) (lf 12953444497)) (node (lf 8120967193) (lf 1044912086343778316) (lf 8120967193) (lf 8120967193)) (lf 70926889492541) (lf 138551552344092)))) (node (node (node (node (lf 286727) (lf 109964250415148) (lf 286727) (lf 286727)) (node (lf 483379) (lf 131956697792612) (lf 483379) (lf 483379)) (node (lf 53332555767837) (lf 8781641047976964751372) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345131228)) (node (node (lf 10109185075051814371347) (lf 131956428857440) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 68723839311931) (lf 999897532962947084) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241507) (lf 9445804925813288452156) (lf 15638241507) (lf 15638241507)) (lf 3383707)) (node (node (lf 6375858207) (lf 138554572406908) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 108863664291910) (lf 1597507) (lf 1597507)) (lf 139104396091627) (lf 3342661)) (node (node (lf 12416524425) (lf 8264952087519248678956) (lf 12416524425) (lf 12416524425)) (node (lf 909391) (lf 8117459179931387346952) (lf 909391) (lf 909391)) (lf 7852433461) (lf 107212585435160))) (node (node (node (lf 873787397950750854) (lf 131954483036212) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 16443220149) (lf 1144046261780856928) (lf 16443220149) (lf 16443220149)) (node (lf 1135030266232471756) (lf 8781496940485470027802) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 140204578824415)) (node (node (lf 2080579607) (lf 136355549110392) (lf 2080579607) (lf 2080579607)) (node (lf 68723570745373) (lf 98416626008090) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407143297191) (lf 1062970465587003460) (lf 131407143297191) (lf 131407143297191)) (lf 3326223)) (node (node (lf 15101075601) (lf 837764092583575580) (lf 15101075601) (lf 15101075601)) (node (lf 12027736546106338197510) (lf 140746079264848) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 69826438291503) (lf 3342673)) (node (node (lf 1417261) (lf 1144046258291195948) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 8707863076682223829000) (lf 14295916691) (lf 14295916691)) (lf 2089207) (lf 138551552508028))) (node (node (node (lf 1188972292462395396) (lf 1008913531800387648) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 9076653869361316282518) (lf 1112466082901360648) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265145767599913156766) (lf 8781641055673546145818) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590849)) (node (node (lf 1253527) (lf 1035920282936459304) (lf 1253527) (lf 1253527)) (node (lf 4362592287) (lf 135802303152188) (lf 4362592287) (lf 4362592287)) (node (lf 136904835915977) (lf 8560280150977884684358) (lf 136904835915977) (lf 136904835915977)) (lf 3457321)) (node (node (lf 15369347241) (lf 1008922871206674460) (lf 15369347241) (lf 15369347241)) (node (lf 745539) (lf 8117197971152999383048) (lf 745539) (lf 745539)) (lf 141303419363565) (lf 3408231)) (node (node (lf 909359) (lf 1080969476167958586) (lf 909359) (lf 909359)) (node (lf 1108003719927611542) (lf 846753700323491852) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8523833435) (lf 105557613084700))) (node (node (node (lf 147337511018500) (lf 136352865214584) (lf 147337511018500) (lf 147337511018500)) (node (lf 16711622809) (lf 806229005090111500) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 999902477678149692) (lf 141302345490653) (lf 141302345490653)) (lf 141303956250849)) (node (node (lf 10404369013426366930962) (lf 1116994971833925690) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1581121) (lf 5369266227) (lf 1581121) (lf 1581121)) (node (lf 893035) (lf 1153051255569743952) (lf 893035) (lf 893035)) (lf 3440955)) (node (node (lf 15503515783) (lf 900825489865179176) (lf 15503515783) (lf 15503515783)) (node (lf 1794187) (lf 846751502105542664) (lf 1794187) (lf 1794187)) (lf 2023635) (lf 3506547)) (node (node (lf 16174653609) (lf 9298167925027583557696) (lf 16174653609) (lf 16174653609)) (node (lf 6376087579) (lf 891789697402585100) (lf 6376087579) (lf 6376087579)) (lf 114852675792889672658419772) (lf 131951999082526)))) (node (node (node (node (lf 548899) (lf 1116999921515298860) (lf 548899) (lf 548899)) (node (lf 1532083) (lf 136355549610104) (lf 1532083) (lf 1532083)) (node (lf 12839366271999406669852) (lf 8781650055176219508748) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9335178535360133824700)) (node (node (lf 10403111059) (lf 1135030260728823904) (lf 10403111059) (lf 10403111059)) (node (lf 33539064438813) (lf 1044912087350706188) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443580645) (lf 1044943972181000260) (lf 16443580645) (lf 16443580645)) (lf 3326217)) (node (node (lf 14966579355) (lf 1117002668952191000) (lf 14966579355) (lf 14966579355)) (node (lf 811075) (lf 120958292295760) (lf 811075) (lf 811075)) (lf 132507057823917) (lf 3260743)) (node (node (lf 15637881001) (lf 9297996777246626889772) (lf 15637881001) (lf 15637881001)) (node (lf 130856783569094) (lf 9445624753240890982408) (lf 130856783569094) (lf 130856783569094)) (lf 16712114357) (lf 107213927612460))) (node (node (node (lf 1105927) (lf 109963646165050) (lf 1105927) (lf 1105927)) (node (lf 1515699) (lf 1080990369707769956) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 990876586591420442) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106302)) (node (node (lf 10671562903) (lf 139654084452478) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472891) (lf 98416626106394) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870068535266164902) (lf 1062971565098647620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293467)) (node (node (lf 123158188507280) (lf 864790088797028380) (lf 123158188507280) (lf 123158188507280)) (node (lf 8486466157489772093634) (lf 1153057309057876060) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 140203907735783) (lf 3277149)) (node (node (lf 59927477723149) (lf 1080987067548958766) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820741) (lf 9445777875628221857800) (lf 6241820741) (lf 6241820741)) (lf 8658034793) (lf 878307490654584856))) (node (node (node (lf 110511187435657) (lf 131954483134528) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639541) (lf 98415418048520) (lf 8120639541) (lf 8120639541)) (node (lf 9371950412022486253726) (lf 103359462277180) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14167680482238421270592)) (node (node (lf 1515673) (lf 783720902826508332) (lf 1515673) (lf 1515673)) (node (lf 8523341871) (lf 999902477677985843) (lf 8523341871) (lf 8523341871)) (node (lf 136904835899593) (lf 9445804931310846591046) (lf 136904835899593) (lf 136904835899593)) (lf 3244331)) (node (node (lf 125355869667490) (lf 1117015860944044060) (lf 125355869667490) (lf 125355869667490)) (node (lf 1695949) (lf 8781280757807751200776) (lf 1695949) (lf 1695949)) (lf 17248952559) (lf 3195245)) (node (node (lf 16040583343) (lf 1080987068354265146) (lf 16040583343) (lf 16040583343)) (node (lf 8120885333) (lf 8191201122429109239820) (lf 8120885333) (lf 8120885333)) (lf 16980598971) (lf 116557561364508))) (node (node (node (lf 112159850864778) (lf 963886881576763476) (lf 112159850864778) (lf 112159850864778)) (node (lf 94905178124558541550665754) (lf 98415686483980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668572) (lf 1153024867290447932) (lf 140752589668572) (lf 140752589668572)) (lf 9482770506747171700928)) (node (node (lf 981886983952621706) (lf 123158725263456) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1441222253865320508) (lf 120952453627955) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16846266603) (lf 8707908158857985982556) (lf 16846266603) (lf 16846266603)) (lf 3309885)) (node (node (lf 57728185999369) (lf 1035937876733116456) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832738445) (lf 8707709954294892953608) (lf 14832738445) (lf 14832738445)) (lf 1859795) (lf 3424633)) (node (node (lf 12953395345) (lf 1144046259633373248) (lf 12953395345) (lf 12953395345)) (node (lf 16846135515) (lf 8707754992490189996044) (lf 16846135515) (lf 16846135515)) (lf 139105067180253) (lf 1144021518340046878)))) (node (node (node (node (lf 1335431) (lf 878307492130979886) (lf 1335431) (lf 1335431)) (node (lf 11363716799950966136882) (lf 1144050658216755320) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218715) (lf 8781713105571002810380) (lf 139103322218715) (lf 139103322218715)) (lf 70927023726687)) (node (node (lf 14295670937) (lf 131956697751652) (lf 14295670937) (lf 14295670937)) (node (lf 35738221977629) (lf 1071933684510515212) (lf 35738221977629) (lf 35738221977629)) (node (lf 61029942616135) (lf 120952453726276) (lf 61029942616135) (lf 61029942616135)) (lf 3260685)) (node (node (lf 12953313433) (lf 9150539907251877609496) (lf 12953313433) (lf 12953313433)) (node (lf 1459221260487139394) (lf 129749620490291) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 130307497500845) (lf 3244363)) (node (node (lf 7181033517) (lf 954873083708735532) (lf 7181033517) (lf 7181033517)) (node (lf 184724396580942) (lf 1062924286098538504) (lf 184724396580942) (lf 184724396580942)) (lf 16443547861) (lf 13422952587))) (node (node (node (lf 10134560903) (lf 1135009370007896122) (lf 10134560903) (lf 10134560903)) (node (lf 1564851) (lf 1144050660901109880) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 1153006175592677402) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2105473)) (node (node (lf 14429642899) (lf 1116976280136253464) (lf 14429642899) (lf 14429642899)) (node (lf 864795044787683500) (lf 1112516661644951578) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 57731273498665) (lf 1153049056546455620) (lf 57731273498665) (lf 57731273498665)) (lf 3473693)) (node (node (lf 811043) (lf 1008908577555300380) (lf 811043) (lf 811043)) (node (lf 128106595147913) (lf 1062977063395098728) (lf 128106595147913) (lf 128106595147913)) (lf 131407143362735) (lf 3277151)) (node (node (lf 12684992653) (lf 8265006135112823734324) (lf 12684992653) (lf 12684992653)) (node (lf 1761367) (lf 7305604284502109274124) (lf 1761367) (lf 1761367)) (lf 1153058410315284712) (lf 1008913529116033048))) (node (node (node (lf 900803498022609030) (lf 116561655914580) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825541145) (lf 1112497968739041288) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329693) (lf 1062952873400762428) (lf 70925010329693) (lf 70925010329693)) (lf 141304358969585)) (node (node (lf 17044376608787) (lf 1116987275252531244) (lf 17044376608787) (lf 17044376608787)) (node (lf 17114341567) (lf 1112516663926652988) (lf 17114341567) (lf 17114341567)) (node (lf 132506789159081) (lf 1153042459476590672) (lf 132506789159081) (lf 132506789159081)) (lf 3391797)) (node (node (lf 1368103) (lf 139654083887132) (lf 1368103) (lf 1368103)) (node (lf 1679499) (lf 693629114774667272) (lf 1679499) (lf 1679499)) (lf 17248952553) (lf 3162479)) (node (node (lf 16174669997) (lf 1026930679088971840) (lf 16174669997) (lf 16174669997)) (node (lf 8120885273) (lf 891789696731480076) (lf 8120885273) (lf 8120885273)) (lf 2072701) (lf 16107266076))) (node (node (node (lf 148439304486918) (lf 1117009268907638868) (lf 148439304486918) (lf 148439304486918)) (node (lf 1126004373065261234) (lf 76971183071244) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504007331) (lf 9445723861019995635772) (lf 15504007331) (lf 15504007331)) (lf 9482761497348356702400)) (node (node (lf 51129237069837) (lf 136352864796792) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559295) (lf 129749620391987) (lf 17248559295) (lf 17248559295)) (node (lf 1941613) (lf 9445795937305731367006) (lf 1941613) (lf 1941613)) (lf 3440961)) (node (node (lf 1384615) (lf 1144024267790204968) (lf 1384615) (lf 1384615)) (node (lf 6376005711) (lf 74772159954952) (lf 6376005711) (lf 6376005711)) (lf 8389599349) (lf 3219847)) (node (node (lf 864786797510852752) (lf 1144030867007455316) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 14967070875) (lf 999876089399083020) (lf 14967070875) (lf 14967070875)) (lf 141304224719069) (lf 1026913083346157608))))) (node (node (node (node (node (lf 286725) (lf 837764098019508268) (lf 286725) (lf 286725)) (node (lf 1080969475229286544) (lf 1117015866312949856) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 51133398294557) (lf 8191345237617185357836) (lf 51133398294557) (lf 51133398294557)) (lf 139104664527037)) (node (node (lf 9731940489) (lf 1117010368419266646) (lf 9731940489) (lf 9731940489)) (node (lf 35738222026805) (lf 990890333708189708) (lf 35738222026805) (lf 35738222026805)) (node (lf 64328745918533) (lf 9445777904215524180028) (lf 64328745918533) (lf 64328745918533)) (lf 3318163)) (node (node (lf 1302559) (lf 1144039659342381156) (lf 1302559) (lf 1302559)) (node (lf 1581241) (lf 135805658841156) (lf 1581241) (lf 1581241)) (lf 1639370194860933164) (lf 3227973)) (node (node (lf 1515689) (lf 6862999537914772619308) (lf 1515689) (lf 1515689)) (node (lf 647239) (lf 1071931485487398920) (lf 647239) (lf 647239)) (lf 8389566517) (lf 3441023))) (node (node (node (lf 1335443) (lf 1144009972192886830) (lf 1335443) (lf 1335443)) (node (lf 16443187381) (lf 1080990369439334496) (lf 16443187381) (lf 16443187381)) (node (lf 1135030266232520916) (lf 846761397710192666) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304358887647)) (node (node (lf 14228553880) (lf 1117019164512288870) (lf 14228553880) (lf 14228553880)) (node (lf 33538661785629) (lf 1153057303689166860) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407277777063) (lf 140746078945348) (lf 131407277777063) (lf 131407277777063)) (lf 3244303)) (node (node (lf 12953264273) (lf 109962437394460) (lf 12953264273) (lf 12953264273)) (node (lf 56630687948871) (lf 130853897093200) (lf 56630687948871) (lf 56630687948871)) (lf 9298226494919463764140) (lf 3211601)) (node (node (lf 1342130966965370924) (lf 1080987067414741036) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6107619411) (lf 8707854069482969071624) (lf 6107619411) (lf 6107619411)) (lf 974951) (lf 126456924602470))) (node (node (node (lf 891803995751907463) (lf 109964250579008) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 2023615) (lf 630578718045208584) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 1071941381092147226) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808577)) (node (node (lf 1253401) (lf 123154966773788) (lf 1253401) (lf 1253401)) (node (lf 1135012671898681516) (lf 103359462211635) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 136905372803303) (lf 999907975236288582) (lf 136905372803303) (lf 136905372803303)) (lf 3375401)) (node (node (lf 12148121763) (lf 16107765788) (lf 12148121763) (lf 12148121763)) (node (lf 15570903176) (lf 630578719186059272) (lf 15570903176) (lf 15570903176)) (lf 9372026984762097385646) (lf 3391845)) (node (node (lf 1433647) (lf 9150593965840568942644) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 8707556834106585333772) (lf 122609976533143) (lf 122609976533143)) (lf 2056315) (lf 94567328481308))) (node (node (node (lf 1269899) (lf 16107765899) (lf 1269899) (lf 1269899)) (node (lf 16711622837) (lf 1062947927477813256) (lf 16711622837) (lf 16711622837)) (node (lf 8657838173) (lf 8560181066288524214332) (lf 8657838173) (lf 8657838173)) (lf 141304224751809)) (node (node (lf 10404224882845128286226) (lf 109963646206010) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 17114325167) (lf 1153024867290284083) (lf 17114325167) (lf 17114325167)) (node (lf 9150666052578913616040) (lf 1071984262045827152) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424567)) (node (node (lf 15503515811) (lf 900814494748737576) (lf 15503515811) (lf 15503515811)) (node (lf 1794243) (lf 8781343808202534502408) (lf 1794243) (lf 1794243)) (lf 2007251) (lf 3359091)) (node (node (lf 16174817455) (lf 8265105220901695832128) (lf 16174817455) (lf 16174817455)) (node (lf 1794139) (lf 1062926485121695756) (lf 1794139) (lf 1794139)) (lf 70926889361469) (lf 139651063988252)))) (node (node (node (node (lf 548871) (lf 1008913530458210348) (lf 548871) (lf 548871)) (node (lf 417827) (lf 1117018065336205412) (lf 417827) (lf 417827)) (node (lf 68725987057693) (lf 9445723834631716569100) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131196)) (node (node (lf 1237139) (lf 131956428505155) (lf 1237139) (lf 1237139)) (node (lf 33539064504365) (lf 1112511163147206668) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676963) (lf 108857020432452) (lf 15906676963) (lf 15906676963)) (lf 3178761)) (node (node (lf 10551960982613777399830) (lf 139654084034686) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 1153030368271532102) (lf 565315) (lf 565315)) (lf 139104127639781) (lf 3162439)) (node (node (lf 15637881001) (lf 9297969755648862617644) (lf 15637881001) (lf 15637881001)) (node (lf 14966972615) (lf 8191246156226359771144) (lf 14966972615) (lf 14966972615)) (lf 16980582645) (lf 13087408156))) (node (node (node (lf 872488965) (lf 1116999922052169780) (lf 872488965) (lf 872488965)) (node (lf 2007221) (lf 9298276029010826690656) (lf 2007221) (lf 2007221)) (node (lf 1826911) (lf 9445579727140221845530) (lf 1826911) (lf 1826911)) (lf 140204578824383)) (node (node (lf 5838675991) (lf 136355549569144) (lf 5838675991) (lf 5838675991)) (node (lf 95507501207548606221221916) (lf 84670381850650) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076870068535266394310) (lf 1071977664975962180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391763)) (node (node (lf 105563720712336) (lf 864785690750451740) (lf 105563720712336) (lf 105563720712336)) (node (lf 127007486189767) (lf 140754065293392) (lf 127007486189767) (lf 127007486189767)) (lf 13503584176538450182222) (lf 3490139)) (node (node (lf 4094009357) (lf 900825490267832366) (lf 4094009357) (lf 4094009357)) (node (lf 14430134419) (lf 8781650052977196253192) (lf 14430134419) (lf 14430134419)) (lf 2023655) (lf 139651064135806))) (node (node (node (lf 1188972293469052934) (lf 1026927930309902400) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4362543157) (lf 693629112828510216) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194654) (lf 9445723842328297963546) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889394241)) (node (node (lf 10268893321) (lf 131952670801960) (lf 10268893321) (lf 10268893321)) (node (lf 8523358271) (lf 990895278289027123) (lf 8523358271) (lf 8523358271)) (node (lf 136905372803301) (lf 9445723866517553774662) (lf 136905372803301) (lf 136905372803301)) (lf 3522857)) (node (node (lf 15369412777) (lf 1026937269984591900) (lf 15369412777) (lf 15369412777)) (node (lf 876611) (lf 8190984947447971807240) (lf 876611) (lf 876611)) (lf 16175194349) (lf 3424615)) (node (node (lf 7449468967) (lf 9298023806540972556346) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553853078) (lf 7305757406889440149516) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114833147) (lf 107215269134364))) (node (node (node (lf 147337511141389) (lf 138551888011388) (lf 147337511141389) (lf 147337511141389)) (node (lf 9150449853405299277976) (lf 1112473779751305228) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101321437) (lf 1044938474622943292) (lf 15101321437) (lf 15101321437)) (lf 141303956250817)) (node (node (lf 10404369013426501148690) (lf 1135009370343440442) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1441187619047702584) (lf 12013142084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 909419) (lf 1153052355081388112) (lf 909419) (lf 909419)) (lf 3506491)) (node (node (lf 8486285992611741450374) (lf 954873083440300072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925259) (lf 8117414143935113560072) (lf 1925259) (lf 1925259)) (lf 2056419) (lf 3539315)) (node (node (lf 12953428113) (lf 9371954901322555981888) (lf 12953428113) (lf 12953428113)) (node (lf 104576584825608357357961242) (lf 8117459182130410602508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658288700) (lf 131954482855966)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135001673426501676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1466531) (lf 138554572865660) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861148) (lf 9445732841830971326476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445872510601273245884)) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860077) (lf 1112516660705427468) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443613413) (lf 1062958370958917700) (lf 16443613413) (lf 16443613413)) (lf 3178765)) (node (node (lf 14966579351) (lf 1144024266716463128) (lf 14966579351) (lf 14966579351)) (node (lf 1630403) (lf 120954265763920) (lf 1630403) (lf 1630403)) (lf 139104396091565) (lf 3342663)) (node (node (lf 15637749897) (lf 900825490133614636) (lf 15637749897) (lf 15637749897)) (node (lf 184724396580942) (lf 990866690986868744) (lf 184724396580942) (lf 184724396580942)) (lf 16980549861) (lf 107214061830190))) (node (node (node (lf 73735) (lf 109964250529850) (lf 73735) (lf 73735)) (node (lf 1564857) (lf 1117024664285020260) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 1044919782925172762) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099733975230)) (node (node (lf 10268893319) (lf 1135043458626453624) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021045) (lf 135800021450778) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870067985174806694) (lf 1153043558988234820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326235)) (node (node (lf 123158188458128) (lf 1008905279020367900) (lf 123158188458128) (lf 123158188458128)) (node (lf 7896134315035445444742) (lf 1071978764487606323) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132507192058031) (lf 3342685)) (node (node (lf 1548461) (lf 7084387492795500675124) (lf 1548461) (lf 1548461)) (node (lf 14832804051) (lf 9445795890026731372552) (lf 14832804051) (lf 14832804051)) (lf 113643749955258445950943288) (lf 109964250251288))) (node (node (node (lf 110512261177481) (lf 1116999922857476160) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543145) (lf 135798813392904) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 990895278289092668) (lf 1843297) (lf 1843297)) (lf 141304359002361)) (node (node (lf 12416393353) (lf 109962706681900) (lf 12416393353) (lf 12416393353)) (node (lf 8523341855) (lf 999902479355985980) (lf 8523341855) (lf 8523341855)) (node (lf 136904835899561) (lf 999920069864292432) (lf 136904835899561) (lf 136904835899561)) (lf 3309867)) (node (node (lf 125356406538402) (lf 131956696973340) (lf 125356406538402) (lf 125356406538402)) (node (lf 1679555) (lf 9445363544462503018504) (lf 1679555) (lf 1679555)) (lf 141303419347177) (lf 3244397)) (node (node (lf 130854635823270) (lf 1080990366889197626) (lf 130854635823270) (lf 130854635823270)) (node (lf 5839167513) (lf 8560136003903971360780) (lf 5839167513) (lf 5839167513)) (lf 17114816747) (lf 116561319460892))) (node (node (node (lf 918828891648401546) (lf 1008922874092453972) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105016045559963) (lf 135799081828364) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 8191345264005464424508) (lf 6913040483) (lf 6913040483)) (lf 9482770506747171569856)) (node (node (lf 981886983751221386) (lf 125357748519012) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1441222253865320504) (lf 120954265763908) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040943843) (lf 9445777921807710224476) (lf 16040943843) (lf 16040943843)) (lf 3350935)) (node (node (lf 1333122668064743462) (lf 131954818482216) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 15906480269) (lf 8781496930589865377800) (lf 15906480269) (lf 15906480269)) (lf 1859763) (lf 3449251)) (node (node (lf 16174817449) (lf 9298276011418640646208) (lf 16174817449) (lf 16174817449)) (node (lf 14832853147) (lf 8781541968785162420236) (lf 14832853147) (lf 14832853147)) (lf 139105067180221) (lf 878296496611885096)))) (node (node (node (node (lf 1597575) (lf 109964250431534) (lf 1597575) (lf 1597575)) (node (lf 1387172460663054386) (lf 8265105231896812109908) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 123709890928845) (lf 9445795892225754628108) (lf 123709890928845) (lf 123709890928845)) (lf 115457138711704186634747966)) (node (node (lf 12080840850) (lf 1117018065000661092) (lf 12080840850) (lf 12080840850)) (node (lf 68723839311925) (lf 1071955127001006092) (lf 68723839311925) (lf 68723839311925)) (node (lf 108203214782563847118798886) (lf 122052099571780) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293453)) (node (node (lf 15100797081) (lf 8265105198911463276568) (lf 15100797081) (lf 15100797081)) (node (lf 1459212463387459588) (lf 129754385449040) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 9298240007368016167116) (lf 3260747)) (node (node (lf 7181033507) (lf 963880282963492908) (lf 7181033507) (lf 7181033507)) (node (lf 184724396580942) (lf 1071931485487497224) (lf 184724396580942) (lf 184724396580942)) (lf 16443547829) (lf 13423370384))) (node (node (node (lf 11208302727) (lf 1135014320964337722) (lf 11208302727) (lf 11208302727)) (node (lf 1466535) (lf 1144052859924365436) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664121374) (lf 990876586591518746) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841401)) (node (node (lf 10671546503) (lf 102264245534748) (lf 10671546503) (lf 10671546503)) (node (lf 9298023808194401697964) (lf 1071941381091909658) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66527500754985) (lf 1071986461069115460) (lf 66527500754985) (lf 66527500754985)) (lf 3490077)) (node (node (lf 1368227) (lf 131953878056988) (lf 1368227) (lf 1368227)) (node (lf 15570903238) (lf 1153057309863182440) (lf 15570903238) (lf 15570903238)) (lf 9372026984762366017742) (lf 3318163)) (node (node (lf 15906349229) (lf 9298023803242437673012) (lf 15906349229) (lf 15906349229)) (node (lf 6376054855) (lf 693631313797922828) (lf 6376054855) (lf 6376054855)) (lf 9445854497302812360888) (lf 131954482806808))) (node (node (node (lf 900812294115631238) (lf 117661167542358) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8120639529) (lf 74772159815688) (lf 8120639529) (lf 8120639529)) (node (lf 6510338129) (lf 1071960072789721148) (lf 6510338129) (lf 6510338129)) (lf 141304358904033)) (node (node (lf 32437673631771) (lf 109962840899630) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 1062952873400696883) (lf 12819325103) (lf 12819325103)) (node (lf 136904835670185) (lf 1044957166320730192) (lf 136904835670185) (lf 136904835670185)) (lf 3424565)) (node (node (lf 3154452519) (lf 131954818400286) (lf 3154452519) (lf 3154452519)) (node (lf 1695939) (lf 8117261021547782684680) (lf 1695939) (lf 1695939)) (lf 111830139851395718072385586) (lf 3211631)) (node (node (lf 12953444521) (lf 131954818678848) (lf 12953444521) (lf 12953444521)) (node (lf 8120967253) (lf 76971183210508) (lf 8120967253) (lf 8120967253)) (lf 70926889607277) (lf 16107724828))) (node (node (node (lf 148439304617990) (lf 1135023663659057236) (lf 148439304617990) (lf 148439304617990)) (node (lf 9224227824150620029082) (lf 98415686582284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8634112179769926238370) (lf 8707863105269526151228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162371)) (node (node (lf 51131384569883) (lf 139651399680126) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953559225) (lf 129754385449028) (lf 12953559225) (lf 12953559225)) (node (lf 68726792478821) (lf 9445804944504986124382) (lf 68726792478821) (lf 68726792478821)) (lf 3522881)) (node (node (lf 11342766217) (lf 1080987067146305576) (lf 11342766217) (lf 11342766217)) (node (lf 7449747535) (lf 990866690986770440) (lf 7449747535) (lf 7449747535)) (lf 8121131109) (lf 3391869)) (node (node (lf 1080969475363537064) (lf 1008923977697722454) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14698569883) (lf 1044912086343876620) (lf 14698569883) (lf 14698569883)) (lf 141304224653533) (lf 131954482937896))))) (node (node (node (node (node (lf 548869) (lf 878307491996762156) (lf 548869) (lf 548869)) (node (lf 1466419) (lf 1144037464077221984) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 8560280119092047478796) (lf 68725718605853) (lf 68725718605853)) (lf 139104664395965)) (node (node (lf 1187981) (lf 1135024766928781398) (lf 1187981) (lf 1187981)) (node (lf 35738222026797) (lf 990868891822161932) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604257418583777378) (lf 8781713131959281877052) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3326211)) (node (node (lf 2080595991) (lf 131956831551590) (lf 2080595991) (lf 2080595991)) (node (lf 17248559289) (lf 140749501890628) (lf 17248559289) (lf 17248559289)) (lf 1639378441399517228) (lf 3260741)) (node (node (lf 1384585) (lf 7084360466799689891884) (lf 1384585) (lf 1384585)) (node (lf 7449862223) (lf 1152996279988027400) (lf 7449862223) (lf 7449862223)) (lf 7852564565) (lf 3539327))) (node (node (node (lf 1597587) (lf 878307492533633076) (lf 1597587) (lf 1597587)) (node (lf 1548469) (lf 1117024664016584800) (lf 1548469) (lf 1548469)) (node (lf 1135030266232520908) (lf 8191201130125690634266) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 141304358887615)) (node (node (lf 1237015) (lf 1135033563021803622) (lf 1237015) (lf 1237015)) (node (lf 68723570810925) (lf 846761396367941658) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608413863) (lf 999920069864292420) (lf 128108608413863) (lf 128108608413863)) (lf 3260687)) (node (node (lf 15100747921) (lf 131952669949980) (lf 15100747921) (lf 15100747921)) (node (lf 12027736550504854511682) (lf 140746078945331) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9298240007367613317292) (lf 3244369)) (node (node (lf 1342130966965354530) (lf 9298167914032467279916) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14430150867) (lf 8781641045777941495816) (lf 14430150867) (lf 14430150867)) (lf 974935) (lf 16107724944))) (node (node (node (lf 1122313) (lf 954870336271843392) (lf 1122313) (lf 1122313)) (node (lf 1368215) (lf 806221308240166920) (lf 1368215) (lf 1368215)) (node (lf 140202699579551) (lf 1153006175592775706) (lf 140202699579551) (lf 140202699579551)) (lf 70927023611969)) (node (node (lf 1677910025) (lf 16107307036) (lf 1677910025) (lf 1677910025)) (node (lf 4362592315) (lf 103366106153020) (lf 4362592315) (lf 4362592315)) (node (lf 132506789404873) (lf 1044943972181082182) (lf 132506789404873) (lf 132506789404873)) (lf 3408169)) (node (node (lf 15369412771) (lf 136352864600092) (lf 15369412771) (lf 15369412771)) (node (lf 745551) (lf 7305541231908302716936) (lf 745551) (lf 745551)) (lf 9372022478413690945710) (lf 3457381)) (node (node (lf 385063) (lf 9298167918430513791028) (lf 385063) (lf 385063)) (node (lf 1108007568553951430) (lf 8781343810401557757964) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8523849851) (lf 107214463729692))) (node (node (node (lf 1155085) (lf 16107765955) (lf 1155085) (lf 1155085)) (node (lf 16711688377) (lf 1112518859460280328) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313297) (lf 8707755018878469062716) (lf 70925010313297) (lf 70925010313297)) (lf 141304224686305)) (node (node (lf 10404368998033204142098) (lf 1026922979286351930) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 17114325151) (lf 1153024867290767420) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 1153049056546455632) (lf 1925227) (lf 1925227)) (lf 3506487)) (node (node (lf 11745419399) (lf 900815594260381736) (lf 11745419399) (lf 11745419399)) (node (lf 1925315) (lf 9445426594857286320136) (lf 1925315) (lf 1925315)) (lf 2007219) (lf 3391859)) (node (node (lf 16174669969) (lf 1080987068756918336) (lf 16174669969) (lf 16174669969)) (node (lf 6376104027) (lf 1071933684510654476) (lf 6376104027) (lf 6376104027)) (lf 68726792364093) (lf 878307491057238046)))) (node (node (node (node (lf 286739) (lf 1035935128222482476) (lf 286739) (lf 286739)) (node (lf 417811) (lf 131956832010342) (lf 417811) (lf 417811)) (node (lf 68725718556701) (lf 8560289126291302236172) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513900345000124)) (node (node (lf 1269907) (lf 131956429316192) (lf 1269907) (lf 1269907)) (node (lf 33539064504349) (lf 1044912086343639052) (lf 33539064504349) (lf 33539064504349)) (node (lf 134706081112293) (lf 990900775847247940) (lf 134706081112293) (lf 134706081112293)) (lf 3211529)) (node (node (lf 10671579287) (lf 963880281621315608) (lf 10671579287) (lf 10671579287)) (node (lf 581699) (lf 1153057307581481030) (lf 581699) (lf 581699)) (lf 139104396091621) (lf 3211591)) (node (node (lf 15637749897) (lf 7084387488397454164012) (lf 15637749897) (lf 15637749897)) (node (lf 16040714439) (lf 8707754990291166740488) (lf 16040714439) (lf 16040714439)) (lf 16712114405) (lf 107212988088350))) (node (node (node (lf 4630585349) (lf 1135014320561684532) (lf 4630585349) (lf 4630585349)) (node (lf 516153) (lf 9372063005305799114848) (lf 516153) (lf 516153)) (node (lf 53332690034775) (lf 891797393312874522) (lf 53332690034775) (lf 53332690034775)) (lf 140203773386943)) (node (node (lf 5838725143) (lf 138554572824700) (lf 5838725143) (lf 5838725143)) (node (lf 95509714830349899919622172) (lf 135800021352474) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076870068535266394278) (lf 1153042459476590660) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162395)) (node (node (lf 123155906756752) (lf 109962705862684) (lf 123155906756752) (lf 123155906756752)) (node (lf 127008023060679) (lf 1112516666074136668) (lf 127008023060679) (lf 127008023060679)) (lf 13503516619794991923246) (lf 3178845)) (node (node (lf 7315365933) (lf 1117002670428586030) (lf 7315365933) (lf 7315365933)) (node (lf 8043744303020015894674) (lf 9445732839631948070920) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023639) (lf 107212584484888))) (node (node (node (lf 1188972293469052932) (lf 1035935129564659776) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3825639465) (lf 806229004821676040) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161129118) (lf 9445795899922336022554) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926620958785)) (node (node (lf 10268893321) (lf 1116985076229275688) (lf 10268893321) (lf 10268893321)) (node (lf 4228341791) (lf 990895280101228604) (lf 4228341791) (lf 4228341791)) (node (lf 132506789388489) (lf 8560289158177139441734) (lf 132506789388489) (lf 132506789388489)) (lf 3162411)) (node (node (lf 15369412781) (lf 1008923970718318620) (lf 15369412781) (lf 15369412781)) (node (lf 876635) (lf 8559919828922833928200) (lf 876635) (lf 876635)) (lf 141303419363561) (lf 3539303)) (node (node (lf 7449600047) (lf 1035937877941076026) (lf 7449600047) (lf 7449600047)) (node (lf 9076798001593970114710) (lf 846753701128798220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599019) (lf 13422911516))) (node (node (node (lf 1206988891270258692) (lf 138551888470140) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1531963) (lf 846775145632071692) (lf 1531963) (lf 1531963)) (node (lf 17248821471) (lf 1062952873400860732) (lf 17248821471) (lf 17248821471)) (lf 141303956119745)) (node (node (lf 837756402512576650) (lf 109964048859200) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11806492703664705601592) (lf 7986610244) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040960235) (lf 8781650099156684619868) (lf 16040960235) (lf 16040960235)) (lf 3178813)) (node (node (lf 1384489) (lf 1008916278968844328) (lf 1384489) (lf 1384489)) (node (lf 8634058124478226382986) (lf 8191201120230085984264) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2056403) (lf 3252619)) (node (node (lf 16174817453) (lf 1117024661869101120) (lf 16174817453) (lf 16174817453)) (node (lf 14967087323) (lf 8191246158425383026700) (lf 14967087323) (lf 14967087323)) (lf 141304224768237) (lf 1116999920575774750)))) (node (node (node (node (lf 1138823) (lf 1135014320024813612) (lf 1138823) (lf 1138823)) (node (lf 1466515) (lf 139654084493438) (lf 1466515) (lf 1466515)) (node (lf 12839492372788973043740) (lf 8781695091172493295628) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2089087)) (node (node (lf 12147957907) (lf 1144037463741677664) (lf 12147957907) (lf 12147957907)) (node (lf 68723570860061) (lf 1062947927746248716) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008067021611234) (lf 1071965570347876420) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3195149)) (node (node (lf 14966841503) (lf 7896161310237346398232) (lf 14966841503) (lf 14966841503)) (node (lf 1728707) (lf 135804450734160) (lf 1728707) (lf 1728707)) (lf 139104127590605) (lf 3162443)) (node (node (lf 3154485283) (lf 8265006130714777223212) (lf 3154485283) (lf 3154485283)) (node (lf 184724396580942) (lf 999873890375827464) (lf 184724396580942) (lf 184724396580942)) (lf 16980549845) (lf 107214867136570))) (node (node (node (lf 4764803079) (lf 131954483085370) (lf 4764803079) (lf 4764803079)) (node (lf 1515687) (lf 1117024664419237990) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 1062934181703090202) (lf 69825498701855) (lf 69825498701855)) (lf 9445881518900173848766)) (node (node (lf 14429659287) (lf 1144050657881211000) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472885) (lf 990890334647713818) (lf 139101174472885) (lf 139101174472885)) (node (lf 1908841) (lf 1062977062656868420) (lf 1908841) (lf 1908841)) (lf 3375389)) (node (node (lf 1335331) (lf 864793387331960860) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1153057309192093790) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203907735727) (lf 3211615)) (node (node (lf 1417357) (lf 1080966177230372916) (lf 1417357) (lf 1417357)) (node (lf 16443482325) (lf 9445804897225986129928) (lf 16443482325) (lf 16443482325)) (lf 141303956283625) (lf 954870333587488792))) (node (node (node (lf 110512261243017) (lf 1135014321366990912) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362543129) (lf 891787497708085256) (lf 4362543129) (lf 4362543129)) (node (lf 6510338141) (lf 999902477678051388) (lf 6510338141) (lf 6510338141)) (lf 141304359002337)) (node (node (lf 12416393353) (lf 1026915282704957484) (lf 12416393353) (lf 12416393353)) (node (lf 12953575611) (lf 1044938474622779443) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803273) (lf 1044956066809086032) (lf 136905372803273) (lf 136905372803273)) (lf 3326251)) (node (node (lf 125356406571170) (lf 131956831207452) (lf 125356406571170) (lf 125356406571170)) (node (lf 1794253) (lf 6936669400828223897608) (lf 1794253) (lf 1794253)) (lf 16175177961) (lf 3309933)) (node (node (lf 12953444525) (lf 9298276008120105762874) (lf 12953444525) (lf 12953444525)) (node (lf 8120967255) (lf 8707709956493916209164) (lf 8120967255) (lf 8120967255)) (lf 17114816699) (lf 117660831105052))) (node (node (node (lf 112161729912970) (lf 1008922877850550356) (lf 112161729912970) (lf 112161729912970)) (node (lf 138001394393243) (lf 891789700019830796) (lf 138001394393243) (lf 138001394393243)) (node (lf 15504023779) (lf 8707854098070271393852) (lf 15504023779) (lf 15504023779)) (lf 9482770506746634698944)) (node (node (lf 8043618172539877081226) (lf 126457260146790) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441222253865304120) (lf 135804450734148) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 16846282987) (lf 9445804943405474496604) (lf 16846282987) (lf 16846282987)) (lf 3375425)) (node (node (lf 10920940896786378440712) (lf 1117002670025932840) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129757137707148) (lf 9445579717244617195528) (lf 129757137707148) (lf 129757137707148)) (lf 1728691) (lf 3539321)) (node (node (lf 16174620817) (lf 1008922878186094676) (lf 16174620817) (lf 16174620817)) (node (lf 14967070931) (lf 9445624755439914237964) (lf 14967070931) (lf 14967070931)) (lf 139105067049149) (lf 878307491728326696)))) (node (node (node (node (lf 1204363) (lf 131954482987054) (lf 1204363) (lf 1204363)) (node (lf 12685090997) (lf 9150548947436481200212) (lf 12685090997) (lf 12685090997)) (node (lf 139103322218709) (lf 9445804899425009385484) (lf 139103322218709) (lf 139103322218709)) (lf 115457138711704186634616894)) (node (node (lf 14228324498) (lf 1135032463510175844) (lf 14228324498) (lf 14228324498)) (node (lf 35738221912093) (lf 1071933685114978316) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407277777123) (lf 127550328799300) (lf 131407277777123) (lf 131407277777123)) (lf 3326221)) (node (node (lf 12953313425) (lf 9150548914451132366872) (lf 12953313425) (lf 12953313425)) (node (lf 1459221259480481796) (lf 129750358917200) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9298240007368016167084) (lf 3293515)) (node (node (lf 7181131823) (lf 1035937877001551916) (lf 7181131823) (lf 7181131823)) (node (lf 22549364817) (lf 1152996279988125704) (lf 22549364817) (lf 22549364817)) (lf 16443416757) (lf 123154967126112))) (node (node (node (lf 13355786375) (lf 1144016569262653498) (lf 13355786375) (lf 13355786375)) (node (lf 1466519) (lf 135802974158899) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424395685918) (lf 999883785980477466) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023841377)) (node (node (lf 14429708439) (lf 13422952476) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898730676) (lf 103366106054716) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 66527500738601) (lf 1153051255569743940) (lf 66527500738601) (lf 66527500738601)) (lf 3359007)) (node (node (lf 1859747) (lf 1008911876090232860) (lf 1859747) (lf 1859747)) (node (lf 13490503816) (lf 1071986461069115443) (lf 13490503816) (lf 13490503816)) (lf 9372026984762366017710) (lf 3342687)) (node (node (lf 15906218125) (lf 1144024268595511348) (lf 15906218125) (lf 15906218125)) (node (lf 52232641470535) (lf 8117261023746805940236) (lf 52232641470535) (lf 52232641470535)) (lf 1153058410315284664) (lf 1116999920173121560))) (node (node (node (lf 900812294652502150) (lf 123158725681248) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8120639513) (lf 98415418146824) (lf 8120639513) (lf 8120639513)) (node (lf 8657838175) (lf 1153024867290349628) (lf 8657838175) (lf 8657838175)) (lf 141304358904001)) (node (node (lf 50029859676187) (lf 131953073455150) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 1062952874139287612) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579048063144) (lf 1062971565098647632) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473717)) (node (node (lf 6912548903) (lf 8265096195010743402526) (lf 6912548903) (lf 6912548903)) (node (lf 1794255) (lf 8191047997842755108872) (lf 1794255) (lf 1794255)) (lf 2023669) (lf 3285391)) (node (node (lf 11745435793) (lf 1117002671636545600) (lf 11745435793) (lf 11745435793)) (node (lf 6510256153) (lf 990868890010025996) (lf 6510256153) (lf 6510256153)) (lf 68727732019293) (lf 136352529055772))) (node (node (node (lf 148439304618014) (lf 1135023667417153620) (lf 148439304618014) (lf 148439304618014)) (node (lf 1126003273486450842) (lf 76973800554508) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876069) (lf 8781650081564498575420) (lf 1876069) (lf 1876069)) (lf 3195139)) (node (node (lf 51131384569869) (lf 1026943870007279712) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581245) (lf 129750358917188) (lf 1581245) (lf 1581245)) (lf 68726792478765) (lf 3547567)) (node (node (lf 15637749927) (lf 1080989266169593896) (lf 15637749927) (lf 15637749927)) (node (lf 663631) (lf 999873890375729160) (lf 663631) (lf 663631)) (lf 8121131061) (lf 3416479)) (node (node (lf 1080959579624636560) (lf 1117010368754810966) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 16846119067) (lf 1062926485121794060) (lf 16846119067) (lf 16846119067)) (lf 141304224653501) (lf 1116999921246863400))))))
set_option maxRecDepth 524288 in
private def p23060 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38d2382ce2118a638c40448c53006200e41878705032a38ec38087790e1a0ca41de8e2708da31aa71dc31d1c6f0ec470dc0d11c35389e5658ac7077a31ac06880891c4d38be1828e248e0b314c0188c6f061e31b4241831f0e0a1dbc34c8e2e9c6300c46378ac515922dac71b8e390ef638c271cc039061e1a3c351870f0092012c03d807d065202b4168815d1c3d38de18781b11bd938c60188e309c6b1a5c7164e33809201ec0628105025d38c634b8e2e9c4b00ec7124e2f98de38b60d8806a9c570be40e982029c53020c6f14e27825e04d402c8117022a0c14712c03d0495386e70d809e9c4713a42984e21979e351e03180871a8d387e6e3804904b6348a70ec39107de11b42254e1b803201626aecd5d02e938666a585049c2b00c470a4e17805a3852349c6f50d2538566d480689c2706540304e118bce1052707c0371b8d34a6118855d1a521b8a706c3f10af1382e00780ea8d0700c43414e098b6e19ea703c58d0c1938163478e038ef61a5a700c31706dd37fe62a85e118bd373e0328dce84fb084c13e4dfd9096216432188548e671ccc3af87069bf70f7c20b4df98bce141a6f3c5791bce0c641b74df781a204ba3a6c7750e9937d61d385788ecf1d9c2ae4df3811e028a6f8c01b02a51b0e3a086c29bdf00140d34ded8062120c3414deb873e104c3a9c7310e49013e3a9877b0e4901360278001009937a61d98d849b1734d42418d8a84f7084c13d4d898b5e36226f3c4f709ea15e26d9c3ef1b65379617d824b0b7219ea6f1c0631a8d3786062809e9b8b11bc6e24ddf8c5e113a6eec6250a85376e2e9827a8ddf0c642bc46cf8d9e1de4377445b88b6105202dc0d100b51bc63af86f08d3f1bd434f4dd981f201b22a7c54f0c42150a398c77b0e610f2e2d783ca9baf0fbc2274dd587de1894235844e9ba701940478d569ba311a41cf4dcf811e0fec0784dcd805a01aa6e5c5af0b5611226e4c35906a6128c2a885409b8f00b402546b18ebe1ac26e2c625089d370e6de806a9b8306d40fd4dbf8bce06cc07f85071a2201b26decd110a0d33c62318c0499c3176c283446588ca338422e846319e133862328cdb08ae3382232c45f08d2119466a475782be1272228c73d0ead1136228835f089936ee05d83c8907f16ac170883e8c6b16ac31a4db980f636de0248db58d421de43464db388da109a6d8c0351b5f01ac34b877b0d1e01226d6c37f1b5701ac6d4c69f0dea1cac1cc47218e420d426d3c2271a61369611382be9b470c340188397063a368638187249b3f00c40358d9d872e1ba634f86f50e5516fe2d485be8d6f1ba43c086b70201366e113809c89bb16a426e46918ede1a422e1c5a904ce135c2e147c98b52170a3e2cd9b0f920a543e24d9b852e0aac4024d998ef61d4a695c5a91a55365e1358d2a9b2b13646c84273841603741394d93841609ca6c8c5a904d216f26c7c3eb0212039a6c6cd8300d51c0e3bd87029b17352c18f4d85861a35060188d8500d1137626e8d409b130e9c1e54d87861a01ac6c2c31d1b071a7c37a870a9b031c443b786a48dbb1dd436e4d7f8f021ba26bec14d057513262648d789af716640514d7982c612c26bbc4890af120962d48269104913562d484d50b7935d62d488249ae715bc30748b185ca1502445c88b0c8622c2691c1750462348c362421b8412086a6b8c5ab0b9a18c2365c7630d9535be10985d705011dce3ba87729adb16543074279842609e26b5c5950a1e125c2b6860a9ad3166430746fd8b32173430746898d121bf213cc2d704f1359e2d4858f1aca08dc2de47658b52164c13285bc8d171a2c3b2855c9acb11dc25846db8efe1b6a41fc5d70c691b8634586e104611b2637d87750d911d263c08748904b16342de4819904a20640cc883e9ac715c41254d6183a2092a683c2131a0d357e10985ab0bae15e2683c5d71a0d35763a487810d89356e0d884eb0a0d356609e816c9aaf0fd407846158222043c07a821304f615a412546118c2a15843084d558426174c13f4d538b5e02dc1d383c89aa3084c13c4a3b85920bd41188d230ded24762d4891c947316b40b2847b095d27be4f78a390c8228ea183c59b092d01ce031807285f70c1c17d824a9a9f018c0e1837500e9353669a8d371a971d546a4c76f0e09351e1b980729a8b099c2e14337862a0cda6a1c5a91a8309a42e1491f923e090c31b49218ac215bc1dc491f8b560f242b786308967058c259491b84d2170248cc9191236247c1e889209a7f09ac2e1491d84d6170248cc917123a0f4c48c491787ae0f7448b4d3d82d211dc2574d3b8b1e16ea69cc7790d9d34de1868483005e0c7a341c06b0d321a0c382831e9a6b120c2824d338d361b563af87328d0b1a1436a4d3181a20272697c3f70af11b463bd86d09a27344c3684d2d806e012a695c58d0b7d34a63bf87669a4f1de43864d2584621b64691c7810dc1348616c81d49a3f1b3c3bc86949a3b00e403e4d0d85ce17346864d1b8692068a68cc6951a2f1de43504d15819e092a357c7790d5d344e3bd86a29a231d5c39e869c9a1f10242c185ec9a1b16ac22286570c69342e1c885449a1316b40b1824a9a0f0b84140427d85c2175c13e4d05828600aa681c5ab0a7228de0b484b4930728dc25d89829a03058c2574cff816e0f220c1c1930306092a24ec4750939) (ReplayFast.packedGroup 6 0x383470085789d1706e40c48e8982a6009404f4e8785ba1c62742c4ed0dc5381670280689ccb13bc0dc8e649d07042403d4e818d2a39fe68b8e6c8317062c02c4e7d830201622fcc5f90af139ee1b885fd0a391dee34e86950d0a345c3bd4e79801601f273bc1b91bbd39d6701806c9ce71a540374e7185c2175c31c4d77891e35da68dcd1b1af139be32a860e9cdb0e2c6cb4e6b86a60d842904e69874e0f22733c4ef1ccb15342904e6389de15242904ddf8a9a02240c381ff1c5608140e88ddf1a2b035c68a4e61878a030a72fc69f00d1396e69387008e2704f40ea47058aae1244290443b88761c143894dc58e1e380c0344dbb9a4e1a320c7c18f00b111266a4831c817b189422440b9817202f40154c6f9a2e01ea564c6b10d4e01ea48fc3b10639245e68981a290a30dcc03b47eb8106177a3e5c6a1063d1e16712805881cf039c5e786f5810e177e0db80708693187c37a8784821704fc6e241078112065410140e7820e31a463780e706920e2c1c48c7118d606c408585070eaa352462980310abb0ecc18e410b8bc215742378c7281cf31bc0d8810b01ce247a2c0c13d0055039e0838c6f01ce1a52074c3e901d1039e63480e701f6309427587ca81cf13ac07343118612154c101410b98de06c448f810b020e31a463781b109d60c422aec5db0bc231cc18485530627189433b43118d3a114434f8ac51592141428385810bc2177c63983090aa6245c390831306221fac428855d05961a24179491787ca0f9c3b48c6a8217041c6348c6f18e2042c6dd8ac71596245c07d8c250222043c04781b11b9a2dac04480d11bdb060402c803d1c8d245e6dd891681cf041407387cb184936ee08284e90d2a1f2c61280fb01cd1f2e0898c6b07ce1b8c1868c5281cf1abc1f48e5b01cd042e6378c71020e31a45638acb1b76042c0d88dcd16d602243e1c0d1030e04b417c8dec821713a45628ac90d3a1a5422886850362141428385810bc2177c639830908de31ac1f386e300260c4c188855d0d12042c07d8c25011e3954077410b8f861f2c08582f29cbb1abc1f480eb1cb7004437149178362245c0374e5989360caa6ddc10718d231bc6dd8c7109d21a7434c84510d2206c428385e118e60c240998131011203145b5802d1caf00d40244e5584de069a6e7c0fb1b9e3092729c08f01e1394602c8e2f85f238ba727c02d00d11a5e0688058820f1a5c083834918de0e24635891f07de11b434e869908a2352428385db084a0ec46298e4d80620c72725c3bd0ef9392608a824a9c430e3c70fc4a30a81385e5b58df7806a01ea6f6c089025a377e71780589b7706c46e68dbb16d5376e06580d3049537561c783349b8b122c24f847c9b7702246fb4d97806a363e0e5807c9af300d403e4d67811e027a48fc06b122f00c4629478980d6000403e47818bae0b8413d477f8212363c004807a8323009404e418183020644125477d80720ca23bdc07d0016068a3bcc3bb06511dd60168e1e8c2b019430a476f86f2385a3b6c37907311dae1868dec8a9f13dc2a74769872237123b3c3911bbd1d5e2d287568ec716ac48f475b87c6245a24ec5a509390c76186831c86430c34190431b861a0c6a18fc30d063d16d62d085b48c3f168c30f461d8b461872193c30f064d0cae187832a8e8312e4509421d84120872194c30f06511c661098dda8dff0e446ea46cd8dfe1b3237ac7750e311ab63ba86ac8d0f1bd434346d78dea1b5a35ac6f50d691aae37a86aa8dcf1dec37340158ef600521f6c74107d91af63a086bc8e8f1d8c3a347458efe1d9a045c77f01151cf63bf877c8e5b1dfc3a246b98efe1ae235fc7810d7d1c7e39e87888de71cf437946818ede1a02388c76f0e211b8e3bc86e28cfb1de433e471d8ef21d6a2aec76d0ab91c6e3b5855c8e331da42ae43ed8e5a0fb21a8c71d06a11c5e38d83508dcf1c641a846e58e3e0d42371c71706a108c637382308d5b1b94118467f8dc608c2045c6ad0115005633f80148d0f1a1c00a46818d02005233ec67d002934761c28d1c9acb16a46cb45c38cda170a6abc5ad1af113262d684c889ab0eb46dd426984d21352260c4c11acd35162d68d649a7f01946ab4d3d8b5234fa69dc5a91a7534062d48d44923716a448d4cff8b5a34f2259c5ad096503ce03280f281df019407740f580ca03d207bc06501ed0ce618a833886670c5419946318b5618c2140c213050109fe109827e8c7316ac31c46338b5618ca078c06501e10ebe18b83ae80ef018c03b407180c601c22e0c5a90b8116f62d485bc8b7716a42dd46378b5618da258c5ad096128de2d68a36896b16b425a44ad8b5a12b23afc5ad1a0112be2d684ae866b0c5419a447d863211f203ac06300e91cee2d78cfe878f16bc1e343cf8b5e0f3a1e4c5af07910f362d783cc820f041c710470d8762108a382c75f0e75041e3828c611c82041a0b6c4ab02d9041e6378b6b006a00b40838065011e1c346ab4e478496034c722c22301391a86381868e8d2f06c4637410796d600b401a8c6f158a2b246128c53061a06c40358ded0d2a1a5c3bc877b0d421a3c03e807b1b8e057416881071c3d390e1c7836e9c1b0fcc706470d820a01ec38686a29c83022471fc03f1c7b034471dc18700b138d61a9835f08451d8639e87609c6311c418480891c4f034409a470d8ef6)) (q (ReplayFast.packedGroup 6 0xd46db807c9edf084410b80a29edb18042124f6b8e460e623bfc6af1a2e0e243bf4f6989060c7a74fc54b1e6d12262448e0c941b00c474f49ff80723cea489c0bb0055127e24f8540922317ec2cd84248bdb171c50685ed0e7a1e0a487c90f13fe24441eb891293ff0f6c1ec8a04921f27f448783e313fd28ee0ae8a3a9ecf00e41c280809ecb11747b1c37b07393d861bf83989b0f36841cc4957897a255a511c0311b0d28862d685ab0a79287e01a804a943b010419b495d811a027248cc9d1128a03744ae475b92321d6c50e83d907aa288250eca1f07be288a3adc3e10eb60f6c50e4eeb814a027c1088eea9ebf25d450584bf14253d76274837d0dc53d6e082844a9eb31c941cc4f5787ce0dec3734f558d32380c6a48725063a0e5c1d88455084910ae01c832a884b10941ab842a9ea7118c1cb443d8c3610f26decdbd00dd1cce18e87330825088601680351af201ec6e3804905a202ac0ae877481ab0354110809c9cfb022473e4f518d3a1aa4035800100f53d3e27581a69e9b00dc1944f4b88c60ecc1cb8f499b420c727a3c0fb1e8b00c403447538ea60e6a754c3751d51149e0a88153099a1d9228fc51f06b2149a257c169095d1b261fd80f285eb1b2417a45cf8b9e17441b7461d85a618727a1c4b909393d0600d81569e7f0dcc2114683861a1a0a79ec5cd0cae182a508c583081e17b2506c5c70c39282614e821a85e3190416682f092ef15842b284410792090c31a49738a6618da4b8ca0912ee25cc25c89709413283425f84bd1411283650884bb14193cee1bf83991e733c2c03e4f3789de148a79ac5cd0c69116e1f3845a9ddb04241f58eed00f5357634c8e031a92357418f4f3387de0e441b74f3186fa0e62685c6251a153cbe01b8f2d9cb23cae780876c8c730b9c31c413b88ce0e5209cc13b02721b1a6aec0370d1e1c3c024804b0656096c6ae4f298d222f3a793c6cb0dbd3b5e76b8e528d8f05d436384869e4b0da4290472d838a3472363c72d0d8d3c8e1b484229e4311ac05e4f1f9e160e5a78ecf03072d02f61c880bc9cab1b4470184eb03621b9c03583e5000a395407a4def8da2380c27581b10dce01b403580e11bdd3c6e1a886d508213c660898e529d1712447454f178b52137a71fc5270a42173c71f4dcf8312373a78ac6810d313c4e2fe8471084e3c461b4851c9e1f1c941cb4f0d86120812637cc6f0e453c261bf8f09072d3c2e355872a9e131c8c68b8df69e0f1c8c1ca4f058eda3c0e349872a8117022c33f4ef79dee0caa780c7110e4d3bfe37480689a2300b42828d1100d53bf60168efb8eda1ba40354ef987d21b9a77bc4bb1a59362e1868d8a9deb345c7734ef3805e1572778c4ef0a853bbe3808bce9ddb1aac3904eeb811a092a774c16f03fd3b9e01c838500f51c5e3888716979f00bc5e74ee58e060c7a771c4eb0dcd3b8627581a29d5f03d475780f09dbf072c68e4edd884e108c2cb85cf0af13b6e343870b063d0b862eb82e10c653b6617582029daf0b7c07a4ea9810a3aa276ac10500fd3b4e1e883289da30ec42244ecf820a394a1e6c0bf0799391606a8e449d9b0fac765c3870dc53b261da8e9c875b0eb41e54ec7811e03d2762c36f01ea176413d4ec38d1e380c7274ec181220f041d74ebf828e00aa72cc3831cb135760af8d5d0ead3af6273836e9d77006c0aa4eb98dc21b140bc4ead862a3ab275bc04304953ad616f827a9a3301ec68c80689d6713a42824eb186e2180c1db84289d5f0b7c38c4ac7958e15e274fce9f00d1385e0d8876a81cf039c7558e169d5b13bc7214eab86ea021c754c1bf00e931ae2c98c6a9c2702247094e178ef2034470b877901ce02240ca84911c7606e46f84e178ef2034470b4ea78712042403f4ea5813a167c04f4e178ef2385c044818700c13a8e23884269d4301ac74fcd83063d3a762798e3f89e215e270bc779011238fc19e4de18656071424c854098e30ef41944c699c1a15e4279836e98c311fc18f47378dce1cda629c4ed0dcd30966a28540979f0c7402483b11bc12dae1c48d788ef32f3c3bc8c6916d600d401680e718a60ecc6f4831d01f61c043858c251a2e1a4c0478e1701e23184024835707fa31c40628e65013e12541dc4e9b86120c146ba4e1f89de0e3c2a48e1e9d070e247414c6b84ca16fa563c091075d1de66358779179e039c1b88c5303722dac01a802d158e39946388c610d461a943818691063a012c02483b102de31b60628e88959700940a94ac786e2314c18a8035158e2b2c23f8495091a0c7c70687011a2e318463884ef071e1534432836e98c30e2c6c7477998d61de4073855706e212440c481b90e0a399427084f1096a05940a94779979e31b45b58c61070a039c1b88035005a2b1c56581b918a63a6463884ef0a9a3994291847f092a12342f9831f1c1a15e438083b501220ebc69387789d330e1424d81cb1d2f0cac6c08d1c9b9f06e41024c6b979e314c1868b6b005a3a5c63483b31bd20c7407d87010e16309468b869f00d6385c6e78e5318d60f941c486e3033635e274bcbcf068a314c073837116d600d401680e709223994638838b039635e435186a50e061a4418e8049076203147454e93835601aa70bc10502263a4c70b4e958222391a749c38918d53a462f985789d1f0ff42bc4e8d86e21474700c6030be6) (q (ReplayFast.packedGroup 6 0x346a17ac25505ea05d2449c2650b8121f61c2894e8de303e4138806f05621bc434d487586da0d6c0dc852288131024449840f10e91f4e304852288131024205840d10f910263e984090fc11e8618a83171ef11e7e3d0879f00553c9632a8d2a9dbf164448e46298c52045c227473f8d561cfa75bc5fb00d938ce392876c9c131c8c3b64df382fe129c6ac4dbb80d6380c6cbc7251e61181e30385789b1f087c0c68150996f345c7b54aff8712382257dc0371b761db2421c03f00b91cee3918d171dbd1ace01c8e5882e33adc0b88ca115fe2bec1bf83990e461c9c68b86910d662e0c1a284b704411ace650837f0d662bf4580808901a20164019807b020a38bc09646b9844e0676047809c82e306745f281711a8e32aa0b8cca102e206745f2808708c623ca0cec17119421acc0ce837f07321c8c3938d170d221ae45c186f781a2018235cc37f006a00b4719419d994207e40448b8306fe00d401683990e461c9c68b869100f6012408280c5026105c665086b308aa05c465b8551197a0e7c3918d17033a02247368b82833b11541cf87231a2e32f41be819d1b2e2e0a0cec455073e1c8c68b8cbd06fa017465e80331b1d05c60b88b830112067233fc41f014506760b88b830d660674019805c833b32841bf8455073e1c8c68b807d033a072c65e419d8d6605c45c18061096e37ca0b9cbe5035a316a0b8c03519420dfc22a839f0e46345c03d873b018a04140b8812d03de0bfc46a8c5b0bbe06b45f24171806a32841bf8455073e1c8c68b807b0e4e1a4439d80ab00fa0b443928e0315fe2bec04381f917ca00b40358dc700d205c40b9867f0dc21ab435c86f70d82067414f82ec833b328405582d11086067408681ad03363d5c080419d81be036c371819d00290ff60478e5307fa34fc77bcea50772027a39dc73b1d6f1bd45f24df38aa634f46f98cbe9cc7006c51c83369c0b11dc25646b38d6632826f9c5b311f51ace359818717051ace0b7803506fe37cc3598be49be707ac0fb80709bc70dfc01a83991b773c0c0254d2d86fe00d4359c3991e06371a1a6c0371a5a36ec72c434b85fe04d2008c34b00220d346f082710d661a140d341bb837601c26f0c27101fa03aa6c3c093021e03c266fc22702a10c0e18182c493cb05f409e815093c7061c0448204938b12542468578938711647b149c1839636da4b1c3571e491df62f384e91b79172e09e8e4685730ae43084531805e1c9439187270e06349c3488ef7063d10e61c2877c86930dfc18683990e4a1ca439187030dce1d8468b831d063e14bc298807f0746161c23a85cb05aa10e41a449619b0e3da24a9c49106ea070c731494f8072345c6938de100f9252e27581af04e20d4437286b10d0a03ac007c00f1e9d24fe017831c8efb349c68b80390efa01ec1dd8f5a8a170dc41b4850b08510cae01b832a9277124428f4735882a397c39a47798bfe147a17ec2fd030a081239dc02d1e391ba60208eb68bf71ba43b6439d88d20e7208cc6070c0616642fd894b0b2e3dec4b080a5018a034408c87790196049401884690e760fbc78c837f1e3a0e5c4c98efe8ef300c44a78b728233165c2cc80a501a2181c4a5806702321de249ac0f90efd04662cb8599014a032c0688119024a031430386030bf63dec4a5896112a61cec1f78f1908460d4c2278c4304fa03e449d893f050a24d24a9cb9b0062254c1f78f19006a310c02480f91c09258605280c501a22e0c650895f805a253e2348f1c9297180c4a5808717c9252e30185fb1296253c2348bfe929f180c2cb8599014a03444a58b51005e031478e8bfe8e7716642cb858d0aca0f2439d895f053627144e083d31385252e2cb8599014a046406580d11ef617ec301858d0aca3cfc6f983ef0792254c4a7894b175604245b1495388d2117c66f494f818a165c2c6894b12a6253a4afc9e913c60f4c4f24953805e00d408480491eee337a4a7cc431bc60e7a4a5c95f12c60f4c4b0473b8b2e16342b2895312961cec1e9894e9efb09ec07a4e939c063a4a7bdc5990b2e049c0524d9d9b3a01a2721c3151c8536d601a837f1bee36d47b94d2988ea34a27bcc0b707953dde3488727073d378e3938691006a3dca2fdc5990b2e16542fd8de30145230e46488c107a6230a78ec03506fe3c740244daf806a00b46d74eb581ea3ad40784f758142378e01281548bf7165c2cc85fb014933ee1c2877c99d70dfc70a48e386fe0e5a2fdc6070c0617ec2cb80d111c632fc5da80c51912320c3468d171bc633ac60e80f9189e04646e94ceb824e3cfc1f783f519d633ec627837f1c1304246fb4de3818a2ed4641868d0d1e380c0178069183a049c79f83ef07ea33ec3bf8c4e990705bc02648e38c0617ec0688bb50c0e32240b780c50b3201343478e03197e00bc2b3855f1bc63074034806b01f20a9414f8c4f0196238c047817b05f2391a4efc6090c0e125a4edc41f0b2e182a496c44505ce18da12fc5a104be02ac356475b87921d6a495c29f054a0a4c4da492992560a3c494828512590a3e4958289051e261a4c7c1b91e6d26160d881ad190524ae49589850536263a4c9cb7301f22d8a4b5c5fb1c110a461488999131a0a144c9429192d6263c148898692d70a2c14e8984816b277c4ed84bf12d502c605a80b100553dce01780489ee30dfc03e4db786fe) (ReplayFast.packedGroup 6 0x3dda0ddc087037510ae1c2842a8dcb11c47b6468189761d5a26ace19063d0c863318d64816f02dc6c4410b89ea042a134c5af09a903ae2c7826880f30d84291407180f206f40758a69006201c423f8321061a083c106880514c501c60758a6900620c343728e6700e20e2c1908a63039600d434046e586e22c443438a6281d703ac190c32109de01c41b484e700f218241b88031041608340e581a90da6352448f8428864301e43048371037a00c4186820b041a1494291847f0a9a01c41c581cb09da06a436986851a921a7435486e506423d1403f80df07622f6455840eb94d200c451f847f01d6153452040eb830e01e40de80ea948301c45988b10947f01e40de81871163089c0ac4805806a3b6a3e9c37f040f2b341cc41a186e21f4a075c08905fe081203cc1a1116203ac553837100f200c4186820f041a06b4035869d0d2a1a1433e8351100a00d42738071149a081c52b41a183720682402c4ed06a1081e03283f51c850686520837101d6081c10588b1034228fc03884ef0a9a0e3c4498e671442180c2f9848d1c1a3ab4032827f035a201251fc031041608340d684ed00d6347c0d341a18062081c105820d147e06b4035869d0d0a06840e58ac295632cc45584acd9b420c7a340c20f041a1a04352807c916303ac018830d041e083401c88b0948303ac5348a410062081c0d6806b0d3a1a141a884ed1587377c0384aa794d200c4186820f041a298c01a88b18cfa1a540d6806a873711841cd46a786e206542ab849102b239940a9813d027e147c2fe88b100361a9a458c33b096a1ac663584de8d4f2cfc02f4351841608340d681a681d706e45348acd00f22a9c1fa806506e200c4105820d06a22b5c0758ac31d5a01c427681cb03521a1439480711e62039a075c30d041e083401c80eb002a15343878b3486a329a45668079154e0fd403283710062082c106855701d62b0c7568071071613b40e581a90d0a1aa476a8e5281d70dc4186820f041a00e434086d306a211fc0754351841608342908e6709ce2c8c03840eb861a083c10680391db501e6018830d041e082c03c80f901d62b4c1c4810907d603b4358869b0d4e0d44035819b1d4d03ae534807901f22b341b883ef08da36cc21185fd07622b9407380e586fe11a46d14079861a083c105820d11623d1434e86950d0a1abc07280eb00f20d3c0d44c7b87ea109a59fcd6509c92cd672c807096630c7c6d08f309647072c0d44b038762290a571c0b707863bda562c59d092d2af63468eee94d300c43678de914d203fc07d8ab1158a034435c4a6981f600c4186820f041a29a433e868d0e021c8c726840b11c62ac47d28a5c94d300c401a86cf14b9290e0688d669163083c10680311e2a3d12395c8b10a7901c60388b228e1b11dc261875e80e30dfc7b5807116050d2e236842280e31abc3868b3100e22a6c107820b041a0c34018867d006600d4534872b14862af407c8ae30112034417f834b025a11b40828b3507d603b2521ca43040e0fd404780f51ca60b7c0688d871cf91cae0388ceb15351c360388a9b160600c4367c37f1e950ac607782270b02376c04e40838e1a3932038c2b100e22c0c5918687010629a2343c37f061a083c1068035005e0e64343872a856306ac105820d036e2a6c1588b31036a2b8c0dc8b3f1e9e1a143678b2298e7034472881348d9f1a741bf8f511bb204146e98abc856306dc54d81ab041608340da81b915c62cfc7a786cf0416082407f85e70561317e01b8f72985b0de41954bd987ea10a2077c275022203ba203c4070dc50d261a48c7296ef09ac2df4ae78e4a3eda1a4cf9b185a31ec3818e030dea2f647d68b770112317c0188e4d063e01ac1d881ab069232140ca8e1a869311fc37a8bd900622b94573848319120dc47338c8b09da072c1a44fb786fe3d4a616cfad16ee03446168c5e9f6b126c4834c2d9c061bd45ec87031e8e393461683b11acd3ece0188f4a990300c47b087251c063664381806b19020c7a7d8c38d06dd3eb67d686f517b13ebe1cb8ee30e493eb62a28c72990314046ad454598be3d843928703127e0ec46cc83b318f6320421285db1ab632241b8842318be3d843928703127e0ecc63d87231a2e0fbc2a24fab812e00aa640cc5f1ec21c94381893f076631ec3918d1708da15162a28c809f530ec45114fa798d61392377c3170ddd3e960478bce9f470d1c1cb4fa18b2216ea774c1c51dd13e7e0d88dac9f3b380c7cdc7251ec13e660d88efc9f2f0c3c1f383810dc53e562a0853f05ce13dc7c9c4450c693c661fd8f189f231a443938f528abb00dc6384545871200d403d842d0a8a30b401787250e063d8c2ae8c7a9ec704146e9454599023d8c1c4807a8a7f15141b0853e9f17023c0774581862a010c2c04c71870231c244cc637107e0b6c16047fb8afa12fc12e85b48f471e8c44c8f8b0ff53e3e113815691332264010816f02a53e3626c815491331e8c0f888989f1707dc44c4f898b0a086a7c3c4d91a853e1633282671a553e0e0108f81830e054a7bfc5c91b253dee17286369eef190430fc5c70c3d3da616e82809ec704246404f3f85ba150a761c02118d6350c0aa4e0b822a045c73e4d1b9a721abc0d281a1069e382a445c88b1155263e01680351d86012a449c54d131d164e2c98892929f1a5468b869d0d0a)))) (q (q (ReplayFast.packedGroup 6 0x37346708683144633b423f83b109461ac63588f7497b301941fa8e53011e2f626acc0cb01a6062471584a31ac2376c3748d589fef178c07c8dbc8efb0bfc3be4fed8e4e39f2750c47f1d4132062d485ab0cf1019e64080671ecf034404481871c2f38ec70b80609e9306d44584e17807e0cf2670c38b006a1a5434c8d170d2201ec03e9003009102ce05981349903019c6408e1719c1347e7a4842499c306c468f8ce08de31bc46204d619c563582670cb9919ae373434e8a2308a20ec423884eb19c21092059c0b302653d2676f867a9dab06d47654e79868a23e2718c08900b70cec01f805a9bcb0de47d94b17838a07f23bdc1cb0d0b1dec03540f7991203da2e7c37f00d61a7434a86851a2e173a033c1b100cd0ab67a4839880cf019c71882ac94b31a94421c7111481173e7f6807c855b0ab403385cf006201ac34a8d170d3a1a147f88b9d03963b841c58e788d931c643c086768c27138424c842a8b9f11c42ad830912d606242e7820503fa1a0c5118ff108fe0ec45308eeb1da9173e0858189036a184c2e78ff101cd184e08584710ab60c244b5818900620764341806b144611fc34a83b115c63ffc693833f09ca138424c842b14b2109470684231c6a19547fb45cf88e2156c184896b0062080c71581c503a23fc45308a5f09d6346c7068de516b5019e0d882ad00cd14ee11b81d480cf06242ad83091ffa022408381c500ce09b44f181b51fe2039c68f83779fe200c466c8cc309d2346c61e8b03063a1c2438086851a2e349c0d28f67148209bc08286c919a909b619d884280cf0c242ad89e3036a041c044806709f60ddc0c48e2b03a23fc468f8b13162e345402c8785002e00742dc826d044a053c7f484df0ce614ec2e786129ffb3fc468f8b949fe300c46d64e61806228ea6f2cd87049637942dc85db1ffa11fc2844b159a2a1e1251dc3b301fe39823bec1b504091c6e07f877c8c73088c3c243518c7204c2156cff1036200d40188dcd0d321a4402480c50096380c392869d0de61a1451183b10d0611fc31d900109d61c6c6b38219044e039c1a883b3162a30f406380f91a3609c451d82aca01f337c1138190a01b0ecc66c500b892616640ac4ff183623fc2804c16f1bc5401e0e986270a7d40160828130a00702ac16881cd0ee940061ef88e29fff156c0c48ae308e20c244b5838f0946137c2dc8ed51b92150429f83690caa109a76ac47103b2074c76a85f108493fc651183b1006201ac34e845108e23fc42124ffd9fd219e268dc27101f2346c73940838e06020a7fdc5a30b4a14b27e8c031063e393423f8fd09df700c477d4ff988da10927fbc3590a85375e2368dd69feb0dec22e8d9e85670b5c15987189fe70c6409f802a92ab12fc4aa4ff18bb6356a130c26104953a4e6f78724954f00c4553876d08fe1c9474981529fdf1c047794fed80163b827f5c09107711d9e23683ef0ecd3fa629b853909bd377e2758dde9f83118c7e0837d1e0d314e62987249fcf0c347d74fcd8936228a7abc469140510562f380fd0829352e1d98463061a3d943928fcd1ead062e3938f6481af035c0c54509863e352c2844fe588fe055a31bc2db0c6d1c6e024804b018a05bc7ba43ed87da1c6a7f1c1af1ea13f862758f509fbf071429f427f8bb209fa7eec4ab06713f6e3b68fd98e4a1c0c49f87270d221c8c69383791e9a0f5462f4fd79f6e1c943818ef29fab00bc1bc8f4a9fa704fc23e44f9805204fc1b785cf09f13f461d88f749f9f13a42834fcd869e1c0c39884fd863613f42084fcb804a028a7e4c0a31f8f00940ab46818e8a1d2c3404fc58e4a0ec47e1c703127d3f061f48f5c9f7f189423586789f7b084410a81549f77085c10880a09f730cf447c4fad842208542b38575092e05527bbcdd317893db61db85788187033404680c292970fa407e894a9ea3178c2834f179eba1c8a049c09301ed3c562528d589e270fd40794eef87ea3b1a776c211042a055a775c18504460562699cd3300dd3b6e1f480fb08293b560ac821102a604f409f8ddb0af20ed47754ecb844e3a3a761c31506821e72747c2ff0589312e1ab83690a4530ae61580f901fe312a615cc2b01f631e2285c3710a3e142c29243a7874e0ee273ec37d073939860378d83063933be1be837b19dd2e461be83791721396622c8467175d064e182819304092e361bc837b171939460de86090a3d392e2d683389c330cf402e4e15837a0682634c37118d101e61a980788a630de401b85309bc306b45b64ddf86f60fac3714c83818a320a6ecc3e709da3b2a6e7c5571275368e01b8e58962306145884da1842e084c07a46a182b2055c0b78025013a028c06283b1009a1a8449f4d1f8766288a675cd511279322e0478227014532261ff8e8e873f36841cf4c858e4a270a5ecc1110b02391a59fc13d02a52cd61a08970964700a40a84b11843e0562572c5af017e092a571c5ad1e2d2b360d6834895870df470a4ab186e218246d94aa780622b343b64a69863e36844e14a6381762b8a378c1ad0de11df60d9877c9477095451d492b87123bb244ccd7111311e261bf8788851f24ac1474a5786e23c4a09dc37d02751a9e0dc86a6949b0fa46f046299a763b0a009c46f0c510046009801094830e147254a3f8366376248fc5571b9d20160208e608e0b06e43824757859a) (q (ReplayFast.packedGroup 6 0x2e9271ece5706fe238c03d80c508aa40125d9cba308ce2eca71bca1f1dd235e2201c40303361b8a2b5c56b0771384e2ab8e6a887b0e2c1f581090879381e304850a9b831bdc0278e7c9b7712647ef4cc38766330a6dccc6b0b7e163c0aa4d8d85b6150a6b3cd13034935861e88cfa9abb0c7c18e847f07623a22670c1d119c13566108821502a10c06180870899c3074c1254cdb863e0c7423f83b119ab06d41138fc898e32b8c6384c739a5616fc2c8842898e30554130c21104c131b60188f49044e337c23f8025063e027438580c50d26395a595c2271e92337c012813f060e028a588c55b060207f2586c70318c12c0e1ef8d9e956b031435c4a5d8e4e374251dc3090ab6041a3b5c0ff01f230f23aacdd901fe39ca38ecdd91fdd1c260c4855b040914c6298876c8def178c7e746f1836a2c42369c2ff1b811a0e1c486e289031d940aa4229836a07f2059c0b30495069e37483c50671019e114806703621dac0d38ff119cd069e0d380311b5a1a0c0188dad034e1b4c5cc8089030e386c1d8831d09021c22369c0311b62288c06283b1014a359c10c86f101cd1ac60c38df108911a0e2f180e68893022471e41a780620bfc0da82271d1e0aec2ed826f09d6142423f8157004a04dc05181a70762112436946399c5e38ea30ccad715b206ac0188f610e4a1c8c39387031a2e1a4418f822108fe3e045b845cf806a36e227cc5ab0a7d12161f38410845306c411444219e2e3cc21f6c68f0d460882114c68308fe06247a482290112019c210803100d61a7422883ed0312380c3928a2309f236c4062848520022972242c0311446121427cc0311b5a13561d98b94884300c40338229011201ac34e845108420fb625b85511b5a0fb47f080e688430624114803114460ec4341847f0112019c26a815918d6139426f833f094610846368db0884302240188421173e36ec5db44d5845200c40358e030e4a288c04484b700ce076426a8db10b9e400427c83ec8b9f019c11484d5006212166d680e70bc6121227cc03109aa36c4062818914460ec4341847f011213ec27c833f0e3913e61c784a31b92137c2a0836909ee381c21444d5806201ac7018725011210847b08b9e8843062451183b10d0611fc04480311b5a039c27584d5024e034c2128d2b09be108427244d580621c7435884218c320cfa114c1b1045110761bf8f611e1601fa20cc70316050e8e0478e4686ef064466f42298062173c6d685510312019c27d83a304da0ddc67684e909aa11fc114841d19b508a65968b2919da00c411480e701a2016400c803d007638bc723812d0222072c5864377874600c42e78dad08320ddc073841d83123d2406884cf1c250dde0c4826d006236b42a8841d0e36072c1bb441d9cc2336220cc189074609b42e7855109f6106411484cf0ded08a60da82ff03f63e047c181591dda04fc09e822903aa091417182dd1c1a04cc160846d08420e4c27c441983120e8c13680310b9e36b42a880e70bc6034470d8e1300b20ec42678017003a37c418e81ef0e12389c228846d0832107428383931d79173e0c4877d00ce0e8c1368a3b156a062401887550c721df41a482f90406071417182dd1e26173c586cd1b188d1d560188dad0efa039c2f1803101a2386c02c83b1003200f418e87090e16114434f875500de03e47e78c44956b06243be80311b5a039c1368a3b1c562c34385869f00de03e40688059003200f404e87550422088c55a8784961b06240188b039c6e0c7231cc0311b1a06241368031063e0c7423f8ae316062ca406886391fa12c0e018806b06fe1a546cf8d2708aa0f4467d8b0d18e528ee0188cdb1b5a039c2f18a3b0062330c01c8b03063a1c043858d270d3e31c40378cd501f23c6461e4b0380622c0c61e80f91655336e0188349147600c466d8ccd00d60dfc01c86951b3e288c6938ed297b303447094b2b80de1a743798d1b04e2071476c82ae94c33cd42a148c39c5e278a3acc37907291d56068809d044618561fa86151ba50e8e0d883a30312019c0188ff10eaa03140658db1173e297c2758a610eb2154426a8b9d08fe3d2407385e31fee1c6c2838b5b172a1d4478c8bd91a4e2e5c5208b888eb313ac5cf80d3031200c43be80e70bc6142423f88c309c91d567f883a3031212dc03380310eb215441f68b2b09d6135423f8f4901ce3fdc2f18b5b0a0e359c76887549657121446a85e3036a039a3acc3a30eb12c9e72d842a8c33297c2d684a30c322e7252ec4b700622e7c6b083ed1b9a332429483851ab9230e63585bf02aa16447e547598312019c38ec0311b1a0c7c7e8847f1f4d0e8e0c4806700620cfc7f883a3018a032c6d88b9f14be13ac5308759099e15447a48b9d0e3a039a3acca6109d6297c06581890efa039c6ac8b9d0e3b1c6c7fb8b9517b22d6a1d1c33f031212dc01883a3099e15447a480e707da178c2428b9d14be13ac53086198e363fdc5ca8b5b0a5b0fd46c38bd8890b373434e848188a2356a1f6cb9f164e2cac6768ce11b990e8e19f818900620c343be80e71ac2178c7fe84990996128c19788c309d20e2c38d850709aa3fdc3a887550eb21214240871d0dc6352434f8ffb0a5a0c746e686190c360e8c52e83ec9187288c1d88d67188a03e44614ffd83121ac63418a2308fe0ec43584d61896e00c45cf8b271656) (ReplayFast.packedGroup 6 0x25d2250c371084511e651c8152826f00cc02c8119896e3d9a072c0e501f203fc62440e5985203ec63b40598066016407280670232019c25b813701f20d1445f892f03e2251209bc03100d61a646a486911b5a2e6c62180351f4904665b9847901cd039601981b501c902d60c2817b049501be18f831d08fe0ec47e44059806612dc7b3803300b206ac072807080b306ac072803100b21b3c03381ad18ed01661bf81ab096e019c018830d068a016450680691a8222fc23f8e031eaa046477587250b82238c1ee894680b312dc1a281ab01ca019c037837f035603940338031006a02d423f831f0e02352402c8d170e4e0c2403d839d020a15146e980f9189d02d60d584b70d42164c05a88fb11ea12fc6f140b5896e06ac3508593016a07e40f98f5e816b12dc0d586a10b260dfc02c9009063a0ec40d58eeb006a0c347448153159602d40628137027a2f3c30a829f0b9e1a3c61480db0029039625b84a101ca019c0188cdb0e161a4c7398b9a81cb12dc250822705fe019c01880e509aa1b3c5d244d580b2318435040e5896e1284765860106fe0bfc033803101ca11fc18f8d4900b21c9c1ce8bb481cb089c3508cd5176a0ec407244a1830e2caa196cd4914b909b61f48416846f0c7c18e847f0762142a09cc1fd046e04e2063c3711896109a054c0a903e207bc47740a991aa07e44ca4071835a039a037c1ad16e5016601a87010e16352468b86930e4e38f2019c07100663ea40c380c6806701c40188ea1006601c402c803100d61a646a4806f06fe11e46cf8463174501be5cc8ef319ad01660198071015200c403586951a2e01642a68dad19ca39b45cc405994460ec402c8371069600c403586950a3a295c3ba8cdd01ce24d46204059837a381a019c06f015201c4018832d1d4206542ab8ae3011206540688059006609b4018806b14461a541d88d171f7638bc08381c51a3a01f41bf8cc2865b02a4353806e827308d40ea406f80de02a4038832d144613540188db11446373434a86990d22352418f847f143e096c0b78d270aae019c09c833f0c26330a09cc5871b9a1a5468b85571cda40342778e21038a04e44a7432f83fa04ac0ff432d80e23fc2069ce59174211845d4406f80e200c4750807101521bcc2ab80310a3a1de4073806f0d2a1a6468b8d49063a0ec40c480d280df00c46e6806f01f22d6a069c55715c6034c26f84e5067e1284251832f065a22ec491836b06d23a32491c3711d6210a42f98ac69177297c7368b248ef302a42ab8a5700e20dc451183b106961dd61bf8d9f144600c47fa83df08d236c45d746f386e2155c0de860918963ea421446e5849207521a5c3ef0695116e01880ff1a66179422d451d86e23bbc6e982df1ca209ec38c84f30a391856047861481a7155c52b83711d16034c6b28f1118e518660de8778855f0da421440a980e202a415780670c32338a31cc0d10c711866157806700620dfc3678ff51b3e288c6798cf908aa0f7c1ee83b11ff2022406888bb1f0a389a20cc2d704050abe51181950762031e0448e1a815301c40338031061a031c59c8b3b176236c46e680350d2a1a6451186911a92287c18f825b0b0e04e433e894f0152071c30c40c780e2031c0c4806700622e6c03586991a920c7c23f8f4916e6288c1d8803100d6380c392869d0de60dfc6cf83b31fea0e745d28bab1ff23c6420c85db1aaa2d8c68d8271038e072449182f5055d031e0c48067006236c46e680c50d3235247e882270062373434c8691143e380c3928d49144600d46d883df018e3e944718c43163e2c6c0738d1b02ba18660e4877488f3288c0188db106fe2c0a20cca2308162e941d884691fea2ed45d586e51e32264a038c1ad00e1100e50f847f0f950b8e4b18eaf0a3d01c603882e31ecd0fb60688e1685c706ac0ca82e301ce0dfc1f685570062022406881ff00b20714019807d08321a8a1f6c0e7032a019c04480d104da0164633801b154d0b8e0ca81ab00ce0fb41d78b1d1642022406882ff03f601640968019007a00ec17180d504950fb60ca81ab0112034417f812d03f604140e2841c875f12447a4439f873e0c7a038c47901ce01c45b8837f15ae2b641f68703006a3d8430c8727004a3ca2038c4790312039c0d58031138212442ab8dcf1c2601c40d5849102a604fc01480212016258c56581591ab2039c1d786cf16d901c60c481ab01ce27042488153027a373c805855715c6384c6ac8031159e06ac2488153027e00a40108963159605640388d5901ce00c41d78d5d0e16100c72f4acf9bb62b7417c820488070dfc18687011a921c0c68b872707da35e44718403159d2b760628125162e36da1d7cae318d2295c1da83af18d6139426f832f067d27061bf81ab03123564033803115c22b7c5b98add07da1c0c18f847f1aba054c56580c5019604f44e08db71c8e321c0e282f90aa207f2533c7010e16345c3498e3688f311e411381ab00ce00c47658a670bfe18245d98b9919ae31b4739816f0d1e263c38180fb063a31041d88c8a9767089c0188e6108fe0c7c3858d490d261c9c4718bb31ce700c4636816f143d398635086cf1745299e0d5803117622ce459d8ce30d420dfc23f8ee507d911e60d58031044e06240ac84910926054423c80251ab2019c76582ff0576028c2e98c6d14ce2e6c2bc86cf076a))) (q (ReplayFast.packedGroup 6 0xda405e43838706210c39c475380720e143a9443586fe1c046a48d171a4e1c9c7738cfb086a0e5a4c3c87d1c1118c6073863117963d8439289870a0f023c283463181ce18c4033899906f225840178b4313e30224068818700c30cf4030499998a2019c5e6463198b2019c5ea45d58baa18c21a3c3b3068e3d2a4c6c30d1bb1261e0338c5118420dfc7b0830f1d2526061ac8f228887110c1e645738ae6158c1dc497f930e25fc25c8980930f12fc25e8a328833354416e841887ff354413d808f07fe2c32152cd851c060a9456342f7805a371421542f388c637aa154c43906d221f2152cad50d290a7e14f82a905560a944de42a9853e26641548986853f0a7c151829b131908be17b822f05e526d61538295136926e614382a1053226e24f7c9f113de28f44f949f18c2e27c258dc64516352c0e1b88b0282ff05fc78a42fd836a0bf2035c48d00d52f4e0478ed6976b353c2ba421d8b160872112c18d04490fde1fb8ec08c33156430c4767822e1d9a061c03b01852dbe2c883a6933b06e46e743ad817e267205dc0bb07592c7602c8b1c96770e1471c4b0d80ca3b12573c3691db918561de861495a72b4c62d4ad59a4e3582569c1370dea2f5a3f5c0390c4a0e443a9c5430a7a071424c8e968d630dfc586447d80da380c57342e98c5e0be417443738ea6104a0e1cf191841005662b80e703862f4c7b087251c06005423e8c74802b039c0e18bd306e63d84392870300620c7c23f801518fe0dfc4b08c7d1b5a06ac1b88e6688fb3d1c59d8c2686e7070c0198bd2802b039c1be83990e4a1c0c62b83730356070c5e9801500620c7c23f86b086e7039c0e18bd306fa0e640e5878883871fac00a40db83862142035c13f095211f200ac37301ce2f4c5b7802d006a0dfc5698ad5176a1c9439187271c06345c348806b1c9e35e403d8dc700920b440ae80ab04b61ab4360810d01b600541868c56802b065c00a4bb38ab22eca5dacf6101cd2ece2fe8c4b16050dce04383729763072c79d4a6787323c0c72b437396de299c62b8bb118fa039c1bf802f00ce2f4c1b98f4b18e92ec6073837f06e20dd463a8bd318ae00b47a54ba19e6239fc3914a6798ae2dbc5d08bb10356039c017837f196e39b463f854d1cce299c6304bb196de2ec45e9890701cd2ec66a78ba198fa039c5b7807317a62e660168f9e96e706c43bd4b718b660d2259dc37f1e323ecc62b499d888639a24cdc99b13460f4c4ce4b3981a204b2590cc6b01392c7e6c08cfa8877042421d42e58a6e0b94319405d803601724f8c9ef13e228f63228a3c93e318f44f84a3d8c9628f258dc63d0c8627aa58bc03917b509de1ff8276961b11741cb8f0114812c0e2fe8ea287f70fec03283151f612aa601f83370e1a01724adc1131a7d0c4e2378312926f0c5419e879c926717fc74f45bf81f6393a23dc16508f612c221dc389077a10ec67d425184ce163c33785be82ef086c7938176843b094410e46818b4a11d43404181811e3914032856b0aee24847128933013603341258181027a0554015859b0ddd24ce04789211d4a1ae41dc83a91ef915ae2af856a8aef15dc2b383b8926303ec554492992b625643218950851f24a4147893712620a1c499493785320a3449b447d89e211f257ec3710bfa3a7a570c0fb00d12b7e2c885be957f3cac6164ab79ab636f43e9c751000a34e47a7440786fe01640338f610e4a1c8c20382bb126a2aaa203cd991c06016410b87d3080e141e701837f1c5a001c72a440786fe016455b81b109d638b40368507000e101a3e9c37f00b20aee7018e2d000e37ba02cc7d300b20aec7558a7285771f4c02c8adf035a0aec55f4adf8fa62b7c5328a530422085c04e80c51b612b7e1088217005a34c452947d380b21f4c10a82110372055a56ec1ad1b591f4e02c847f15ba00c43e942bb8426084417f81bd05752b76755821114d6291c01781b906fe378c1cc816f0e4a2c340ac4ad9837206242488158959f00bc6f14a978e763cc2532c211042e34c202cc211042e01646988a6480b32bf40238acf00b22a5a56bc21304220bfc0da82ba959f021c57e837f006a2b3c380870b1a92345c349872700f63dcc1cb8105018a11540974acf95fa24fc1d88f6e920f00b46d648cd920e12f446647898e4a1c8c7018d170f112b1e1bc8f0e94bb00c47aa806a868f0d1c39945758aea159c10a8211036e297424b815694bb06dc52e4aa7836200b46d54a6d836e2702535c1b9138129760c48d58949b0f641cb49c1830e35624c9c379072e3bd4391494f9b32356a49ac3f51b411abe3578a4c8eab06b43aa492386e238fc301851e91eb06d43048dce801b00347ae48bb85463f3a13bc08f04ee03d23bcc22719be1c340ab44939cd210a2112c22509260562247c3af035a2da2244c48f091112ce2598e0508f11dd60da8189044e028c0128cde8ec700b411380371c1e01240b780c506ed0ebe0c483ae860306d418045cf86e2173a0c5c18b0ab91c5e2fe851e8de71c5c2ae46a19a6e396c6d1443f9ab206e47d643838706186c22f83bd087d062e388818a8c2b281c3b189fc809f013c759461394da29ac12545658aca35ca303c30908e204d2300c0310e0608da2e7c60918f517062fb86068a8b15a46b1451d844e0aea285c3b50122027a037c22700dd13565098a0f097a) (q (ReplayFast.packedGroup 6 0x26bc0fc86451359068e02c8b0a809f084c02781a314da29f20d1c04f042615140e584ed14d6061c4e08b1d1f7a06d423f80e70a0a1d4469c81a3034a0014138871b156624d458942138a8a013c2128a7d14be00b42f28213047a08ec0ea81cb088e234a2f2c38b03722c74274877a8bbf2e84523404f8a8a01642ef847f009d177e7de81eb1dd915161098b25084a101c54e44a78976287a117c6f9045d084e1098451976a06dc223c1f71ab110960438bb4872b344c7b842138426153458e8553072a2c742038b2914be13ac0168dcd084a370a109c54d0aa6084c58e839594fa0dfc1ca42138aa208cc2b385530b7a101c1098b18886f11fc7de44258d3a178c22880e70a0a06d423f8eec84272ca458e85710ace084c10889c1036a07bc30680e70bc616cc4e489d7050a27d21cac4eb154611a41ca872515ae36647a88a6e8813111c17380bf0c6a15bc1e743f185a202ac3704329806a0dfc347870f0e4a395c5268328855f0abc0d0436b85b618d215cc02f04e70dfc533417d82fa2cfa028c22700a1098e167827283cb10dc16a861e82cf1f3c3e8802a829f1d04505414996ba2d2c07c8b6c828b0d4c1ab844e82370d2400a846101cd03960d68d1a8153010c1c78fdc80a301441848c6b02360394054411b824a014404d88c081cb0f740948051024a2312054c1251191014602888cb015101460a480a90136098c07285570ab6014404b812905f20344212833f0b3218342c0854480a3098c56380e503f2046c0a280a9099e062402882f9167e09820a2c5df1f1607940a2893115a1051607f80f9157103960c48ac704c60514248814f02ce046c7c581250bbe0794124806701c9092656080ff15ed079612482451512184c07e8a7082cf06240a2859d029e04a42b4849101361094184860c829f06240a28147024a01440a480a903fe0b642f680d1067d0516028821115c6051426f815318d604f417d414580a2051409281fe80a302a404d81ed03d207bc09482f9029e177c0288425119603447c28ae3057101460a78ac700a202a40f782f902360c247c581e901a231ac0b3836b03ca03f454482b9180d07961318bc303ca184a1b5c0a900a229c45ea82b984c2079626f84a7067d059e563811b1f1603440d580c502ce03fc07d8daf16ad059e563811b1f1603440d580c502ce03e46d78b5c82cf36bc5b641498252059c1b5835b0136108c184814903720ae20a4c06500c60dac1ad809b08460c240b381490042005c02880c5081203440f283f11746301c4af8cf483cb0be40f781d70152034419f814f1be631c20b3c36b06b6018c0288ac70136059c21481e5025210245e8803318a9059e04d80a906da0dac1ad812908460c243088705119502a6054816703f221920b3c79b01532b1c0b385e503f20bac45f80a9052623922f2c16702520c241a481f901ce11a447944e3871613a45b942af86b20aba1f8c0e719ae03f4620416784220be409283f10b5e1e8405a8261027a3eac0b381ff037217921f8c125061231ac27185df0252034408d82f9012e0144563809b042217940dc87a3084a12842f983f112c6271454a8adb035a266a3d1c1b909c63e2c2ef87a3027a3b0c0bd81531d7e059c0ff47a38f46098459e8b2f15762a5407d89288bcb0c240928c6b158e046c7c580d100a2031427185df0bca26140198daf1701179648c8bc289c7062427284e3029e05140ff440d89221392198c3311bfe2b4a198c5e50bc632aa028c4b70b26049402842ab92b2255c4934051919e01420f2c7c5102a20ec14987e080a304a456381e5081a07bc028896701360cc430b881911ae18ec33482aa90330be404d84b70252233423b85ad0b3a051c20681ef00a22b1c40c4331825223342ce8147158e079420681ef00a2259c25b809b11b616b423b88e10662206618488190bda12cc2a68496903312dc1ad836b084616cc6b583490f8a21b2198c24105b6206419848e18b5a05ac17c826091b723f432f88d791b6238446b8925097a250a470c9cf097a25a246dc965097a267a46bc29316e12336563840d03de01444b388f70136054c09e87a3120a04a447f88e70c8623341ee894c919b07bc18483490526235a3d1c5ab05b60982206c1e512ce07fc47b814f12050cc604b8ff31f560c5425841e580a2259c0f288cd028b0b642d6816904c1014602881e51211014656388eb00a2236c0cc88e080a3259c47b8145029e07bc3d1889d1ebe18c42068fab00a20cc40224967829a07cc0fa890311ef098c10888f703ea061c17c8d090e8212dc1a247418e82283a4a3c1af179523de17c894708fe23dc0f789671be212dc0688153027a09842d785ad06722cd24b3c1ef1be20be425b835d01a23eac1a2813d04c216b44b848f788fe23da4a3c47f0042054c0f788f79ebe233e25b88cb81a20d12206c165081918c64bf8983146917b61318211062a1ba47d5440d82d63eaa169c5e70c610aae2f688f7097a251c4d78a1b13f228144d18a19081a0b4c2958583055517b646788cb12ce25bc492897912f625944b682d30a56102c2bd82ab855617b24bac9750976283a563c11b05ae0ffc7298d5087ff0d7c1b283fe947b04247844a3381a20ff24f9c1cb135d26661f48dfb1db5013e0278f3087ff0d5c1ff48439a2e1b8c03d83e51eb51ce601c8f2c817b) (ReplayFast.packedGroup 6 0x8c1ae8e010b9a35b22efc8f7010e0d9c1ae85df15f2203c58288a58a9a2882407c31515d216ac2d485ad09362294454864505fe213a3ffc915114d1a7618a8bdb0d3a2f9a3fac813101e12f43fa469d962e3a622efc1bd06ce0d5447b85df009e1a74292802903ea337a3fbc7f70c961ffa48ac8a50c96213a0fac087062a061c07581f50682244e422886b0c9621ba2efc1d50bbd24460168dcd1c062cea482c8af115a192c4294903911e22bc32488ac91ff22cc32088ae91fb0d9401388fd1d5e315407d8c2091fb0d9401380ff01f23abc61948f786ce0d5438248eb90d610d61eb885c869b1ed41f1886a852b00cc65d428b852a0a1c1458816852b201c14a8856810f0d343ce8315010e300c5fb8039176210d238ec15d07e21b140ba44358e3a0d343ce808701122d54017831506aa300c5fb8435063e23ac60c8c1f0aa20d741b3898691d711fc01c84831e5a30747328c1e869b1c743ce83150112075409b8033096e0d041a6837f11d62c3c5c98cb70372202c73681ad19a60d242a685de91d70d3418a879d01121c7401984b7068204dc01c8f2d0a622edc2a68866869b0c543ce80890e3a00cc25b8341026e00c41b3835d19922e7c0dc88eb143e0d343fc868d19da07dc43e48eb896e00c4014816f1646054c3b2847f10d60c7c25e8b2685ef263c17b84bb14190a961528f448e3b329418a8c990f3a02245c3808717d22c24583836706aa1c7465f8705037232ec1a0880b1e5e3304449869d15991c76652879d010e2fa40448b87062a3e6464c45df86ce0d540de871c886b0c545fb836506ba10d42ef8c148f3b23ac18a833f0f3923ae49b801d01a2063a473c3150679238642e87a10f69237643b887b11b70c5c18a83e307ae1edc7bc887291af0c5c01380d11ded234e3e68831052e215a467c46d1c4d1d0610b8eb487f702947f5809c86ef089c0e08376865b12445f1848d092a11fc5fe832d180e0ecc18d8d490e4e3eda196ca95152238345818c19065a2a5418f831b005e0ec45a780d10e81085e10b80951389024e087809287930f241fd83ca919b05a46a2853c919316b42d484d4918b26a44d58643134923060dc8496904725d45054721861a1c82410c5cd0b1a1954306457f8c7a171c508429b9046192c410422f943608bc4df8a071182281c1ee809b13f508be50d8a0713c2193c14d857f04b2086c36d822e91830f8c48a429b853625220bcc15f02f122ae6d4806c90db1adc7bf46338dd20ce22c4c0dd0c6505de2c48176907716940b083f08197032c0284819899e0cf20b4c53d02d2150a38bc9dd142a0a2c4e845bb88f612c418c802a88ef0b240ae82551d71106e27785490a790fce1da83b71bcd0c0e2aa8716826b04d45ad42af8bfe089c0e08302834318240d08575055d0d463008e3286970ec41138fcb0d8504d609a8b5d06fe3ecc5ac4135907620645288a4f06e20d2c5b3847106122c0c5d9855914ae24442fe835f06d20fbc1f98e0d08ee347c1a8854103b204d21a5cb610c7616cc1a583b11f422d641a28a1300620c742a68d491fda2d921a5c46906e20d2c5af8f650e4a1ca4381871f08362d6401881b9046d106e5b085b30c760dc42ed86030ca216ec30d8b650a9a13bc5098a2711560d0c20d8e429077111c5ac481996c6019c5ac439b86f60e6a40aca271452192c4f347e1929e1c92244cb030aaa12221a8c4710cee347c1a844898912295a3e5c5af0b5a0cca3e2c06715a51e8e5178a310c9627b23bdc54d1e6d1436286851706dd1d067dd8e0d06e2142c74884288e3b1a74291471b805e081a367c34110cd1b0e0e08f8e8d53165c1dc469d8bea1814377466f82c214ac24e4633859e364c08686c30dd9187e0ae8174870f0f9c1c38f1a88231c1c6a486d50e4e3e8c208461387ce1a0a297c37f0d9e3d4c0008c6e872b13a41bf81b103961a140028001072a3b8219dc4bb1a21084e73686a90ec213b40e5838b042614ba02fc03f0676017a2f6c3f5011e3aba2f2c5c904c5177e3808d4908721c9c22a87588b0b02442c245d587820ce22c2c227076a028a2bac3691d623b22255c02f0f96287a021c04309560cda1b9c46306e515c627581af1bf1159e186871c89ff0fa407d8463061e0e5c3928e030e621b9c03684ff1db5151601880fb07d21cca253c3910a963772228c20905963494203443f8caa3cd221bc2670b791096133866f15bd101e2c28a08880716445bb40c18182244a189c5d51ae2148a0eac1d5047b2bb4212840714e508ee20f83b883ab075402c8a65163a297c11e8a7d088e06e411d423d83aa3aac58e423b805e10fc776816f0805075627d857503aa019c53e41d5861a2994027823d047608cc11f806708a2109454e8a4709d62b5c53784a7126a184c0ea85db0bc62a8c1848313151600d449541d580ce299452384eb15ae00bc0ea8d8b1522062421b44a780ce13ac5328a47005e2b5c0ea8d8b152206245378a850bce10de21b850888a3019c53284250bbd111e25b8032842b118c39a41d58362129a027c04f0356085410881d5031205420eac1d5163a2b5c0278451088e129e0d78a6e888f06c402741d5809e06ac4e085710ace08ec11984fb0a9a156402c86330b7a2ca41a281d4842700bc73686a30d4a1c0c34884a7063d0756592823d047607540e588dd1362))))) (q (q (q (ReplayFast.packedGroup 6 0x3162292c319062e17044ef85ad15f2228425c88a889371bbc3fb42b5810e177c0398325056a0c2c11387f68617009c30642b58046009c306861083df01cc0118087004e0c2c19282b503de177a15ac08700e60c2c1928023004e215442c863d10ae07be2e982b503dd0c9624d8dfc861701cc0438319062e357c1858325097a21542928856864b008c01382b50f610c2e3ea8d0681c301cc04386a90f26215442b863d0c92216442587d51a0e08640398793010e1aa442b88550c92212c31e88590faa008c48281710bc217742f1831510621adc3f38527081214cc424884f0fae0c2c18a8c2118a2039c07083251f5d1f5e03986a91b491ade41880dd0d6e098a3c9c0870d5212f42ef87d51a0e1f5c3548073057e1e4a3ebc0870d5212f42ef87d50456089c3c9c219010e1aa425e85df0faa01cc482827d0aa224b213ec27d0c9620e43c987ee84fb20f43c987f084570c6418b827d0456357a3eac365004e03d404280f08bbf177c325864511711aa6354864f8c9e1bbe01182b5043201cc04386ef044e1842377c2110b320a6c01386ef10b2190c425841f013e212c3e3c1270f311bbe10885990536009c1b280f50c8a126c420841f013e089c3c9811d0fe5193e0398087004e0c54051809d0b2e02dc3fb841f0f8e193c24d888f0b56173402786ee8f8f21241eb884a8f5f165c18b83b88f270a2440346a980e6021c01388550d9e1aa4306c41f0146021c10c807310aa1b3c20f8023056a009c3c9809e856b16642e982b50c191e4e3678365004e03d441c8289044e308406e8775823a1fba354c3170d52008c3ba86108d9f009c24d88910b561734367804f0dde165c6bd479186322b12266c3190b1e133424b4157805223f40ab46cf8c9e22b224dc49b112e1914448449b8c9e191c45b4331862a135c19e4279862e0c5424d421984f21f7c10c8c6b0f8d08660138219013a09e43ef80291a7a2ddc2c78f8d0fb909e613c80730f9a008c043864b0c9e19143f187d90fca3cf42cb87d507c21ebc19887d884f301cc3e6808700ee09e43ef864f0fb2107c3ea83e10f5e0cc6093878c84f301cc3e680770046021c18c83170b5209e43ec86470fba1f9402785c1104109e603987cd00ee0c843d7841f0faa0d941aa8317062a31cc11c83cb07aa1f5a03bc08706ca0d5401387e30852192c3ef807588062c82039c0770fba09e40138365024603c417f833104fa0d540958073025201d425b80230d9e05cc3c987970f2a1e3c3c581e9041603743c88aad0e3b096c38e46cf84f20bfc1aa812b00e6008c0eb86ce866309e409482ff00ee008c18b831506621844236841f078e21e43de842587aa220a198c27905fe01dc011808706620d541b28429084a22b4459863d115d0cc619888ae84f301dc3d382ff00ee008c0438365004e047c0928e53013a3a941088279111e1f7441b87ed01ba30dc5578c210dde178c45785cd18d622cc32188ac84cf00a41338db883df276c05141ed85b2363203bc1ef00ea07b426b802300ee0bfc0b9880a83db0bfc0f647b18b2e028a0f6c1ef00ee008c0b988130f26049409587b107c6203203bc35500ed01d617f8074810b111441f407583da0d5404281ef00ea008c367c1730f2512b618c8315095907b63d3808583da07e417f8023062a20440b980850d9d05ce0b981b1128d205e40b881b112e18f444a481b8c86192445c4817916a22dc31f88908a6b0c6418a8535146d203e07382711861201e06e8c209007200c45c86471129200e3268641112d12f625e88b50c9e2252400c02701411fde18b86a9004e028a3fac3d3110108ee2cb823a8bbf22dc32088b48b3b021c25e864b0c8224b445b4527810e215c42a863d0c922164496884a8a2b03ac28a45258c92212a25ec64b0c9a2242256c5330959126e22083c6880f12ec3fe429b8b561734377428b90aa12e442641f5849a101a0f5c31500aa0d020edc29b1035008e47b802303d6143c0fa8525004607ac2878513062a23dc18c880f095a177c043851503b61a7424d8c59051612f429388070c96205a293c319062e167441e88570532191441785271171167618c8317054e0a8431e882710622164293c59d1abd12f6293881289371fd424d84bd0a4d1a763fb88008a4f22d4150885483b7144c18a8319095a07e46a781db0fea126c0d6869c89370c54628849b18b9076e0ed8c588a4b0c5447b8319101e12b429245158052149a0f5c023062a23dc18c880f095a177c0f585150a4b0c5419e886283d700a462c81eb0a4a07c40a945259a9e076e5f181ad122a1e4c0ed879483d70d540f581f703c201d45f18915035a200a28ac36706aa14540dc85248a2b23dc011851500520c547c0815306822094453c861097221aa011c1d506ce0d5401181b90a41008e1b38355010e23dc40788a70a4624642ef8317138a008c4604919862a0c642568ae915f23f3458248c191ee021c40788a712320d9c1aa85230be6230248cc0290eca23f607581509183021c47b880f114e20441b383550a46174c18a8319095a177c45688a3116620dc32288530332207c0ee81e30ffa01d425e832d11fa1f72453c315063212b446085190b1e241445381e9103e245445688a3097a1ff248ac1cb1971229e1b383550a46075c482480f91ee153418a833d10cd008e1b383550632) (ReplayFast.packedGroup 6 0x14b2042ca6b1ced01de1ed87bc80eb008c04d80a700ea212c429807704d6211426b87c880ef214c3d9807707be211a03bc085108901d60538023013601d403b885904f221243e3884707aa1eca053c09b014e07a413340a7813631ac0ab409b810e038432480770046029c42c884b013620fc220884907b61f1c3d9409b810e03843248023014e212c04d81210f31026e05380e100461f9c41885c90f9a234c13180dd0dd61bb436e86bd0202103c423811d0f66026c41382531f110476167820b00ee008c42c8087120a047412f40a7810e038432480770052007401380a7120607e43cf40a7810e19240ad8365004e048c095812901e21e3c3d6878b02ee029c3cb417781560b6c3d3820b0b920a5c16782630b121bac216825f0c6e25cc29b87a502c21e520adc7d902561e32070c02310aa021c070815b1205029e16d8d6e80ef008c043861700ee205c053863d10aa056e09587a881c307e43d440a78c2e021c03b802310ae205c09587aa80ef021c03b80a701c201d443c8c6b02ee20bc2c58d0104a212dc0ad886e82ef021c05380e100ea21e42c180771a02094425b886702b713742658087115e168c2e3882b11361ff44518209049e11d40ad87a111060e8434586d90e86086c2f1848682b70ec440040e1915e18fc44740a780ee170c43780770b86029c056c07510b5029e043863f00ee168c18b831510be340426284d910c61fe40af8c6b1052082412780ad10ba0f2c3d08443014e1ed43f4821d05aa3492056c0870c7e217c1ea81290f6901de011885306622112011c0870046185c32085df11fe0cc4437402385d6021c01188b9015a241445a80e1113e01dc25b84b9095a1ffa03bc0231172021c05682eb116a0964070889f1226241418a80770a6e056c0ed874f0d9a0cf426d861f0d3901de01188b9010e02b425e82eb116a0964070889f122609e44438905062a0b8441e83db07a60cfc19e87c110fe011c26384db01361ffc34e8077105d056e48285290a6e14cc0ed87ff02c21272070c08705d602b448980ad010e0bac4828315103102b601180ad10de134c47340ad804602b44574075804e01d2056c023015a135c43740ad80461d9443784dd00520552042c4d71f4101de25d815f050a05da011c0870c9a008c0ad808500ee200c07082e50ac236541184077810a008c0ad807703de07d4198853510e209e417285610b8a175c5bb8d950ff2216c43087b510ba20d4431825502be160c05685a70742082c1638d2883eb07bc0438319062a23fc43c889b04f2340c2c188671106228c26e85a70742101c23a8c6b105608240fa86d90dbe1a2c3a385dd090d07be043858f16ee086447f88790f7a09e421240858046056c043822b049a01dc13e808511fe0cc4438408586ce0d7418a8279010a24b40f785c505160a2426082190a810a2e1ae88e70662132c7ca42898a52219c3fc885b10c2217441a85330b060e84105868110c509f626e887103de15846ca8866849b021c326827c84630934118422b8046056c043864d045609f60708f8704fa08c611888890433086428a427d810e0384126c4d710bd08c623f8029090101de18b859100ee0ee2115c0230456056c04388ff103e1fb413c88830b4e02bc43384dd0ffa31ac12a815d08a220aa115c02302b60cc43e842198a2613320f0c319062a218c26487f882b7021c32587de823b047429985370ffe05840ed411d82b6021c4828319062a12d43ff816102be076c0f0869c8047021c32582eb004e0a8c10c8905097a177c3ea811d013a3a9404f822b10720b1c11887ef05ce11144b9802284630c5c06e886d08020ee208ec087043212f42ef87d50546192c08e87ef04620b2c04d882d049a3e2436d86f905d908c61518027014621ec115840f10720b1c06e886c8433009c10c840318d6028a10cc0271641008e3ff82190b4a021c25e85df05d624141d882a30c96008c18c831708020edc6af883904160b1c13e809b0f7e095c43680dd0fde16741d68537110a076c056816104621af40818199144509f61518027105a02741268f890db235fc2f287748433169404385df097a0bac482864b062e0ee4490859f12ee0b94416888503b608241268f890592058436c86e1015e1fbc0f7c2e71f2501ce1ea885c804701cc01180270146100c04e40e1915e1934447407398d6008e10c80730046021c07081ef056a0a2c192830b120a22d40b8827d0f222274280881303e21ea213ec4bd10720a24013836501ea0c5415f827d18a2110c2228885077a0052185c28b043207bc1928839056a009c1b280f5010e1b3c68687ef01ba2aac14d830b0b321fda192c64f0516021c32582b501c201cc18a8905095a1ffc19284b9113e20644894325851608640f7883d01c2021c25e802706ca03d461a80dd0fe204843d5428b856a08640f780e100e6008c0438319062a215441885a104160c94482885711a605c4256857b0bba178432487ff10961adc3f3852705ce102422285290a6e212431a81db0ac2058424b884d051611d424e8c9319621d2c1df8744864b01cc3278854856b01cc04382b510aa216431e885709361fdc03982b50936215404388590c7a215c19280270cfd126e0438073056a215442c863d0dde215a15ac087043207bc07085df056a191442088b30512013c24d85250b66)) (q (ReplayFast.packedGroup 6 0x40446742ed86f20e6457d872302de345c39681fc85cf1ac45a642e59e96302a16ac39108da008a167c4ef094d0b36304877a85971ac45bf42a3869e0a8a106c20d13850b266f88e18858f1c8c1cd4231890608c20f0c39103c1059e56a8166857f0d5c1a9862f022e114a15acd8707450a8e23183b309f90a261c882888537154c6854297838222c207bc5ab011e03dc3c08d5f19160ea4729428b85ce3bc2144c3f909ee094213ecdd3178d09e61388d6684d716942d3832684cf0e445108d2f04a1098e1ce85e30fc1097e2a681bd0bea3cda00ec01d0a1902e600e80b88183007406040b1803a02c212ec01d1d7d095e00e8f3284a700746824251803a0dba015c01d0055017666f833d00b9093e304823f86a206ac77d423b8a9a06e4018820684731ce40194233837212444ce8acb12c63aba063c1870372124456c8eeb018e1e120bec1870372155c248891f03fe05f4690423187660c6a115c87d08ce1c8c3ac420789de0de43b682070e4611fc735887c843b0dfc066421b87d610ea10ccd17041f1c8c7db420d8efe1c8a08ec4ef0a960472104c109004d03a656480e8802300444a541f58766118c39941ef8aaa39ea0f5c5ad09f107a621189811c6a127c70641e5806e345c6938f711b7630b20f0c6251199059e1ef868d1ee502f605e811c82bf0de410382ad0eda14c455f8afb08ea161c393815f0d221b1c12d8c5e82cb0fbc790416381fe38420abc6c3015a337a03dc03506fe1c8c3938d170d2201f403d8a1f0e3a395a066c3990e4a36642b840c7819a014205fc20d041e19f2056c16309863512043c5fd018e06ac52e407782120e2407d8d1880eb166c6fa40739cba1c8a02ac01d02ca05ac015405389aa33fc7af404f9ebe351426a4029838a27fa011c37908723daa00ec0230f3a02b402a801c804f11644c94023817e009c011815f00a601cc01480771145009e014802710a5008e05f804f004e008c03980530b6e00a403a8086817f00a43fe408780e612dc0278027004618ec17a40778996007203ac319062e0b3416388b31abe20da029c029009e009c01180770ce500a6039802909ae0072014c029009e009c0118471003a0c5446b833e805301d400e80bf00a600a4043820902a9021e02780270046021c2388674810f013c013802306ca0d5432e842680a701cc02984cf0039014e039815700a601de02780270046007433d88ad010e09e403b415780e6013c013802300a619ca05bc9c3131a1c8a013c04f02ce00740ab8027016e0d941aa84270411076e5f986b11821069e39d8fb6815b02b400e41578f3a009c092809e80eb0c5c18a823b11ba069c44883d11ef22212029c4d30039013e00e802700a6021c03a85a9013a013c2f88c6a80eb055c00e808700ea07d2029c01d0f3a0c54029815700ea079205fc0bf0f39055e013801d010e086c04f40bf89b607aa05bc087013901d600e831500ea086411f82331b12021c7928577083e07a2056c315067d021e3ce831500a501d600e879d062a01d4029c053067d01d62d585cd009e2002039c8e70039013e18c8317049d0076433804f00ea01cc00e80870cb60874011408780e6021c42f401d908a217c438801d010f21ac1a6885f062a0f7442d80b708690076323808700520074013866110de094c32380870cc221bc05687870d121e0c39e85c71a1e216c178825504ae1fe43da84d91dbd02b63ab8157085a10cc3f481ef10b901d6039879d00ea02b40928867009e08c414d40ad80ea01cc42f887110ce19a404386431f0a21aa03ac86f00ea02b432f8866815b21bc03a807310be02fc475866d10cd01ce43380730ff2078412e886b047218ec33886670cba211443788710b8e08ac26880ad03b6094440e423980e61fe412e886b009e021c03a886f02ce211432288710536165c11c425d8cd63e1a056c0750c7615ec18c83170f061cf4056885b0b360ee4183840109f617a2128c1df0f3908ae12c80750c7616c43ce8861114e08ac3b887490cde077c40e416782561e72039c07310d60974014801d004e094412f886f00ea19c432e884510e2059c16685c700ea18ec2bd831905460bbc37d86f90ee61cf42da857f0bd612dc42d84fb060d097e3ce804f0cce1654043829b10e21914095884484a301cc435886104a2097c10d886e84bf0974014801d004e01d431d86710cba1fec42288710eee0b3434482ef04a70a8c0b3425180e621ac11cc85b015b0f4c1f088e080e70c5c18a866b015a01d443783211a561ed411c83cb00e5093e10885990af109362e6858d1cdd079605f87af03c908ee0d388dd0f420f743fa42318b2e16340d3422b8afa12e42da421d8b1a0a6a10dc317047508662cb829a84130c5c2cf83b880ef01dc44141a791ba069c1f083df1121069e3dd81a70f7d079610487b903ca1eda104c20903ca0f6443b420991020f7c43941f5817e07a60fa81e911020f8c44241f58f761efc1eb87b8817f0d9418b835d062a0f1c1e580bf089d07be18b8315017e0f3a0f4c3db07b222420f2c3d507a21eea0edc52b0c39008e011807510ad0406532810081c308fc07041a787ba236a0bbc2a11369056e018831e82af18fc0f24043871e010a03ac5db00e904a60168b3a823b0e143f54101811218e2070c239034d03761ac8ae6814f0dc45d9409b926a) (q (ReplayFast.packedGroup 6 0x34741c8819b1f2e2dfa0e4c0fb16b23c6416540f19a4e10ac24c8d171dce041468e81c509de153443e853f06be39ac03c85ab01e106ce7c88762831718141fd41618ede008a014c0230052019c04480d102c2181c358818b16120bbc65a418b804600a40c5837904c5062e0b080d1089200646cd80230052019c56086b105de00520b0c0230052019c0b0844917b2034400c8d9b0366072402c8ea5030e022470d803b007a2994124818b0772391c07c83a917a630ca0d9ca65030e06ac0d98df11582133c461418b81a2112400c8d9b004600a4033837918aa1ac427f818a834f11c40b2400580460de43428d1d000a245a0d0c0d1201d059e0da8b2a80bb06c475b40598d62067a014c02900b2008c09b8b010d620bbc659402980b2008c09b8cab034e00a202cc05906461a9c4f84059805214a419381b90052008c0d0805d00b21ce465480ff18b10166014802300b231640b38f9a80bb061c191808900b9068611c802282e33794011405980463cb479880011dfd00a602c8023005204dc183818700b22c040b88089089238ac00c803d0076391a014c18706460824014820b030e008c0b08557075e08cc6154161830e0c8c030402980460c8c1058029054a2c140d0816118b9068635381b9030e1824113805d058a07e40d040298416008c1528cad00520ebc62e820f835a11f2014c20b004606e41528b050051082e0c3832303ca082635380618112034403041c99d6e008a0b0c02306f205820e1c3b50845067e07f80fb0317070c00a4167835a39d20b0c1ad115502f62c28c8b04ee3db2013c4ef0a9614f2011c76d004e02f401181670dea1c8c68b8d271dce33ec08283bb1c3a3f645f040278eda02f40118047004e059c19186f506f20c3c39287231a2e349c68e8ee719f610ac0e28105077612640c583190c5618bc77181611e322efc14080e301be24e41a1855112790586391816707220c3c011803706f2009c6938cfb077613ac42184550856126468b8d1d038a3b9c08283190c2e0aa405782d102c21ca438f87251b3202f429486f51df20434360874d033e17843288f430a05067e78c8bc8831730142758ee31df20f947298bc082cb1d9c1848c8102ca1bfc7df81150b72338457284a5053502f60c58023804e07540b386f506f202f435880230112061c01c819f03920e441f7846d1b960bba0e4cc1509d60e743928f3b1b3207143698fe30029067e04483170aa60c445468e2b03a2345430340238dea02f43588b4d08da1bd40b380bd0d622d341c883ef0045057e218842f062902f635880270dea0de401c815f0112061c05e819f181a13ac1ce87251e7636640e286d31fc62f420cfc3790dea059c013803902be02240c386b1017a067c27d8fb708c61ca4391871f1a2e349c68e8ee719f610ac0e28105015e0eec2d384990da60c6430886170f0207242f088d111da1944329820b0b6611da0e4c02706f203341a4419f980a3cec06681c50da6005205ec16706f2154c18881c51a3a1a9468b87110e4633ec1cb83bb08aa02f437a8fb71809057e358802702ce1bd41bc830f149229145a5832909d60e442318fb70e4a1ca439186e71df21c7c68b8d2705520f945a08d1d1dce33ec5aa8113038e07241dd80af0bc2114c08686170d82194432982590d59009e0cf815f0dea009c1048a9916a21ac41778c108413009c0b383230dea13bc2a683710e0a3994196833d041202140c388c884131bd40b3802706e23994246849503aa292c1948e0d05a9009e0ea86f5004e2a645a88c0901121ac46088209183a119c4c981050f8508260b382a9041d009e0b386f509de15340f28b4b004e08ac5a641e58372153427780850112061c2af856914423c343be860f00f1009e0b3854d09de1bd45a580270412270c0828b410e4621f41af8e52833f1bd40cf833117ca011c0ea816706461bd4277854d03720dc457e87051cca224c5f48341092a12342f9886504ce2f8417a82c6833f059c19186f506f20c3c198804703ca30243588fb718221c9439183911a2e349c78c8d1d1dce33ec2158bc5038a04141dd84991df20c64273819b033e18bc315887d050215441a1899103e223920f2c1670dea0de4277854d03722f7c0f28be106360e44233887d1e0d079637a8a7509de00e44e187231a2e079443e8ee71d060d7c03c8e6b020a2ee4078c5cd042e03c2198c1670dea2f9453a808516890ca637a82e683f7116424241678dea2a5c0fd803906622d4c5f38fd9005e1d64194870302ce24fa198c6f50d62304c55082ee83f707ec37a8a9718360de41878c0b08c60e5c39287231a2e0cc4773434d87d21052198c10509d63b8c77c83e51ca62f1a0fdc6f506f22a5c54d8a9f03f612dc2488331181606e4353830316a6307c5f3802f00f60e72198ca970dea07ec1938b531faa2f9a0fdc6f5154213ec02c8c1703722f9c014853116a500a61918089030e3864717802903f5057e017815e864f02240be432589e23f4a190c0550b750c6e5f0811d17d10c661c8845306d2151a154c55308de0aa218bc6ff02ca04141dd8315963e3b9a177c08905dd0c2e23885ce860f04dc65e42cd86e22da41668b8485530e4415442f5806e1bd468b81e51dce3a0c41f81051e262ee2179c0b7181908ae08e839104562d5206ac0d51c490bc61f482f285df) (ReplayFast.packedGroup 6 0x1020a0c141047e022e0458bfc828f2dbc11040c38782271200dc54d003606040a381b903aa0e3c2778a21029a08ac04682230dd200ac43a80c30612032c6b48921013d030e2a6801b030206e40ea838f09de28840a6822b044607f40e281d104ae030a0c0c1e5071e13bc2a68a21037206040d981d30c5e3bc20c0c1e5071e13bc2a68a2103aa06e40d981d303023bc417c86270f0218b414789c5002a0d240488461013a0d140938a0283670754046809d068a01060218dda8037006c1c784ef0a9a28840ea81b91cca147c1ad8d5500823bac144808d0b0206cc125428983a6045c17441b39bb606ca13bc62508de19e2135c597074d099e5158a270c8a279a020c1b90a9a147c1c7816d049e010212cc0fd1791095e082841c849f15340e98ef10c4e1bf2020c38f03723bac2a68e6506b607942778a2103aa02341248581008108fe493895512b105b67e3823e811b0064012808d016a0544111824b19c205b2124c5810187092c3748a63066a030c1a2423f813a3d040ac80a3030e354c110c3450669006e78c801a82ef08841488177137a0a344e6423b811e082c3a089210145006e0f2801a84730a5460c4233829a147a116c22d0466271c14c89ea84670a9c15089ba845b262c4d3829d132d006e1c784ef0a9a28840ea81b900d6023c00d82e303a6044424a80f71de108ae2a681d30455088617589b9052101061a282208037023c0ea81b90416028c04e83451aa60cd400d8041016a0542115cef105b607f2110c38f09de1534510822103a60a2a110cae5042f1ba46ea420b811e0194116822319122f4c75786e904ba147a08ec3b1023a270a104c7811e7e09ea103c1170c5e1132100cc891d5900260768009010107ee1a28dd483eb3c6409a41c98212116478441bf97fa16cc60141b3822a20120cdc0fd07d20ecc1b9401f871e13bc51080e1022a0f142548539100a114c00f83571896181402e400381fa000a0cbcd450a7d05c617f8619029a05c20c0c1d305f208020b8c1c10bfe0b120b0c2271bb625720abc0d107ea023c6c38bd31bd9000e1f483b308c607d40018412823b1c9439881fa81e300c407240bd81a2290c1fe8111030100de05e81bf12a6214401b40bd800a047454081b903aa153419184ef02ae00dc5fe833d06e2385457e8e651126300c24684950be616cc70680f104ae02f43a08bbc82af001408e8bdd150206e42a684ef09221c14709837110fa2fe43808ef3010a2d2208ec54d09de047470a8037031206e449d8ad9056e07f42488e130c3231ac7f48752823b0474277800501ce06e41918157006e0cf41b88257035a202208ec00501ce055c01b83711cca224c23f85ed000a04740ad8a0d0e0203e46938a41187d055e0dc854d064613bc248870512760624709837103ca0cfc3a9824d09c902f600280bd17f5000e39780030d5d04fe07e8bbc823b001464e8c31017b00e405e40f18c5221a2077c0fb133102fe0e08d9b004a3e3a02ec28904cd00de002805d03ca2e5405f802d19ae06e464d82f701de30f407c803701cd03be002805d03ca2e540788c9a817f01740028eab17f102f652c8e8280bb0c8c05e81e50682153401c84ef000a02fc5bd802d01de371c72b816f018a0ddc0dc805d01cd03be002868f0d1a380c08e8ae1186102fe2a684ef000a02fc018854d000a06f44a280ef01f600dc5ad40ef8a9a25140de84ef011e3c64077811d0e0239340ad840b081e11fc5018a151cd600a43a9411d9a2e21f4773835f1d9d02fe07380ff1e8a283434a847f10fa0d4c73240bd800a0c8c0f283411d562f7400280bd01ce153401c838509de2d2405f8bfb01e22ef407e80e984e2042407440f1837200e404780f1157902fe00280e707223c643a98bbd0f0209c44e840bd8a9a13bc0028eab037a2d24017806f0e02345c43e80f11dce0e445de810917f5022e0198c9e80bb06b44d0405988f6055a01bc7630d261c2c03740298cae3cd2011c2411a8a1caa002c00506f217ec1cc80231b9a393c016803706f20c3c39287230e4e345c69380bf0d223474773826b1e9a371c024815d01560b4412d819b032e1b9c33e83a501be022a002c02900ba00145c1805916d202f43b6406d8312154417f822880b301740148005170613ac01181b1036a01641bc876d0e4a366403682270a0a04fc7f2400580ba0164014802306460dc408e8b6902c22e1439c8b810e0a139c0e581ad000905860dc837109de153438281ad0682268208ec1b9050623d41668739170102f602e80590052008c39287231c06345c51f8ee71ec62d62036ca5514a60aec05e8b5880bb008c09b8023054a0164014824f047e00cc39c805d16ea03e42f6813480bb08ec01140598046017402c8fdb00da3e64655406d80b201747ed8af515e6008c1bc806d195a1ce47828ca9122208844ce8d170e4606b473e8c550bfe32ba036c05d00b23f6c2a68023037200b477e81ad18aa0bfc176405980b206d4011805d06f206ca02cc02300ba05847ea805880bb00e4014802300ba2df40188137006606e47968ba70a9a081a02ec02902e201b45c1802902e2008c0e4805c80db00a40b88023039204745c287391f362e04701848f00d90476014817106f213bc2a68209072e270c2338b7f023a2e1a104c02902e2008c0e487250e46380c68b887d00da)))) (q (q (ReplayFast.packedGroup 6 0x399427d8037002e068c03a80590be600841b584ef0a1e23341b18e9b00c6018427d81a3068205b4464804f09aa2714048805480b307942a6805909f600dc00b81a300ea008474d834102da01747af809783e623e202ec4ef091a125428b886500b902162b68d6880b307940dc854d004213ec01b8017034601d4277834102da0164735808503da077453040598a9a008427d8037002e068c03a81971e6a0164031c0ad03ba14fa02cc01709de153427d8037034601d401081971e6a23341b1849502da0d040dc8e9b009e135417f8247027a05ac0e883210c1e054419780970ade0262010ceab0042018c0108037002e15340dc8059030e3e040ac847b0eca18c40b64059802e0d040dc854d004213ec01b81a300ea05b40428825029e355c2b1856d00b2183a042c1590eca3d7a031c3711cc9008e50289d90c8a08ba010c4fb006e005c0d1807509de123424a850f0a2e008c02e8021030e0d04432402189f600dc00b81a300ea1464277850f0a2e123424a802300ba00840a88765072228840318045802e00dc0fe808503a20d04075402389f600dc00b81a300ea143c28c8023030e07f40e8833d0a1e061c75480f6804704940bd8017015a13ec01b81a300ea0d0428784ef02d2090c122802303a601141b1853f04a6173404889c482d3005c056850f1e6a14fc0a5c1df11f1049601b80171d560d0427d81a300ea143c28c814a8173082c12c4075802e13bc0b8839100ea152c31288cd042d027e5e68c2301f6318a03ac893042e005c10285ab010a224c03a8375002e0d0c05c8d0102e20e4401b854d02da05a47af4075802e05c41c880b90a2205a4102862b0b56146c246837506ae0d0c01b80f703a20cbc0ff811f024a112c03a80bb013d05a627781b903ba05ec612851e817305c41c8801709de02e42a586250cee19cc46681690a7a11ac2c984b10ac615cc48e891b1ee902e62a680b880c713bc031837500b9052e0fe81d101ef34ec075c04f02d902e605c8171072213bc51080848173005c1a1854d042205c41c884ef1442081c00b848d092a052c0a180eb029a02b446680231e6e1504315835b016a077c05c821f01ee07ea10fc78102ee095a103c207042f1534108c1b90a3d081e2a681b91a763cdc1ba8017006e05b40fe81d1009d065e12082db05b2065a0b8c1b902e106065f78beb17da08345dd41718302152c2778079144202140b841fb850236920b8c0170302152c28f8e9f040a05c43c0803706ea0c241a0847f15fa07ea0b8c037002e06042a58e9f06ea05b4184834102e23a3c11481d10b26013a102c4ef06a61444466420188e6088a0fdc717019d070615e8177019d0606277854d037201e45108085030106ce6668bf7193201ac66841818372153403c801709de147c46680230c6a15bc4498371068211cc69d892108ca0f1c4fb8a0507a627f20b6cbf10066324a067c0e7179a318c00a8c5100d700c45344017802e033c035821115b101ae1c784a3083617342a484ef0e562884248806b02da0384312818309be31ac2c68ebb0baa15e20b6c549071e13bc251872b083628842488e1f00d63cd4014843f0cb23fa40c0818d03060f0c31940cf933a005a054c0a904d21602028c12b084d005e1c78017007e08b40424017802e01441a2837100d60e3c277854d112607544328e0080a30e3c27788a4802f079400b401f93a606644d9401d819e01444f28d1480371d946a18158802f007400d806b071e13bc2a681d51442007c12f8e65138a12541e0805d002e088200fc01d03aa0e3c277854d1442006c0e0806b003e147c37886050bea15e41e082bf068a085a00fc35b003a05b400d851703aa15340e08345003e0cbc0a68e8e803f0bfc1c784ef0a9a28840e081d30366049c162801f043e33820d9c20505fa050c0d9416d803600741c784ef0a9a28840ea806b02da097c73289c5092a0f0402e801703f505b600d801d03aa0d5c1c784ef0a9a28840e0806b02da147c37886050bea15e41e080a90896081c724416d8a2e3b5200ec201003607040b6893300d60e3c277854d04be399444981d514420dac24a82b70af2150c0f1801c840301ac1c784ef0a9a28840ea816d1cca125410088930036097c0e089330512150c0e982810a390a260e08f35107e35f411542858eca36440ac425d8b2619ca0d9c38f03a6338437480c1066905b62a681b30036089c0e0838f0a2e05b20d9c38f09de288400d81c1044e0b1416182d70365006e755801a8417082c4ee4259932a26241428990803b0244051834507521e6c00e420180ca080212bc3491216242432588f08447119411142338f023cfc6a8409981321d6a111c233044506460c88154804b00942e5423f80ca023c2c083a284671e8c58d8a2d0c8227a2116c5af1c95088e116834881e3311c65280f11805082e14c8287136d060633d86210bf104fe09f80e6828f0d240a0c14104b230320a0c0ff01f2313200dc38f0a9a06e40c0801b0456093c119408d868a135200dc1d5071e13bc2a68a210302088c3748041037202340f2801b01ce01ac105809f028e04fc0a087db04b905060ea838f09de153451082230dd206e40468e6506b60504015413f8ed604fc5fc41818036039c1c7854d037206040e982f91de21e04147418183ca06e41c784ef0a9a28840d940419196) (q (ReplayFast.packedGroup 6 0x35c403c806185f202240c380610dca07fa03cc34511f2284c50b812b0c86280a026c04d004101661a2814e80ab278c04f8153068a398c02c40518c1217cc6aa871907ea09143a0404d802e06e44f180751ae20d144ee8a130c8a285a00fc04d003e008402a805100f100760448187003a0b2203cc0551d360acc0dc8017047201ac0ee81f311be23640cc88e880d711e431840518372005c6b6856900a2018617c83050112026202ac3490372005c4f1807500f208e4028896300c202140b7808b1e621c943918e0300d63b1c0a0805d1c9e0152042c159010a027a030cd550e320b7c729405585e63052028c079069211fc6b680510ba617447638f3102820184391805d073e00bc035404d803e06e417f89e30042005c03c8055052e05bc0458f310e461c9c0358691009a031405f408b983e33045db80311bc501562fa805480f333b467380791949015623f81b905fe278c0288f310e461c9c348806b044e14740468c8300a901ae5d48b87131a2eba02ac1fd02a20b743894051983e33f467b806b1981007e00b80211ae2027400f8473037239ac74d82f9060a0bfc00b8055111607cc08f8159159635a40a98569049228e4045401f8042027474d82ff056606e400b8d7108fe35b42e8801f00a2048c09580f3027e231a028c055023e03cc09f8928803f3a6c1598d7108e6231402a808903c6014400f409f83fa12bc318409d8042005c6b881b900ea015a046c2270a3a0274052819d05020eac12289c480a3119c67780d30e36014203ac825027235d202bc46508e6099a028c46708c2329a010c99d00ae036c03a805706e206e4625805100423ee203cc213173d008602b8371037201d462580510a3e123403c82f9060a21d400b8021068a007617c803f1c7608b400e40218f961ba40108337095e07fa03ac05706e23b5400b81b913c60c4c2918075068202341a4871709e609ec16f8dd304fd023600d89ee80eb015c1b881b90a3e005c1898c4b00f2278c00d89ef068a01d40fe804f047101d63868333143a124a02bceab002e01d431b80570372147c24a8e05086e022c0464099830e024e00e8784811b005c0dc851f1c0a11fc0468093199233b47da8ce6812700140d9408d88e60152045c1f301120d0426a805880eb3aac0dc80571daa147c4f183410036005c702847f00b213540a682011ce207040bb800501cd01660b680050115015e75581b900b200fc00b80790a3e12540448aa90d2e1c340a6805700e901660dc807900b20d143e540598a3e123403c8059002e023443a82f90041023628f848d00f2005c02c830505f21ba41a28337066a12bc13481ff05f20c1443a8079023e092202cced500b216a42d589ef154a2ccc5968b3706920dfc07f84591b3a00c45844075867209a41d380a080c70ffc6a8806504a101660dc851f092a123403c8ed5002e21d44f1805902de36440a6802100c627bc7388177023611cc40a40638a3e11fc6258017069205dc14f82df1ca6018c02e8a0d09562d52031c0f1039633b2030c0d300ba00bc5068b31183d017665a8caf041a30ea02cc9e30a3e1254246801703fa3dec2578059046a16f44f7808d0471016600b851f091a07f42578f7b092a312c76a805913de123411d8147055608e202cc53b0b7900860a181850ebe02d40608632802f0084277801706e21c1202ac9011212190c486405384fe08ca027c4b700a5006e69d801a808b0e340704037891a0c92013c463068d005e01380210922152427d8037002e068c0dc899d15b20624709896320160adc1278ae3167e0984027860f008a376c08a85cd08a609ac745404f804212442a4818915c606e44ce8e1309f600dc00b81a30cb2199477884e503c6031c19f40458042009c4ce8ad9056e07940224027804e00840dc854913c500a66358d2b031a0562013c0210922254c2a484b709f600dc00b81a309de06e4382899d15b20624709896306e207f4571822b03a20cfc2068c6b04ca17fc12587190126009c08a8768804f0154013804f191a0dfc0144045804206240dc84911c2608ac4ce8719006e005c25b895309de1c141b88055159615244b180f5008a009e04f80ff004d0156647803317d9011602a8beb198a3324646804501cd01561bf8029009f00cc0c04045835a116a014cc2f18a22de4648803501d1009e07e8bba80433aac01083090042152c27781b9008a39ac732835b006e005c01382cf0c4a14f423d8f81068205b40a58054804f00842a581b9008a39ac27d8037002e068c03a85ff0bfa176c01481871f0211ec013824d0c62013c63240298042152c27781b9008a39ac51084fb006e005c0d180751cca0d6c1a0816d00aa01640a788f908f6077c2a18627005202d405880c1121d016627784fb006e005c0d18075004217fc2a585ef041206e42fe86630caa3bc40ef88d511ca23bc4798287002a039c22c8c6280ab2b2c6f8832110450116010854b002e13bc0f081b90042152c4f18044809f331c6678c9317e2332c1f3803108b203fc39a404589f600dc00b81a300ea11fc0dc80210bfe17f42a58045029a02b48038719051e033a022c037002e05b41a0847f037213ec0d18075004217fc2fe854b03fa23240e980cf008a1c642c980b880433aac02c83710042399427d8037002e068c03a850f067a0172010c05906e2) (ReplayFast.packedGroup 6 0x11542ed88e31e3a1c9439487230e061c7c68b831d011a0f84328409787e6108a045c55108e20c24640896b071e01fc0e28dc91c42153c1b6836907e607a2014cc130052003203dc09d00db30440508f09020a04247bb40558046001c02a837f026e0dc41f7846d01063d6202ac00500da008c00381d500aa022c03d8097002e0d14066409787de11b41c68dcb01160dfc60d8cb70ece37dc08286ff068a30740208f57026207e40974055800a01b4011800703aa025c02a807b97ea005c05f405587de11b41c68dcb06fe01fc00681c5020a112c22783c100f6028c2a880551c41028e1bf8c1b183e12847e2839c80f711b4184855b0dfe188c4b58c1b1aee3a740f7400d86fe3c246da800d1bed01b60038067005e0dfc4b0806d15262a3c03d8398813f31ac012815480db001c017837f12c200d4002809f00ce10b41868399159e0ae43438f3b0e4a1c8c0ae825b038a345c0ba8df70d8a02ac16886bf10760fc40868a77153e0364771838d0aa2128c036805301c6275204fc007013b13a41be8f310e521d847fd87231a2e00bc4b08035159e0ae43438f3b1bee02ac12d81cf039a348a042c2ff036a3b5428e86d30bee3da2011c6f5000e008c00b8137000e02740428fd7000d02767eb837f0046005c003802f150e2a0c6048961013e01ec47140858046005c003802f150e2a0c0428c0906fe258460384a300fe071414d8c0d00f63742015ca390055008e0038097013a3f5c0198907026e06b463c81ab05fe12dc1a282af1daa089c28e8cf7003618141fd82e10b6611a447d81270045027604b8007005e0dfc1724097800e022e1be81cb00ff00d403e8f1f006a00bc6db807d001b0f7c7e186a2800f028c0038b7d1a8e028c006800516f1003605181d5000e2df403f8b45002e2e0c1bf8399013a003203fc07f01162e140e58a5501360d145ac841d019a04245bf408b968a022c5c2407f970a2d1452a808b06e2155c0dc87050922248c1818575170e0fdc026400d86fe025a005c1cb09d20dfc7988f3b0e4a1c8c00586d11a2e00340d480e300fd025e7b080970e49028e37a80a3018e2e6400b802d04e636b46f180c5035606b40b7900f15a5031e00380a3000a2f6c1bf8a7517be075406383450732010c3918d171bee04146e98bb915fe2f8423687671c3a01041e28131060a092a063c00517b629d40638be108ba238c3918d1715fe026c5dc40c78216154400b8be509d600145ed838f006a0dfc53a81d508da05945f48dd108d23cec391888d038a210c71083c101b903060028bef08ba238c3918d171bee2bfc0828dd3177502e605c8bc3147a303a051c0070182031c5d080cf0146036e3048ed48147028c62e40cf86fe2a9c65e40cd88da0fbc1b884a11b6617cc1da81b907de0dc41c68e631b9615d44e282511246054c0fb879a8197161476a8f4909161702063cba1195903065d08be6817f00145f940b988ba303a058c1131e2502b673888990bfe0b02051c02d15b9028622e8c10813f1174678409d8a0e1c9204cc005168d025e15d8134812306f42ff855904ba0b12031c27b0bb2018a046cc1515fe2f22043c1b5201d001e37a800680e733841128578802306bc0084007800e01cc5a28035010e2f9c0e582191ee1021e1bf8bcb002e03345f2407380e62da407f820e80e701cc10c8e6c80e701cc00b8173120d01ce62e80ff1f3a393a003c1d5036a10040398b451daa0bfc2ed851d0ba602445dc8f6907d2025c1bf8035000e005c5f381cb1e723cc2003c37f17ca059c0b78399000e378a039c1b51daa0bfc2ed851d04de02440438b5906fe03ec0468b83002e0abc5c28b8709da01cc09d408d89d606c455b4087811a0df40438f52812f06d404b40878e4a1c8c7018d170b7e021a048c00508023c646458091023a3242046ced5036a0bfc28e85d308023da4046809783120ebc8058b110c1502460328c8b011e1ae413a85810ad6376a046ced50bb6023400b816702de34b2046c02d18720fa407d821481170e545c140879cda2d62042c00517d901e60188adc80130fac084800880eb000c5e2406b81a2369c00c818e80c30ecc178404f8bce0c3c1f48ef90dc61c3c397804e80bf11c4043400180023a0a02ec3810de500ee2388e2700761a5a003c725000e3b8a02cc1c50f11015e5e982b4807b044413a80f2807700f401d82fa80ab13d406e405181a2017a027c34d1da6105a026c63b03aa0072014c105021209f2010caff0e7e10f200eceab0039007e2858091076a032c051401d83720074248818915b22b8c00f89230042032c2854021837212441b88963123e142c1da81270845007e010801d03720624248896315b2005c19384b7005207f400f81c5009a3a1c1a48ec7028203c40278c0d182a2d540e48bc8809f00cc02e404d875e0072014c18920160bfc2b280cb07723a2200fc01d0372124400b80211ae200a402b401d8372008400b801f0c06013402782851cd6014400e823900f201aa028c1b906e214842788e6b0c060a1400b89e3047201543af8058809f008400f804d0c0617cc0dc801700a23a6c0308239068a025c24683710372013c464832f1c1a070c4e240518042007c0288609009a0d240dc801700ea08e4042814d051d02160dc89e3002e07f41a2804e80f307cc73c404d8042013474d81b9002e))) (q (ReplayFast.packedGroup 6 0xc345ff84e91a6e1c043818ecd17f60e340e5838b0d461d740408e23020a185c6eb40058202389a000c00101120014000801702fa061c0094005800a04dc00386f500122b4c0028001001e302405e8074801f00240008a9908920bbc01f81da800b002400080051c823252004c0091c820002004c009001e04dc00480051922005401b800515d200040c3837f011211741ca8c970aa238ac011839700b2041a00ac1b10011003e0008a65001204dc0048037000a0e5464b85510002061c1bf8089001e1df464c826318a1002637a800880170fac0054009801200dc01e801500820004044805b1a961ac45f64041801200dc01e8015006e00f4000808900b6299418686b11eca29e439181571bbe2eea00ac37f0002015400a8041180a066c05e8bc080ab0004044806a808300040448a8d14ca06540208c130087154471580230406074458a80d700323912020c001151a06bc0448a65032a370401d8c14807b00dc0048be100020654358805117b500de00081870112004e1f6800080131bd401b830d000a0004009803d1c620dfc5f68f530a5e1c9408287310e0628cc1518008807b00dc00080890026061c0208449007a00fc0028bf105a608c423183b30821010600280011c822fb201ec001007a15ac70d4037802600dc0008a75007b2994006403797be08745e540138002004c01f838d045a0bba015c7511a720692011c5510046061c5328089060a38bc0eb817f1629008e0c38a650112278c0c9809280270004714800514f20bba007c1951c560c2451d846f190209dc0e885b91629003604482ff1672034408b8e0b00320352004cef91775001e0008187000706d40d04001800606ec0008003001a001c0078009002e06f43048b91073200143928601168d00260028008801f003c5c6800517163ecc5a3400f800a2e2c5a383b308c615140fa400b89d21cdc21e4001800606ec001800d000e0754000800b002e04dc007805f1496026a007c37f1e3201fc015400b80160c3409b8a4b16a62d4421083e51b0e00f411f400b837a002c304830b15620dfc01187250c02003a005c00b16962d4c78c806080173c640de82ff015a0dfc01984b7068a02440698473004623cc392870302b6007400d81f7140a12fc4b74001800e003400180130002005c09b8b4106fe002c01583eb08ba01ea005c1d5000e0034001801300021d9c00b81371496002c1a28043008205840da80b5201d002e0ea8007001a000c00980010ece11b4525840105fe0a0c25b8551094605940228b55030611a44be89e712a22894081825502f21b2c35d4001800204dc02a8b5300162d42000c609156206f4053837f00aa008c39287230e06180468b823700022d32011cf31072e2eb42308bb6802700340038013002e017c00b813716820fa41bf846300f5004e0068007002600dc02f401380060034003805500262d2c1bf8b5307d2008a009c1bd0062004c5d38ae11b0601ba01bc30d026e01545a98fc116a1004e1be803116620ab423f834a80132d1c0338b8e8007003400380030026002437a8037026e003a031c3f51dde2f4c364403786e2005c1fa8eef17a6018c13d83930ad2026a015cb4d00ce2eaa007ca4b01360b9c5a340098006351c009800d000e00245ab801500da0dec1f5801716ea13b439086ab03963a9a004c013001a001c03c8b41169a09c41bd83eb021200245a9801716a206bc27587210d6a1b5c00780ec80130fac1bd84ed03961c8435586b50011009e2ab899d0bfa0072009c00307de11b40138013022602c44ad8d87012a1e040a2844f089a0d841e440278006351c001846d07de0034003806d1686005c1b88b750106365a009c0031a8e001c0138067000600340ea809900ce06bc5a08271002613ac0158d8b0fa634d2009c38d168209c423683ef006e004c5a987670aa235440b28b5508d2274a009c38d09d606bc5a08271039637040d28b551a720c24009855b0ea2354445d89ca806f2d0413883ef006e2d4c3b3855119d500de0d78b4104e237045aa80130ab633aa013c0031a8e000c006800703aa009c09b8b50804f0dc400b846d07de12847588db3076a17cc6aa81b901160d841c68705004e12cc01b8578811706e41b883ef1b9615d43828251068a20243e782931065009e0028a5a80071bd4013800d000e017c03680031e3204dc5a6837f00ff11641f3807b9fce2d42036c7c51685000e003800d004e000c02fcb4b00ce2e92001c1370005009e75580268007000c5a04027800e003401380171e32017c5a58b5300c302dc5a6405f802e0dfc02f8061174e03fc5ba4061806236ac1568de1080a008a02fcf451586380c5d38c851759009e0068007004e015609a8b40804f005c02a805f16a600c4013405f958601845a54055829203ec07e8b42805700cc5a74027804e2e9a011c30d18a63cc2006c00d036e003442880228053137c27284a3067d00360118007001a00cc09b801706fe241c0d58029096e0d1400d8acf0e3605bc25f847f12e22b2c6f88869005500a62ac805e801b01540118007001a005c5d08028801b001c011805500f60dfc017806d12c202e47b1800c80f701541bf8023000e01ec0608023000e0754014808b094615441c7802f00fe00340e281051b9207ac710853f06da0da427b8617107e3c4c1f980970852) (q (ReplayFast.packedGroup 6 0x33ec72b804b05a202bc0e380c91a4500060c4855109d60c3404a8009006a128c002847f1e92137c000809b010624ac03c80450ece02ac04f4005831213ac017831f0e021c2c68b86931cae0314002808700010016251810b0aa213ac01780950012026c285808315fe01e40228767015611b4012808101ba0014710809703b2363c670401383121544275800f005e025400480471c561df404b801308fe000400a80288003025c186807b07663bcc2f387010e0e184c36a80791e32020c000826c802b06242a88e2b002a31ac0c88155027a376a00ac5511c560c2418885b908e207440594013835e13ac04a8009000a142404085e7062201ec0e88ddb0c0d004604584eb001a003c0178035096e34dc38586931a9a06bc04b804b02de059a006c00d00fa04dc02a80d103aa022408c807f032a154434b8e2b003239143c2400d810a022404a80090232002c0ca8042800b06bc2f1850880070044009802d006a00142008003001a3bcc6f4870b01fe1a4c04b80491daa089c062818a801b0044009802d006a0754002800d0716072c02e80551af201dc35186a5007a380c3888065011e01a42ae80ff00c20ac404b401380220014001800d0a52001c0378075061a00c41d9845709da1d541c380b5012d004600880050006003475580790ace003a008c0030a523aac0428007811205f47b34005800e00440028013002a007a009c1d50006001c0dc8011000a003401380a701420d1402c801d0042079c10980130b6627ca010c0070022000c0dc80a703aa003401380a1068a016400288fb0b66084c0094015842600ca008c005000e111c7b34005800a017c037800d00ba000c0e58b6b0d4a1c442ae806100aa06e4053805b08be008404d803c800b004402f823d00090046006805c80071bd40018011061a003400a813700f2001c04583e71de613a43418700802b01f40424011861a0034044813700f2001c04583e708ae0ecc2748683070e1c042f085e70462020404b83010015000e0ea8063001e00e403184e9001e003402e81870022017c00a8003012d005622b83e702c61cbc7cb8e4100c10046006805d000b022402a8157000a390401e845504360182006c6f500220054223800d002a00440ea8037076639343808d27068a013c294803303721acc052802b071a398c3e58ed50ef23e3c2fa80c3066500ae109802a814b003400a8011006e0ecc726870b0d3e025c07f8f44809f005409b8010802b0754008800d009e015403780ad002a017c1d7802d085a067c0524015837212442ab896308da0052056c011001a01bc01680631d0238b2006c6f5001902ae2a881a6800b022400240a19a7a0282022c243008900de0278033026e3c641098031003e00dc0e58ab101ca025a027c04f00de00b478c80b10079013e1a2805f1e3200f401c806306e22ac46d98097013a355407c8938807302ac037400d802207547b380ad088e10041c5852900aa0224718817d00c2018c01c84e91e32003401e80970002013a056c44700aa0bbc02f4011802202b205ac5db1da902b605680068023390400389f103aa0e2c2948009011205f40458f19001a020c008809681633a0457040ad810a003c7798701061a0e2c78c808307d23a12055c02d09c5029674080688147179c077804880b300cc02c40a18eca3e84052407d80fa019c037407f80b2019c03f40078dea01ec6a380068003000409f409d8002203a038c00100e102660008ce8812f00040734095800229f2049c00114f502460008c00811b000453f408b80022ffa042c0011691020e0008bbc81030004601407f8002338a03ec001173501ee0008bf880f300045fd407580022e5a037c00116f501b60008aea80d70004577406380023282030c0011919017e0008c9a80bb000464e405b8002329202cc001193d01560008af080a30004651404d80022e72020c00119b100fe0008cec807b0004618403b8002311201bc00116b500ae0008b88804700045f5401f80022e52009c001173d003e0008bdc801700045fe400980022a02003c001000e00245408b49006a002c0098bfb001e2ffc274801f17ba0c344958bbd0136374c5f5833f079a0ef402e815f13f9007e000845508e204846018dd300422ef2009c001006a29f45408189019600045408a7d07de11b400a8bff1e322ef400980e6802b0dc438285750941004e274838b039606bc1388d6700f9002e0048015000229f4540800f17fe062400580cb0025002e0008bdd061a2fec1c58a810a5211542388c030c36002c5de809b1ba62fac19f83cd125a0ef450040138002003c5ff84e917f62d2401a838b150214a45ee830d0026300c30d845f00162ef404d8beb067e1852009c00101ce0c242ad801300c62ef2007c00114fa2a042ab8489001d005600480011e320fbc53e8a810312007c0428014803f0dc40dc85570922247c758801f1c7d005600080e71e322ef42368b49006a0e2c5ff84e90026300c0e581af04e200ac37b401383120c242ad87090266080c0d58105038a09e4040400f809a300a004c19500a2000404481951c5229f45408beb01a20bbc01d8101025a2fec60181050705001e00080070dea2fe2003cd4700022ff47b38b4917ba0d1400381b9014e06fc00d88fb1426079c4f9400780022a045ff86a117d6026c5de8001006a) (ReplayFast.packedGroup 4 0xc0008007009a014401780051d56024401984b7068a00240208ef31bd21c2c07d80ff0d2600ec04b8ab51cad00260dc84b71d560244053803f003616cc4d180db00e1001e0008007000b1bd400180010132014403380908003005c37a800d000204dc03181b11b5e0314016813700c638b434c8691006a371c34a8d271c0606c4275806d00d600140308129067610aa002c02d026e018c71686990d2200d46e3816f0d361b5434a8d17000a1544004800b00be01540ea802d010e025c051803d00ca3c641fe808f021e02a474a400b8946042c2a8838f00aa075404d850b007a2bfc02e804508da037429e8e210c560764039400980aa0754016877d1c56025c004805f014600f41fe810f047d00263be809700aa026c01e809d083203e445e4005805a018c71686990d22371c0b781b109d6011c1a280050012017c6df8167012d00261c78063036201540b3809b012e00f404e80f9125e24e40f88052800b015446a81b5012e36fc02f809b117e03e401e4001801a003c017830d0116024c0468095001200d40238011001615440c480130002008c19f8385000a0c7418f847f09c21264252832b0e1e1c5477186930d560f9472b8bcf1dce015c1ea80bb0106037c4a04005805e00d4380870b1a2e349c3498ee71a3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23060 : (runProg 6 (evenMask 217) (s23060,get4 s23060 0) p23060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h78 h80 h82 h85 h88 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s23060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4308,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1251 88),(R Z5767 u36 36),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2329,(R Z7014 u104 104),Z2329,Z2329⟩,Z3200⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z4624,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R Z1499 u85 85),(R Z6072 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2547,Z7726,Z2547,Z2547⟩,Z3321⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z4885 u8 8) u56 56),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u88 Z1647 88),(R Z6560 u98 98),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2771,Z3632⟩,⟨⟨(R u88 Z1021 88),(R Z5408 u56 56),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u37 Z1969 37),(R Z6844 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2951 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4412,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u74 Z1345 74),Z5799,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2369,(R Z7343 u98 98),Z2369,Z2369⟩,Z3239⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4692,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1515,Z6096,Z1515,Z1515⟩,⟨Z2623,(R (R Z7745 u98 98) u104 104),Z2623,Z2623⟩,Z3382⟩,⟨⟨(R u80 Z812 80),Z5039,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1737 u38 38),(R Z6620 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2802,Z3670⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z5469 u36 36) u56 56),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2067 57),Z6869,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4512,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1387 91),Z5930,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,(R Z7373 u104 104),Z2414,Z2414⟩,Z3268⟩,⟨⟨(R u91 Z558 91),(R (R Z4759 u8 8) u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1550 u78 78),(R Z6496 u98 98),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2675,(R Z7768 u98 98),Z2675,Z2675⟩,Z3463⟩,⟨⟨(R u82 Z911 82),(R (R Z5149 u36 36) u78 78),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6715,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z2855,Z3763⟩,⟨⟨(R u82 Z1139 82),Z5618,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2207,Z6927,Z2207,Z2207⟩,(R Z3102 u108 108),Z4116⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4568 u36 36),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u91 Z1421 91),(R Z6000 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2443,(R Z7697 u104 104),Z2443,Z2443⟩,Z3301⟩,⟨⟨Z628,(R Z4823 u8 8),Z628,Z628⟩,⟨(R u91 Z1592 91),Z6524,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2696,(R Z7811 u104 104),Z2696,Z2696⟩,Z3572⟩,⟨⟨(R u27 Z954 27),Z5285,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),Z6775,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2931 121),Z3824⟩,⟨⟨(R u88 Z1234 88),(R Z5716 u36 36),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u44 Z2239 44),(R Z6996 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3172,(R Z4182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4330 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5774 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2341,Z7024,Z2341,Z2341⟩,Z3204⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z4652,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1503,Z6080,Z1503,Z1503⟩,⟨Z2568,Z7731,Z2568,Z2568⟩,Z3339⟩,⟨⟨(R u7 Z739 7),(R (R Z4898 u8 8) u56 56),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z6568 u98 98),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,(R Z2778 u38 38),Z3639⟩,⟨⟨(R u88 (R u82 Z1028 82) 88),(R Z5433 u36 36),(R u88 (R u82 Z1028 82) 88),(R u88 (R u82 Z1028 82) 88)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z6848 u104 104),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u57 Z2955 57),Z3891⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4432 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z1351 82),(R Z5848 u56 56),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2380 u78 78),Z7350,(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3247⟩,⟨⟨(R u27 Z515 27),Z4708,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1519,Z6252,Z1519,Z1519⟩,⟨Z2632,(R Z7755 u98 98),Z2632,Z2632⟩,Z3388⟩,⟨⟨(R u80 Z822 80),(R Z5089 u78 78),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1787 u36 36),(R Z6626 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2806,Z3694⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5503 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z6873,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4524,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1391 91),Z5955,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2429,Z7385,Z2429,Z2429⟩,Z3276⟩,⟨⟨(R u44 Z585 44),(R (R Z4765 u8 8) u78 78),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1558 27),(R Z6503 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2680,(R Z7775 u104 104),Z2680,Z2680⟩,Z3510⟩,⟨⟨(R u82 Z920 82),(R (R Z5156 u36 36) u78 78),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 Z1880 37),(R Z6723 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2886,Z3784⟩,⟨⟨(R u21 (R u7 Z1162 7) 21),Z5650,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R Z2219 u108 108),Z6931,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z3112 57),(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4578 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1429 91),Z6021,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2452 44),(R Z7706 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3305⟩,⟨⟨(R Z642 u5 5),(R (R Z4845 u8 8) u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1603,(R Z6536 u98 98),Z1603,Z1603⟩,⟨(R u37 Z2703 37),(R Z7815 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3589⟩,⟨⟨(R u91 Z980 91),(R Z5353 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),(R Z6829 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2935 121),Z3837⟩,⟨⟨(R u88 Z1238 88),Z5735,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u37 Z2285 37),(R Z7000 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3179,(R Z4216 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4356 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5780 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2350 u38 38),Z7028,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3208⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4664,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1507,Z6086,Z1507,Z1507⟩,⟨(R u82 Z2580 82),(R Z7736 u98 98),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3353⟩,⟨⟨(R u80 Z753 80),(R Z5014 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6605 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2791,Z3645⟩,⟨⟨(R u88 Z1032 88),(R Z5444 u36 36),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1998 101),Z6854,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2975 121),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4472,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z1377 27),Z5852,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2386,(R (R Z7354 u98 98) u104 104),Z2386,Z2386⟩,Z3258⟩,⟨⟨(R u91 Z541 91),(R Z4718 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1525,(R Z6261 u104 104),Z1525,Z1525⟩,⟨Z2644,(R Z7759 u98 98),Z2644,Z2644⟩,Z3446⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z5115 u78 78),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1801,Z6665,Z1801,Z1801⟩,(R Z2830 u56 56),Z3743⟩,⟨⟨(R u21 Z1105 21),(R Z5550 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2117,Z6878,Z2117,Z2117⟩,Z3052,Z4064⟩⟩,⟨⟨⟨Z176,(R Z4539 u56 56),Z176,Z176⟩,⟨(R u27 Z1397 27),Z5968,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2433,(R Z7688 u98 98),Z2433,Z2433⟩,(R Z3285 u56 56)⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R Z4797 u8 8),(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨(R u27 Z1570 27),Z6512,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2686,Z7790,Z2686,Z2686⟩,Z3519⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R (R Z5174 u56 56) u78 78),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6728,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u88 Z2892 88),Z3810⟩,⟨⟨(R u88 Z1181 88),(R (R Z5668 u36 36) u56 56),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2224 44),Z6986,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3137 121),(R (R Z4152 u36 36) u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z4588 u36 36),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R u21 Z1455 21),Z6060,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u80 Z2477 80),(R Z7710 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3310⟩,⟨⟨(R Z666 u78 78),(R (R Z4855 u8 8) u56 56),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1629 u16 16),(R (R Z6540 u98 98) u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u101 Z2732 101),Z7836,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3602⟩,⟨⟨Z999,(R Z5376 u36 36),Z999,Z999⟩,⟨(R u101 Z1939 101),Z6835,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2941 121),Z3858⟩,⟨⟨(R u88 Z1243 88),(R Z5748 u56 56),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u101 Z2307 101),Z7005,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3187,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4366,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R Z5786 u36 36),Z1307,Z1307⟩,⟨Z2356,Z7033,Z2356,Z2356⟩,Z3213⟩,⟨⟨(R u74 Z495 74),(R Z4678 u56 56),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1511,Z6092,Z1511,Z1511⟩,⟨Z2594,(R Z7740 u98 98),Z2594,Z2594⟩,Z3375⟩,⟨⟨(R u80 Z808 80),Z5022,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6614 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2797,Z3663⟩,⟨⟨(R u21 Z1044 21),Z5462,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6859 u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2979 121),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4504,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z1381 91),(R Z5869 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2398,(R Z7360 u98 98),Z2398,Z2398⟩,Z3263⟩,⟨⟨(R u91 Z550 91),Z4732,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1541,Z6272,Z1541,Z1541⟩,⟨Z2649,(R Z7764 u98 98),Z2649,Z2649⟩,Z3452⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z5128 u36 36) u78 78),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1817,Z6689,Z1817,Z1817⟩,Z2850,Z3753⟩,⟨⟨(R u88 (R u82 Z1134 82) 88),Z5596,(R u88 (R u82 Z1134 82) 88),(R u88 (R u82 Z1134 82) 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6922 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3096,Z4092⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4552,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u27 Z1401 27),Z5994,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2437,(R Z7693 u98 98),Z2437,Z2437⟩,Z3294⟩,⟨⟨Z618,(R (R Z4809 u8 8) u56 56),Z618,Z618⟩,⟨(R u91 Z1584 91),Z6519,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2691,(R Z7806 u104 104),Z2691,Z2691⟩,Z3563⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R Z5187 u56 56) u78 78),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u101 Z1892 101),(R Z6769 u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u88 Z2900 88),Z3817⟩,⟨⟨(R u88 Z1230 88),(R Z5710 u36 36),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u44 Z2230 44),Z6991,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3149 121),(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4608 u56 56),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1494 u85 85),Z6068,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2523 121),Z7721,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3315⟩,⟨⟨Z679,(R (R (R Z4864 u8 8) u36 36) u56 56),Z679,Z679⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6556 u98 98),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2748 u85 85),Z7843,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3615⟩,⟨⟨(R Z1014 u24 24),(R Z5380 u36 36),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1959 37),(R Z6839 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2945 121),Z3866⟩,⟨⟨(R u88 Z1247 88),(R Z5758 u36 36),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u101 Z2316 101),(R Z7010 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3195,(R Z4276 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4316,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1252 88),(R (R Z5770 u36 36) u56 56),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2333,(R Z7015 u104 104),Z2333,Z2333⟩,Z3201⟩,⟨⟨(R u80 Z390 80),(R Z4636 u56 56),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1500,Z6077,Z1500,Z1500⟩,⟨Z2553,Z7727,Z2553,Z2553⟩,Z3322⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R (R Z4890 u8 8) u56 56),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u80 Z1648 80),(R Z6561 u98 98),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R (R Z2774 u38 38) u56 56),Z3633⟩,⟨⟨(R u88 Z1022 88),(R Z5412 u56 56),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1970 37),(R Z6845 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2952 57),Z3882⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4416,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5820,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R Z2377 u78 78),Z7344,(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3240⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u78 78),(R Z4696 u56 56),(R (R u74 (R Z510 u66 66) 74) u78 78),(R (R u74 (R Z510 u66 66) 74) u78 78)⟩,⟨Z1516,Z6098,Z1516,Z1516⟩,⟨Z2626,(R (R Z7746 u98 98) u104 104),Z2626,Z2626⟩,Z3384⟩,⟨⟨(R u80 Z813 80),(R Z5076 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1765,(R Z6621 u104 104),Z1765,Z1765⟩,Z2803,Z3689⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z5470 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u57 Z2070 57),Z6870,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4026 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4515 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1388 91),Z5946,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,(R Z7374 u104 104),Z2415,Z2415⟩,Z3270⟩,⟨⟨Z560,(R (R Z4760 u8 8) u78 78),Z560,Z560⟩,⟨(R Z1551 u78 78),Z6497,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2677,(R Z7770 u104 104),Z2677,Z2677⟩,Z3465⟩,⟨⟨(R u82 Z913 82),(R (R Z5152 u36 36) u78 78),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6720,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2856,Z3775⟩,⟨⟨(R u82 Z1140 82),Z5625,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2211,Z6928,Z2211,Z2211⟩,(R Z3103 u108 108),(R Z4123 u78 78)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4572 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1423 91),Z6005,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2446 44),Z7699,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3302⟩,⟨⟨Z634,(R Z4827 u8 8),Z634,Z634⟩,⟨(R u91 Z1596 91),Z6525,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2698,(R Z7812 u104 104),Z2698,Z2698⟩,Z3574⟩,⟨⟨(R u91 Z971 91),Z5295,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1897 101),Z6776,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2932 121),Z3830⟩,⟨⟨(R u88 Z1235 88),Z5718,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u44 Z2242 44),(R Z6997 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3173,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4332 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5775 u36 36) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2342,Z7025,Z2342,Z2342⟩,Z3205⟩,⟨⟨(R Z429 u10 10),(R Z4658 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1504,Z6082,Z1504,Z1504⟩,⟨(R u82 Z2571 82),Z7732,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3341⟩,⟨⟨(R u7 Z744 7),(R (R Z4899 u8 8) u56 56),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1659,(R Z6570 u104 104),Z1659,Z1659⟩,Z2781,Z3641⟩,⟨⟨(R u82 Z1029 82),Z5436,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6850,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u57 Z2956 57),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4456 u56 56),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u74 Z1352 74),(R Z5849 u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2381 u78 78),Z7351,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3251⟩,⟨⟨(R u27 Z518 27),(R Z4710 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1520,(R Z6254 u98 98),Z1520,Z1520⟩,⟨Z2639,(R Z7756 u98 98),Z2639,Z2639⟩,Z3390⟩,⟨⟨(R u80 Z823 80),(R Z5090 u78 78),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1788 u36 36),(R Z6627 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2824,Z3696⟩,⟨⟨Z1095,(R Z5505 u56 56),Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z6875,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4528,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1393 91),Z5956,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,Z7386,Z2430,Z2430⟩,Z3277⟩,⟨⟨(R u80 (R u74 Z592 74) 80),(R Z4794 u8 8),(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R u27 Z1559 27),(R Z6504 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2681,Z7783,Z2681,Z2681⟩,Z3512⟩,⟨⟨(R u82 Z922 82),(R Z5158 u78 78),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u37 Z1882 37),Z6725,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2887,Z3786⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),(R Z5659 u56 56),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R Z2220 u108 108),(R Z6982 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z3117 57),(R Z4147 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4580 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1430 91),Z6038,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,(R Z7707 u104 104),Z2464,Z2464⟩,Z3307⟩,⟨⟨(R Z643 u5 5),(R Z4846 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1606,(R (R Z6537 u98 98) u104 104),Z1606,Z1606⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7816 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3593⟩,⟨⟨(R u91 Z982 91),(R Z5363 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1902 101),(R Z6831 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2937 121),Z3840⟩,⟨⟨(R u88 Z1240 88),Z5736,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u37 Z2291 37),(R Z7001 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3180,(R Z4239 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4360,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5783 u36 36) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2351 u38 38),Z7029,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3209⟩,⟨⟨(R u65 Z443 65),Z4666,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1508,Z6087,Z1508,Z1508⟩,⟨(R u82 Z2582 82),(R Z7737 u98 98),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3359⟩,⟨⟨(R u80 Z754 80),(R Z5018 u36 36),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6606 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2792,Z3647⟩,⟨⟨(R u88 Z1033 88),Z5452,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6855,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R u121 Z2976 121),(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z88,(R Z4474 u36 36),Z88,Z88⟩,⟨(R u91 Z1378 91),(R Z5853 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,(R Z7356 u98 98),Z2388,Z2388⟩,Z3259⟩,⟨⟨(R u91 Z544 91),(R Z4720 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1530,(R Z6262 u104 104),Z1530,Z1530⟩,⟨Z2645,(R Z7760 u98 98),Z2645,Z2645⟩,Z3447⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z5116 u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1812,Z6672,Z1812,Z1812⟩,Z2837,Z3746⟩,⟨⟨Z1115,(R Z5568 u56 56),Z1115,Z1115⟩,⟨(R u44 Z2128 44),Z6880,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u44 Z3069 44),Z4080⟩⟩,⟨⟨⟨Z185,(R Z4540 u56 56),Z185,Z185⟩,⟨(R u27 Z1398 27),(R Z5990 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2434,(R (R Z7689 u98 98) u104 104),Z2434,Z2434⟩,(R Z3288 u56 56)⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R Z4799 u8 8),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R u27 Z1571 27),Z6513,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2687,Z7796,Z2687,Z2687⟩,Z3521⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R Z5175 u78 78),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u101 Z1889 101),Z6729,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u88 Z2894 88),Z3811⟩,⟨⟨(R u88 Z1183 88),(R Z5689 u56 56),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z2226 44),Z6987,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3138 121),(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),Z4592,(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1470,(R Z6062 u98 98),Z1470,Z1470⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7711 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3312⟩,⟨⟨(R Z668 u78 78),(R (R Z4861 u8 8) u36 36),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z6545 u98 98),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u101 Z2734 101),Z7837,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3603⟩,⟨⟨Z1009,(R Z5377 u36 36),Z1009,Z1009⟩,⟨(R u101 Z1940 101),Z6836,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2942 121),Z3860⟩,⟨⟨(R u88 Z1244 88),(R Z5749 u56 56),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u101 Z2310 101),Z7006,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3192,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1330 u10 10),(R Z5787 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2358,Z7034,Z2358,Z2358⟩,Z3219⟩,⟨⟨(R u74 Z501 74),(R Z4680 u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1512,Z6093,Z1512,Z1512⟩,⟨Z2600,(R (R Z7742 u98 98) u104 104),Z2600,Z2600⟩,Z3376⟩,⟨⟨(R u80 Z809 80),Z5026,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6617 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2798,Z3665⟩,⟨⟨(R u21 Z1046 21),(R Z5464 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6860 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2980 121),(R (R Z4010 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1383 91),(R Z5870 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,(R Z7361 u98 98),Z2404,Z2404⟩,Z3264⟩,⟨⟨(R u91 Z554 91),(R Z4748 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1547 u78 78),Z6280,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2651,(R Z7765 u98 98),Z2651,Z2651⟩,Z3455⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5131 u78 78),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1854,Z6691,Z1854,Z1854⟩,Z2851,Z3754⟩,⟨⟨(R u88 Z1135 88),Z5601,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2170,Z6923,Z2170,Z2170⟩,(R Z3099 u108 108),Z4096⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4556 u36 36),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u27 Z1402 27),Z5996,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2438,(R Z7694 u98 98),Z2438,Z2438⟩,Z3295⟩,⟨⟨Z619,(R Z4810 u8 8),Z619,Z619⟩,⟨(R u91 Z1586 91),Z6520,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2692,(R Z7807 u104 104),Z2692,Z2692⟩,Z3564⟩,⟨⟨Z936,(R (R Z5189 u56 56) u78 78),Z936,Z936⟩,⟨(R u101 Z1893 101),(R Z6771 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u88 Z2903 88),Z3818⟩,⟨⟨(R u88 Z1231 88),(R Z5711 u36 36),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u44 Z2233 44),(R Z6992 u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3158,(R (R Z4174 u56 56) u78 78)⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z4612,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R Z1495 u85 85),(R Z6069 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2529 121),Z7722,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3316⟩,⟨⟨Z680,(R (R Z4865 u8 8) u36 36),Z680,Z680⟩,⟨(R u88 Z1641 88),(R Z6557 u98 98),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2753,Z7847,Z2753,Z2753⟩,Z3616⟩,⟨⟨(R u88 (R u82 Z1016 82) 88),(R Z5381 u36 36),(R u88 (R u82 Z1016 82) 88),(R u88 (R u82 Z1016 82) 88)⟩,⟨(R u37 Z1960 37),(R (R Z6840 u98 98) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2947 57),Z3868⟩,⟨⟨(R u88 Z1248 88),(R Z5760 u36 36),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u101 Z2317 101),(R Z7011 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3196,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4322,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1253 88),(R Z5771 u36 36),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2336,Z7022,Z2336,Z2336⟩,Z3202⟩,⟨⟨(R u88 Z391 88),Z4640,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1501,Z6078,Z1501,Z1501⟩,⟨Z2558,Z7729,Z2558,Z2558⟩,Z3326⟩,⟨⟨Z724,(R Z4893 u8 8),Z724,Z724⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6564 u98 98),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R (R Z2776 u38 38) u56 56),Z3635⟩,⟨⟨(R u88 (R u82 Z1026 82) 88),Z5431,(R u88 (R u82 Z1026 82) 88),(R u88 (R u82 Z1026 82) 88)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z6846 u98 98),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u57 Z2953 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4418,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1348 82),(R Z5843 u56 56),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2378 u78 78),(R Z7345 u104 104),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3245⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u78 78),Z4700,(R (R u74 (R Z511 u66 66) 74) u78 78),(R (R u74 (R Z511 u66 66) 74) u78 78)⟩,⟨Z1517,Z6100,Z1517,Z1517⟩,⟨Z2627,(R (R Z7747 u98 98) u104 104),Z2627,Z2627⟩,Z3385⟩,⟨⟨(R u80 Z820 80),(R (R Z5078 u36 36) u78 78),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1782,(R Z6622 u104 104),Z1782,Z1782⟩,Z2804,Z3690⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5490 u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u57 Z2076 57),Z6871,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4516 u36 36),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1389 91),Z5953,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,(R Z7375 u104 104),Z2418,Z2418⟩,Z3271⟩,⟨⟨Z565,(R (R Z4761 u8 8) u78 78),Z565,Z565⟩,⟨(R Z1552 u78 78),(R Z6501 u104 104),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2678,(R Z7771 u104 104),Z2678,Z2678⟩,Z3508⟩,⟨⟨(R u82 Z914 82),(R (R (R Z5153 u36 36) u56 56) u78 78),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6721 u98 98),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,Z2857,Z3776⟩,⟨⟨Z1148,Z5635,Z1148,Z1148⟩,⟨Z2214,Z6929,Z2214,Z2214⟩,Z3105,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4574 u36 36) u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1424 91),Z6018,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2447 44),Z7701,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3303⟩,⟨⟨(R Z639 u5 5),(R (R Z4839 u8 8) u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1597 91),Z6529,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2699,(R Z7813 u104 104),Z2699,Z2699⟩,Z3575⟩,⟨⟨(R u91 Z977 91),(R Z5317 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1898 101),Z6777,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2933 121),Z3833⟩,⟨⟨(R u88 Z1236 88),Z5725,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2276,(R Z6998 u98 98),Z2276,Z2276⟩,Z3174,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4344,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5776 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2345,Z7026,Z2345,Z2345⟩,Z3206⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4659 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1505,Z6084,Z1505,Z1505⟩,⟨(R u82 Z2574 82),(R (R Z7733 u98 98) u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3351⟩,⟨⟨(R Z747 u16 16),(R (R Z4900 u8 8) u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6598,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2784,Z3642⟩,⟨⟨(R u82 Z1030 82),Z5441,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1995 101),Z6851,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2973 121),(R (R Z3980 u8 8) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5850,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2382,Z7352,Z2382,Z2382⟩,Z3252⟩,⟨⟨(R u27 Z522 27),(R Z4712 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1521,(R Z6255 u98 98),Z1521,Z1521⟩,⟨Z2641,(R Z7757 u98 98),Z2641,Z2641⟩,Z3403⟩,⟨⟨(R u80 (R Z824 u78 78) 80),(R Z5091 u78 78),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1797,(R Z6628 u104 104),Z1797,Z1797⟩,(R Z2827 u56 56),Z3739⟩,⟨⟨(R u21 Z1103 21),(R Z5532 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2106 121),Z6876,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4532,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1395 27),Z5965,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2431,Z7387,Z2431,Z2431⟩,Z3280⟩,⟨⟨(R u74 Z593 74),(R (R Z4795 u8 8) u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1560 27),Z6509,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2684,Z7786,Z2684,Z2684⟩,Z3515⟩,⟨⟨(R u82 Z924 82),(R Z5159 u78 78),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u37 Z1883 37),Z6726,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u88 Z2889 88),Z3787⟩,⟨⟨(R u7 Z1167 7),Z5661,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R Z2221 u108 108),Z6983,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3132 121),(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4582 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1446,Z6040,Z1446,Z1446⟩,⟨(R u80 Z2465 80),(R Z7708 u104 104),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3308⟩,⟨⟨(R Z644 u5 5),(R Z4847 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6538 u98 98) u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7817 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3595⟩,⟨⟨Z985,(R Z5373 u36 36),Z985,Z985⟩,⟨(R u101 Z1903 101),Z6833,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2939 121),Z3841⟩,⟨⟨(R u88 Z1241 88),Z5737,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2299,Z7003,Z2299,Z2299⟩,Z3181,(R Z4240 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4362,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5784 u36 36) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2353 u38 38),Z7030,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3210⟩,⟨⟨(R u65 Z450 65),Z4668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1509,Z6088,Z1509,Z1509⟩,⟨(R u82 Z2585 82),(R Z7738 u98 98),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3372⟩,⟨⟨(R u80 Z757 80),(R Z5020 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6607 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2794,Z3651⟩,⟨⟨(R u88 Z1034 88),(R Z5454 u36 36),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6857 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2977 121),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4476 u36 36),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z1379 91),(R Z5857 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,(R Z7358 u98 98),Z2389,Z2389⟩,Z3260⟩,⟨⟨(R u91 Z546 91),Z4724,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1533,(R Z6264 u104 104),Z1533,Z1533⟩,⟨Z2646,(R Z7762 u98 98),Z2646,Z2646⟩,Z3449⟩,⟨⟨(R u80 (R Z829 u78 78) 80),(R Z5120 u78 78),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1813,Z6681,Z1813,Z1813⟩,Z2839,Z3749⟩,⟨⟨(R u88 (R u82 Z1132 82) 88),Z5587,(R u88 (R u82 Z1132 82) 88),(R u88 (R u82 Z1132 82) 88)⟩,⟨(R u74 Z2150 74),Z6882,(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3074,(R Z4084 u36 36)⟩⟩,⟨⟨⟨Z186,Z4544,Z186,Z186⟩,⟨(R u27 Z1399 27),(R Z5992 u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,(R Z7691 u98 98),Z2435,Z2435⟩,Z3291⟩,⟨⟨(R u74 Z605 74),(R (R Z4803 u8 8) u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1572 27),Z6515,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2688,(R Z7803 u104 104),Z2688,Z2688⟩,Z3524⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R (R Z5179 u56 56) u78 78),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u101 Z1890 101),Z6730,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2896,Z3813⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z5698 u56 56),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2227 44),Z6988,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3142 121),(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4594,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1476,(R Z6064 u98 98),Z1476,Z1476⟩,⟨(R u57 Z2490 57),Z7718,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3313⟩,⟨⟨(R Z669 u78 78),(R (R Z4862 u8 8) u36 36),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z6547 u98 98),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u101 Z2738 101),Z7839,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩,⟨⟨(R (R Z1011 u18 18) u24 24),(R (R Z5378 u36 36) u56 56),(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨(R u101 Z1941 101),Z6837,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2943 121),Z3861⟩,⟨⟨(R u88 Z1245 88),Z5750,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u101 Z2311 101),Z7007,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3193,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4384 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5789,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2366,Z7035,Z2366,Z2366⟩,Z3233⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u78 78),Z4684,(R (R u74 (R Z506 u66 66) 74) u78 78),(R (R u74 (R Z506 u66 66) 74) u78 78)⟩,⟨Z1513,Z6094,Z1513,Z1513⟩,⟨Z2616,(R (R Z7743 u98 98) u104 104),Z2616,Z2616⟩,Z3378⟩,⟨⟨(R u80 Z810 80),Z5029,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6618 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2800,Z3666⟩,⟨⟨(R u21 Z1055 21),(R Z5465 u36 36),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z6861 u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2981 121),(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4508,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1384 91),(R Z5871 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2406,(R Z7371 u104 104),Z2406,Z2406⟩,Z3265⟩,⟨⟨(R u91 Z555 91),(R (R Z4756 u8 8) u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1548,Z6285,Z1548,Z1548⟩,⟨Z2656,(R Z7766 u98 98),Z2656,Z2656⟩,Z3456⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z5134 u56 56) u78 78),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6700,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2853,Z3756⟩,⟨⟨(R u88 Z1136 88),Z5606,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z2175 44),(R Z6924 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3100,(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4560 u36 36),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u27 Z1403 27),(R Z5997 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2440 44),(R Z7695 u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3298⟩,⟨⟨Z621,(R (R Z4816 u8 8) u36 36),Z621,Z621⟩,⟨(R u91 Z1590 91),Z6521,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2693,(R Z7808 u104 104),Z2693,Z2693⟩,Z3566⟩,⟨⟨(R u27 Z941 27),(R (R Z5273 u36 36) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1894 101),Z6773,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2929 57),Z3820⟩,⟨⟨(R u88 Z1232 88),(R (R Z5713 u36 36) u56 56),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u44 Z2235 44),(R (R Z6993 u98 98) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3160,(R (R Z4176 u56 56) u78 78)⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z4614,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1496,(R Z6070 u104 104),Z1496,Z1496⟩,⟨Z2537,Z7724,Z2537,Z2537⟩,Z3317⟩,⟨⟨Z681,(R (R Z4867 u8 8) u36 36),Z681,Z681⟩,⟨(R u88 Z1643 88),(R Z6558 u98 98),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2758,Z7848,Z2758,Z2758⟩,Z3619⟩,⟨⟨(R u82 Z1018 82),(R Z5399 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1961 37),(R Z6842 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2948 57),Z3874⟩,⟨⟨(R u88 Z1249 88),(R Z5761 u36 36),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u101 Z2320 101),(R Z7012 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3198,(R Z4300 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4328,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1254,(R Z5773 u36 36),Z1254,Z1254⟩,⟨Z2339,Z7023,Z2339,Z2339⟩,Z3203⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4644,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1502,Z6079,Z1502,Z1502⟩,⟨(R Z2563 u18 18),Z7730,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3327⟩,⟨⟨(R u7 Z735 7),(R (R Z4894 u8 8) u56 56),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u88 Z1650 88),(R Z6566 u98 98),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R (R Z2777 u38 38) u56 56),Z3637⟩,⟨⟨(R u88 (R u82 Z1027 82) 88),Z5432,(R u88 (R u82 Z1027 82) 88),(R u88 (R u82 Z1027 82) 88)⟩,⟨(R u37 Z1972 37),(R Z6847 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2954 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z5847 u56 56),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R Z2379 u78 78),Z7348,(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3246⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨Z1518,Z6249,Z1518,Z1518⟩,⟨Z2630,(R Z7754 u98 98),Z2630,Z2630⟩,Z3386⟩,⟨⟨(R u80 Z821 80),(R (R Z5084 u56 56) u78 78),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R Z1786 u36 36),(R Z6625 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2805,Z3691⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5492,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z6872,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨Z141,Z4520,Z141,Z141⟩,⟨(R u91 Z1390 91),Z5954,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2427,(R Z7376 u104 104),Z2427,Z2427⟩,Z3274⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4764 u8 8) u56 56) u78 78),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1554 27),(R Z6502 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2679,(R Z7772 u104 104),Z2679,Z2679⟩,Z3509⟩,⟨⟨(R u82 Z918 82),(R (R Z5154 u36 36) u78 78),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 Z1879 37),Z6722,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2858,Z3780⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),Z5636,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R Z2217 u108 108),Z6930,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z3106 57),(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z4576 u36 36) u56 56),Z247,Z247⟩,⟨(R u91 Z1427 91),Z6020,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2449,Z7702,Z2449,Z2449⟩,Z3304⟩,⟨⟨(R Z640 u5 5),(R Z4843 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1598 91),Z6531,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2700,(R Z7814 u104 104),Z2700,Z2700⟩,Z3578⟩,⟨⟨(R u91 Z979 91),(R Z5330 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1899 101),Z6778,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2934 121),Z3835⟩,⟨⟨(R u88 Z1237 88),(R Z5734 u56 56),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u37 Z2278 37),(R Z6999 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3178,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5779 u36 36) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2348,Z7027,Z2348,Z2348⟩,Z3207⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4660 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1506,Z6085,Z1506,Z1506⟩,⟨Z2578,(R Z7735 u98 98),Z2578,Z2578⟩,Z3352⟩,⟨⟨(R u80 Z751 80),(R Z5013 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6600,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2790,Z3644⟩,⟨⟨(R u82 Z1031 82),Z5443,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1996 101),Z6853,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2974 121),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4464,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1363 27),Z5851,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2383,(R Z7353 u98 98),Z2383,Z2383⟩,Z3257⟩,⟨⟨(R u27 Z531 27),(R Z4716 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1524,(R Z6256 u98 98),Z1524,Z1524⟩,⟨Z2642,(R Z7758 u98 98),Z2642,Z2642⟩,Z3441⟩,⟨⟨(R u80 (R Z825 u78 78) 80),(R (R Z5092 u36 36) u78 78),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1799,Z6660,Z1799,Z1799⟩,(R Z2829 u56 56),Z3742⟩,⟨⟨(R u21 Z1104 21),(R Z5548 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2112,Z6877,Z2112,Z2112⟩,(R u121 (R u91 Z3041 91) 121),(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4536,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1396 27),Z5966,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2432,Z7396,Z2432,Z2432⟩,Z3283⟩,⟨⟨(R u80 Z596 80),(R Z4796 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1565 27),Z6511,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2685,Z7787,Z2685,Z2685⟩,Z3517⟩,⟨⟨(R u82 Z927 82),(R Z5165 u78 78),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u37 Z1885 37),Z6727,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2890,Z3792⟩,⟨⟨(R u7 Z1168 7),(R Z5667 u36 36),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨Z2222,(R Z6984 u104 104),Z2222,Z2222⟩,(R u121 Z3136 121),(R (R Z4150 u36 36) u78 78)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4584 u36 36),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1447,Z6058,Z1447,Z1447⟩,⟨(R u80 Z2471 80),(R Z7709 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3309⟩,⟨⟨(R Z665 u78 78),(R (R Z4849 u8 8) u36 36),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1628 u24 24),(R (R Z6539 u98 98) u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u101 Z2729 101),Z7835,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3598⟩,⟨⟨Z989,(R Z5375 u36 36),Z989,Z989⟩,⟨(R u101 Z1904 101),Z6834,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2940 121),Z3854⟩,⟨⟨(R u88 Z1242 88),(R Z5747 u56 56),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u101 Z2304 101),Z7004,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3186,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4364,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5785 u36 36) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2354 u38 38),Z7032,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3211⟩,⟨⟨(R u74 Z488 74),Z4672,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1510,Z6090,Z1510,Z1510⟩,⟨(R Z2588 u98 98),(R Z7739 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3373⟩,⟨⟨(R u80 Z760 80),Z5021,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6608 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2796,Z3661⟩,⟨⟨(R u21 Z1043 21),Z5457,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6858 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2978 121),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4500 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1380 91),(R Z5863 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,(R Z7359 u98 98),Z2392,Z2392⟩,Z3262⟩,⟨⟨(R u91 Z548 91),Z4728,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1539,Z6270,Z1539,Z1539⟩,⟨Z2647,(R Z7763 u98 98),Z2647,Z2647⟩,Z3451⟩,⟨⟨Z830,(R Z5127 u78 78),Z830,Z830⟩,⟨Z1814,Z6688,Z1814,Z1814⟩,Z2841,Z3752⟩,⟨⟨(R u88 (R u82 Z1133 82) 88),(R Z5594 u56 56),(R u88 (R u82 Z1133 82) 88),(R u88 (R u82 Z1133 82) 88)⟩,⟨(R u74 Z2162 74),Z6883,(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z3089,Z4088⟩⟩,⟨⟨⟨Z187,Z4548,Z187,Z187⟩,⟨(R u27 Z1400 27),Z5993,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2436 44),(R Z7692 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3293⟩,⟨⟨(R u80 Z608 80),(R Z4807 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1580 91),Z6517,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2690,(R Z7804 u104 104),Z2690,Z2690⟩,Z3525⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R (R Z5183 u56 56) u78 78),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u101 Z1891 101),Z6768,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u88 Z2898 88),Z3816⟩,⟨⟨(R u88 Z1229 88),Z5705,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u44 Z2229 44),Z6989,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3144 121),(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4596,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1483,Z6067,Z1483,Z1483⟩,⟨(R u121 Z2516 121),Z7720,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3314⟩,⟨⟨Z670,(R (R Z4863 u8 8) u36 36),Z670,Z670⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z6548 u98 98),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u101 Z2740 101),Z7842,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3614⟩,⟨⟨(R Z1013 u18 18),(R Z5379 u36 36),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6838,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R u121 Z2944 121),Z3864⟩,⟨⟨(R u88 Z1246 88),(R Z5754 u36 36),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u101 Z2313 101),Z7008,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3194,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4408 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1344 82),Z5793,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2367,Z7036,Z2367,Z2367⟩,Z3234⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u78 78),Z4688,(R (R u74 (R Z507 u66 66) 74) u78 78),(R (R u74 (R Z507 u66 66) 74) u78 78)⟩,⟨Z1514,Z6095,Z1514,Z1514⟩,⟨Z2621,(R (R Z7744 u98 98) u104 104),Z2621,Z2621⟩,Z3380⟩,⟨⟨(R u80 Z811 80),Z5033,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6619 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2801,Z3668⟩,⟨⟨(R u21 Z1057 21),(R Z5468 u36 36),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6862 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2982 121),(R Z4022 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4510,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1385 91),Z5918,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2407,(R Z7372 u104 104),Z2407,Z2407⟩,Z3267⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4758 u8 8) u36 36) u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1549 u78 78),(R Z6494 u98 98),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2662,(R Z7767 u98 98),Z2662,Z2662⟩,Z3460⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z5141 u78 78),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6701,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z2854,Z3757⟩,⟨⟨(R u88 Z1137 88),(R Z5616 u36 36),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2181,Z6926,Z2181,Z2181⟩,(R Z3101 u108 108),Z4112⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4564 u36 36),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u27 Z1404 27),(R Z5998 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2441 44),(R Z7696 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3299⟩,⟨⟨Z622,(R (R Z4822 u8 8) u56 56),Z622,Z622⟩,⟨(R u91 Z1591 91),Z6523,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2695,(R Z7809 u104 104),Z2695,Z2695⟩,Z3568⟩,⟨⟨(R u27 Z945 27),Z5278,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1895 101),Z6774,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2930 121),Z3823⟩,⟨⟨(R u88 Z1233 88),(R Z5714 u36 36),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u44 Z2236 44),(R Z6995 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3166,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z4616,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R Z1498 u85 85),(R Z6071 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2541,Z7725,Z2541,Z2541⟩,Z3319⟩,⟨⟨Z691,(R Z4883 u8 8),Z691,Z691⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z6559 u98 98),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,Z2762,Z3620⟩,⟨⟨(R u82 Z1019 82),(R Z5404 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z6843 u98 98),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u57 Z2950 57),Z3875⟩,⟨⟨(R u88 Z1250 88),(R Z5765 u36 36),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u101 Z2322 101),(R Z7013 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3199,Z4304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23060 ok23060)
