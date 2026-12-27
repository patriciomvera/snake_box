import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s22432 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 878307491728326696) (lf 90119) (lf 90119)) (node (lf 16711622837) (lf 84665818103820) (lf 16711622837) (lf 16711622837)) (node (lf 6510321745) (lf 129757136912476) (lf 6510321745) (lf 6510321745)) (lf 9445872513900345000124)) (node (node (lf 14429659287) (lf 1026926277485690944) (lf 14429659287) (lf 14429659287)) (node (lf 17114341567) (lf 11006148620) (lf 17114341567) (lf 17114341567)) (node (lf 131407143297191) (lf 8781695117560772362300) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 15235063971) (lf 139651063988336) (lf 15235063971) (lf 15235063971)) (node (lf 1925259) (lf 120952453726220) (lf 1925259) (lf 1925259)) (lf 69826572574823) (lf 3162443)) (node (node (lf 11142328850567594852390) (lf 8486529186987256873000) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1549304248956272664) (lf 999920069864292366) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 991351) (lf 3441023))) (node (node (node (lf 1204363) (lf 107215270019136) (lf 1204363) (lf 1204363)) (node (lf 1126003273486450842) (lf 130849870561294) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 8707745992987516633114) (lf 6913040483) (lf 6913040483)) (lf 9445881521099734106302)) (node (node (lf 8043618172539944263818) (lf 126457260564582) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248559289) (lf 84667764260876) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642281) (lf 8707863109667572662340) (lf 66528037642281) (lf 66528037642281)) (lf 3195163)) (node (node (lf 8412490009117514285188) (lf 8486511163792654336024) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 184724396580942) (lf 1153051255569743884) (lf 184724396580942) (lf 184724396580942)) (lf 62129856946257) (lf 3342685)) (node (node (lf 417827) (lf 123158725492832) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 120956614574106) (lf 14967070875) (lf 14967070875)) (lf 1153058410315284664) (lf 963877532842246168))) (node (node (node (lf 1630343) (lf 1026927929101942830) (lf 1630343) (lf 1630343)) (node (lf 106115557187741) (lf 882808889044140092) (lf 106115557187741) (lf 106115557187741)) (node (lf 128108474425509) (lf 990882084149657636) (lf 128108474425509) (lf 128108474425509)) (lf 70926889590881)) (node (node (lf 14765236378) (lf 1144030866671910996) (lf 14765236378) (lf 14765236378)) (node (lf 8412670170696942895236) (lf 1071946878649925644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129196200) (lf 8781650087062056714310) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309867)) (node (node (lf 57728185999397) (lf 1135001674567352348) (lf 57728185999397) (lf 57728185999397)) (node (lf 7852433477) (lf 891797393312530446) (lf 7852433477) (lf 7852433477)) (lf 2056437) (lf 3178861)) (node (node (lf 1098981675319574692) (lf 9150593972437638709312) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709890928797) (lf 17180917802) (lf 123709890928797) (lf 123709890928797)) (lf 2072701) (lf 878300893853155356))) (node (node (node (lf 9961593097067773902854) (lf 109964250529850) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9298023808194401697964) (lf 1112519965414375528) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8707908163813707907236) (lf 1044956066809085994) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 141304358969537)) (node (node (lf 2080612377) (lf 1035953271707844708) (lf 2080612377) (lf 2080612377)) (node (lf 15638012101) (lf 1071960072789655564) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314408036) (lf 8707908158857985982556) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425)) (node (node (lf 15637881001) (lf 9150620974244193681436) (lf 15637881001) (lf 15637881001)) (node (lf 1108007568553951382) (lf 1153024867290284046) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389566565) (lf 3252619)) (node (node (lf 2023575) (lf 1144052857240010876) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424395685918) (lf 130855037943876) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224768189) (lf 1135014318951071772)))) (node (node (node (node (lf 286739) (lf 1008913530189774888) (lf 286739) (lf 286739)) (node (lf 16711622809) (lf 120952453488652) (lf 16711622809) (lf 16711622809)) (node (lf 6510321745) (lf 130856782774366) (lf 6510321745) (lf 6510321745)) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 107215269527616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 13288128524) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266164902) (lf 8781541999571487998020) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195149)) (node (node (lf 1315106069458231330) (lf 8264843990133075312664) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15906611405) (lf 999920069864292364) (lf 15906611405) (lf 15906611405)) (lf 69826438291503) (lf 3211601)) (node (node (lf 12953444525) (lf 9150620980841263448104) (lf 12953444525) (lf 12953444525)) (node (lf 8255152219) (lf 1044957166320730126) (lf 8255152219) (lf 8255152219)) (lf 2040055) (lf 13087145995))) (node (node (node (lf 1597587) (lf 123158389948512) (lf 1597587) (lf 1597587)) (node (lf 35738222026781) (lf 13154803780) (lf 35738222026781) (lf 35738222026781)) (node (lf 8634112179769926238370) (lf 8707854079378573721626) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 2105473)) (node (node (lf 1946378253) (lf 136352865214584) (lf 1946378253) (lf 1946378253)) (node (lf 581699) (lf 1062934181702746124) (lf 581699) (lf 581699)) (node (lf 128108608659657) (lf 8781713136357328388164) (lf 128108608659657) (lf 128108608659657)) (lf 3211553)) (node (node (lf 1368103) (lf 900812294920142876) (lf 1368103) (lf 1368103)) (node (lf 184725470445649) (lf 13153894414) (lf 184725470445649) (lf 184725470445649)) (lf 70926084186217) (lf 3318163)) (node (node (lf 1466531) (lf 1026943871886327904) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 103365099356196) (lf 1810525) (lf 1810525)) (lf 8523849851) (lf 1026927927625547800))) (node (node (node (lf 1646745) (lf 1144021519413788718) (lf 1646745) (lf 1646745)) (node (lf 103916399599773) (lf 135802840023108) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081112293) (lf 882808885621522474) (lf 134706081112293) (lf 134706081112293)) (lf 70926889394241)) (node (node (lf 2080595983) (lf 117660831318102) (lf 2080595983) (lf 2080595983)) (node (lf 12027664488512300269574) (lf 108856349114380) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255283307) (lf 999920069864292432) (lf 8255283307) (lf 8255283307)) (lf 3391797)) (node (node (lf 1333122668064743460) (lf 1117002669220626460) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 120960574963908) (lf 882795691481792526) (lf 120960574963908) (lf 120960574963908)) (lf 2056439) (lf 3309933)) (node (node (lf 1515699) (lf 1035951073020133472) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 120958896275516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889492573) (lf 878307490923020316))) (node (node (node (lf 10109185075051814371347) (lf 1026922978950807610) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4362592315) (lf 2818686988) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 1062977062656868394) (lf 1892455) (lf 1892455)) (lf 141304224555201)) (node (node (lf 6510092319) (lf 1117018065000661092) (lf 6510092319) (lf 6510092319)) (node (lf 745539) (lf 999906875724562444) (lf 745539) (lf 745539)) (node (lf 139104127590605) (lf 9445804943405474496604) (lf 139104127590605) (lf 139104127590605)) (lf 3522881)) (node (node (lf 10994736881380117200906) (lf 8264898036627138740254) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510272597) (lf 999906875724562446) (lf 6510272597) (lf 6510272597)) (lf 7852564533) (lf 3449251)) (node (node (lf 3825639465) (lf 9150593984532266614870) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 127556637229126) (lf 140202699579551) (lf 140202699579551)) (lf 141304224719085) (lf 864777999202385950)))) (node (node (node (node (lf 1106053) (lf 107213658914856) (lf 1106053) (lf 1106053)) (node (lf 94905178124558541550665770) (lf 122052099334156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1056865) (lf 140753461313646) (lf 1056865) (lf 1056865)) (lf 141304358985967)) (node (node (lf 85232590831888008332066826) (lf 1144021520621748288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362575929) (lf 15570108428) (lf 4362575929) (lf 4362575929)) (node (lf 66527500755045) (lf 1044942872669454404) (lf 66527500755045) (lf 66527500755045)) (lf 3326221)) (node (node (lf 99517413531813) (lf 9150395792063801491480) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465167) (lf 1153042459476590604) (lf 5436465167) (lf 5436465167)) (lf 140203773452463) (lf 3211609)) (node (node (lf 1581231) (lf 109963243782196) (lf 1581231) (lf 1581231)) (node (lf 6376087579) (lf 1071984262045827086) (lf 6376087579) (lf 6376087579)) (lf 2039929) (lf 878288798956634136))) (node (node (node (lf 1613957) (lf 136352529481848) (lf 1613957) (lf 1613957)) (node (lf 35738221977629) (lf 14765416540) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930430971973) (lf 990882084149346340) (lf 59930430971973) (lf 59930430971973)) (lf 70927023841345)) (node (node (lf 51129237069837) (lf 963886881576763476) (lf 51129237069837) (lf 51129237069837)) (node (lf 1859779) (lf 846766893925957644) (lf 1859779) (lf 1859779)) (node (lf 136904835899593) (lf 1062958370958999622) (lf 136904835899593) (lf 136904835899593)) (lf 3309861)) (node (node (lf 15503532199) (lf 756690506821730332) (lf 15503532199) (lf 15503532199)) (node (lf 14698586323) (lf 14898937870) (lf 14698586323) (lf 14698586323)) (lf 13577380161132323242088) (lf 3391845)) (node (node (lf 11363716799950966136882) (lf 109963243290676) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057693) (lf 127554355527716) (lf 68725987057693) (lf 68725987057693)) (lf 17114833147) (lf 1135014318682636312))) (node (node (node (lf 122891) (lf 954870335466537012) (lf 122891) (lf 122891)) (node (lf 106115557073053) (lf 1112519962998456388) (lf 106115557073053) (lf 106115557073053)) (node (lf 134705812644005) (lf 107757508788266) (lf 134705812644005) (lf 134705812644005)) (lf 70926084087873)) (node (node (lf 4228112399) (lf 1026943869671735392) (lf 4228112399) (lf 4228112399)) (node (lf 1035945575462789314) (lf 127550328487948) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 1153042459476590672) (lf 16040960235) (lf 16040960235)) (lf 3359031)) (node (node (lf 15637749927) (lf 8265105201110486532124) (lf 15637749927) (lf 15637749927)) (node (lf 134155184283844) (lf 1153011673150554126) (lf 134155184283844) (lf 134155184283844)) (lf 1859795) (lf 3408241)) (node (node (lf 2023609) (lf 125357748256868) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 130854501072956) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 68726792364093) (lf 963877533110681628))) (node (node (node (lf 945853788618670227) (lf 1116999922454822970) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4228341807) (lf 5368823820) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 8560172059089269456956) (lf 57731273252903) (lf 57731273252903)) (lf 9482770506747171569856)) (node (node (lf 1297089471254331416) (lf 1144039662764933220) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1679555) (lf 1153029265336860684) (lf 1679555) (lf 1679555)) (node (lf 1135037413930598572) (lf 8781713156148537688168) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3227973)) (node (node (lf 15906349229) (lf 1008900885806055464) (lf 15906349229) (lf 15906349229)) (node (lf 6510272537) (lf 1153029265336860686) (lf 6510272537) (lf 6510272537)) (lf 16712114389) (lf 3219847)) (node (node (lf 4362543129) (lf 9298276029010826690656) (lf 4362543129) (lf 4362543129)) (node (lf 1144036915530088606) (lf 14764703824) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304224653501) (lf 1008913529518686238)))) (node (node (node (node (lf 1597573) (lf 107214062059566) (lf 1597573) (lf 1597573)) (node (lf 138001528610971) (lf 1466382) (lf 138001528610971) (lf 138001528610971)) (node (lf 15101313244) (lf 7231970438291049119770) (lf 15101313244) (lf 15101313244)) (lf 141304358756543)) (node (node (lf 102814874558611) (lf 123158724870211) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248559295) (lf 738675003700232204) (lf 17248559295) (lf 17248559295)) (node (lf 66527500754985) (lf 8560280149878373056580) (lf 66527500754985) (lf 66527500754985)) (lf 3260687)) (node (node (lf 125906229502117) (lf 8265096191712208519192) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 1062977062656868364) (lf 7449862223) (lf 7449862223)) (lf 139654017630382) (lf 3178845)) (node (node (lf 1581225) (lf 109963646435386) (lf 1581225) (lf 1581225)) (node (lf 16846135515) (lf 10335109146) (lf 16846135515) (lf 16846135515)) (lf 141303956283625) (lf 878307490654584856))) (node (node (node (lf 2617368583) (lf 878304193596047406) (lf 2617368583) (lf 2617368583)) (node (lf 11658900736126696767516) (lf 882803944261713956) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 59930162274341) (lf 882795692287361060) (lf 59930162274341) (lf 59930162274341)) (lf 70927023743073)) (node (node (lf 6241624093) (lf 1035944475614822484) (lf 6241624093) (lf 6241624093)) (node (lf 178127595151426) (lf 990882084149297164) (lf 178127595151426) (lf 178127595151426)) (node (lf 1117020816129425608) (lf 8707854103567829532742) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457321)) (node (node (lf 15503581351) (lf 864785696924631068) (lf 15503581351) (lf 15503581351)) (node (lf 8043744303020015894674) (lf 17180917774) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 958563) (lf 3424615)) (node (node (lf 846777897163571364) (lf 109964048597056) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12839492374438441811996) (lf 14898937898) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17114816699) (lf 878294296783290396))) (node (node (node (lf 147336437276682) (lf 1116999922052169780) (lf 147336437276682) (lf 147336437276682)) (node (lf 139100905971885) (lf 129754385449040) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497435301) (lf 999907975236206634) (lf 130307497435301) (lf 130307497435301)) (lf 141304359002361)) (node (node (lf 104464276209814) (lf 1117015862219309152) (lf 104464276209814) (lf 104464276209814)) (node (lf 1035945575395639430) (lf 882808885621522444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846282987) (lf 8560289170271767347292) (lf 16846282987) (lf 16846282987)) (lf 3391803)) (node (node (lf 12416524453) (lf 9371954881531346681884) (lf 12416524453) (lf 12416524453)) (node (lf 122609976631495) (lf 130849266024462) (lf 122609976631495) (lf 122609976631495)) (lf 8389599349) (lf 3391859)) (node (node (lf 1564823) (lf 1117019164847833190) (lf 1564823) (lf 1564823)) (node (lf 69825364451415) (lf 120959433146436) (lf 69825364451415) (lf 69825364451415)) (lf 114852675792889672121417788) (lf 1026927927893983260))) (node (node (node (lf 5838725143) (lf 954870336271843392) (lf 5838725143) (lf 5838725143)) (node (lf 8523341855) (lf 129749619949580) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777095) (lf 8560181066288524214332) (lf 131407277777095) (lf 131407277777095)) (lf 3162371)) (node (node (lf 1335331) (lf 1144040762276560998) (lf 1335331) (lf 1335331)) (node (lf 1794243) (lf 1044943972181000204) (lf 1794243) (lf 1794243)) (lf 1135037413527748780) (lf 3162439)) (node (node (lf 25841409253391) (lf 1035937876733116456) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120868889) (lf 1062958370958917646) (lf 8120868889) (lf 8120868889)) (lf 16980549813) (lf 3539325)) (node (node (lf 8120639513) (lf 1117019159479058534) (lf 8120639513) (lf 8120639513)) (node (lf 6510338141) (lf 15972810832) (lf 6510338141) (lf 6510338141)) (lf 139104664395965) (lf 107213927809064))))) (node (node (node (node (node (lf 155655) (lf 109964250382376) (lf 155655) (lf 155655)) (node (lf 12953526425) (lf 3422896140) (lf 12953526425) (lf 12953526425)) (node (lf 8657838173) (lf 130856648556636) (lf 8657838173) (lf 8657838173)) (lf 9445872513899808129212)) (node (node (lf 14429642899) (lf 1026927930309902400) (lf 14429642899) (lf 14429642899)) (node (lf 12819325103) (lf 344076) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 891820483728162884) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)) (node (node (lf 1017911383462019235) (lf 1135043458626453624) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1053962173263921290) (lf 122052099571724) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 62129856897071) (lf 3195211)) (node (node (lf 16040452263) (lf 1026913081534218280) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1044956066809085966) (lf 1794139) (lf 1794139)) (lf 1040503) (lf 3473791))) (node (node (node (lf 1335435) (lf 13423181963) (lf 1335435) (lf 1335435)) (node (lf 1126004372998078618) (lf 2023466) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 1044919782925271066) (lf 15504023779) (lf 15504023779)) (lf 9445881521099733975230)) (node (node (lf 8043618171440365453450) (lf 13422911600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151800) (lf 990876586591076364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196226605860044900) (lf 8781650085962545086532) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3277083)) (node (node (lf 8412526037914533249156) (lf 1008889886931681304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 184725470322766) (lf 11006148622) (lf 184725470322766) (lf 184725470322766)) (lf 70926084202601) (lf 3162463)) (node (node (lf 417811) (lf 139651399909502) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 127553684439066) (lf 14698569883) (lf 14698569883)) (lf 1121531563521933496) (lf 1008889888743620632))) (node (node (node (lf 13355901063) (lf 1035935128356700206) (lf 13355901063) (lf 13355901063)) (node (lf 139101174472891) (lf 1112519962461585468) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497681093) (lf 8707854084876131860516) (lf 130307497681093) (lf 130307497681093)) (lf 70926889590849)) (node (node (lf 120958896808090) (lf 1008923977362178134) (lf 120958896808090) (lf 120958896808090)) (node (lf 8412670172895966150788) (lf 1153011673150554124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020815994978472) (lf 9445732873716808532038) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3440943)) (node (node (lf 10920940896786378440740) (lf 900818891990007836) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 121510330785989) (lf 1044919782924828686) (lf 121510330785989) (lf 121510330785989)) (lf 2007267) (lf 3195245)) (node (node (lf 417831) (lf 9298167925027583557696) (lf 417831) (lf 417831)) (node (lf 139103322218653) (lf 107764756545596) (lf 139103322218653) (lf 139103322218653)) (lf 70926889607277) (lf 837755301926486044))) (node (node (node (lf 9961593105863866925062) (lf 954870335869190202) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9298023808194401697948) (lf 114700) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9003056068993060733092) (lf 1062970465587003434) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 141304358772929)) (node (node (lf 4362330141) (lf 125353654616164) (lf 4362330141) (lf 4362330141)) (node (lf 127556839325892) (lf 891820483057057804) (lf 127556839325892) (lf 127556839325892)) (node (lf 1639371844329750628) (lf 8781695135152958406748) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408193)) (node (node (lf 1908905) (lf 1116978477548830748) (lf 1908905) (lf 1908905)) (node (lf 1108003719927611542) (lf 891820483057057806) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566549) (lf 3375481)) (node (node (lf 9076653869361316282518) (lf 8265105231896812109908) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 140750642741316) (lf 140202833862871) (lf 140202833862871)) (lf 139105067180253) (lf 1144021518205829148)))) (node (node (node (node (lf 548883) (lf 1026913083346157608) (lf 548883) (lf 548883)) (node (lf 9150449853405299277976) (lf 120958292295692) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838173) (lf 129757942218856) (lf 8657838173) (lf 8657838173)) (lf 70927023726687)) (node (node (lf 1253401) (lf 1116998270033264704) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 655372) (lf 17114325167) (lf 17114325167)) (node (lf 9076870067985174806694) (lf 9445624786226239815748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244301)) (node (node (lf 1315106070263537698) (lf 9297870665461944008728) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 5436465223) (lf 1044956066809085964) (lf 5436465223) (lf 5436465223)) (lf 110621361578709332567834702) (lf 3244369)) (node (node (lf 1433773) (lf 1116985074618597416) (lf 1433773) (lf 1433773)) (node (lf 6241869851) (lf 1062971565098647566) (lf 6241869851) (lf 6241869851)) (lf 2089207) (lf 702645114081869848))) (node (node (node (lf 1597603) (lf 125355869429860) (lf 1597603) (lf 1597603)) (node (lf 68723839311931) (lf 16577495108) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 8781641055673546145818) (lf 1876069) (lf 1876069)) (lf 70927023841401)) (node (node (lf 4093878299) (lf 138551888470140) (lf 4093878299) (lf 4093878299)) (node (lf 1614019) (lf 1071941381091704844) (lf 1614019) (lf 1614019)) (node (lf 128108608659625) (lf 990900775847329862) (lf 128108608659625) (lf 128108608659625)) (lf 3277089)) (node (node (lf 3154452519) (lf 8264898035527627112476) (lf 3154452519) (lf 3154452519)) (node (lf 5839167571) (lf 13288128526) (lf 5839167571) (lf 5839167571)) (lf 62129722695761) (lf 3342687)) (node (node (lf 1466515) (lf 1135030262943416416) (lf 1466515) (lf 1466515)) (node (lf 68725718605909) (lf 107763145932836) (lf 68725718605909) (lf 68725718605909)) (lf 8389615707) (lf 1035935126880305176))) (node (node (node (lf 1646761) (lf 878304193998700596) (lf 1646761) (lf 1646761)) (node (lf 139100906021037) (lf 1112516664463523908) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132933) (lf 990895278289027114) (lf 130307766132933) (lf 130307766132933)) (lf 70926621089889)) (node (node (lf 6375596059) (lf 1117010368419266646) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 5369053196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742763) (lf 1044956066809086032) (lf 7315742763) (lf 7315742763)) (lf 3424565)) (node (node (lf 11342766245) (lf 1135017067730141212) (lf 11342766245) (lf 11342766245)) (node (lf 134155184283858) (lf 891802890870751246) (lf 134155184283858) (lf 134155184283858)) (lf 2023635) (lf 3285391)) (node (node (lf 1564857) (lf 123158725001312) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 122058407919676) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889492541) (lf 109961632899100))) (node (node (node (lf 10403111059) (lf 1026927929907249210) (lf 10403111059) (lf 10403111059)) (node (lf 4362592303) (lf 103358119657484) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616163) (lf 1153051255569743914) (lf 61029942616163) (lf 61029942616163)) (lf 141303956119745)) (node (node (lf 4362313753) (lf 1135032459752079460) (lf 4362313753) (lf 4362313753)) (node (lf 876611) (lf 1044942872669356044) (lf 876611) (lf 876611)) (node (lf 139104127590573) (lf 8707908159957497610334) (lf 139104127590573) (lf 139104127590573)) (lf 3547567)) (node (node (lf 90068884532267569981440010) (lf 1144024267119116318) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8120885333) (lf 1044942872669356046) (lf 8120885333) (lf 8120885333)) (lf 7852433461) (lf 3473785)) (node (node (lf 3825639449) (lf 9150621006130030886998) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621479638) (lf 129755660517446) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304224719069) (lf 878307491057238046)))) (node (node (node (node (lf 1138821) (lf 1116999921246863400) (lf 1138821) (lf 1138821)) (node (lf 94905178124558541550665754) (lf 122053777408012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838161) (lf 7231862351899992031258) (lf 8657838161) (lf 8657838161)) (lf 141304358985951)) (node (node (lf 85232590957989897477251082) (lf 116561655914580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8657575997) (lf 15838576652) (lf 8657575997) (lf 8657575997)) (node (lf 57731273498665) (lf 1062957271447371844) (lf 57731273498665) (lf 57731273498665)) (lf 3162383)) (node (node (lf 125905692598437) (lf 9298023787849274884120) (lf 125905692598437) (lf 125905692598437)) (node (lf 6375989319) (lf 1044957166320730124) (lf 6375989319) (lf 6375989319)) (lf 139654017663206) (lf 3227993)) (node (node (lf 12953428137) (lf 1008905284121002036) (lf 12953428137) (lf 12953428137)) (node (lf 104576584825608357357961242) (lf 1153049056546455566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034793) (lf 878294296514854936))) (node (node (node (lf 13221798021) (lf 138551552737404) (lf 13221798021) (lf 13221798021)) (node (lf 68723839311925) (lf 16577790056) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430971941) (lf 7231970443788607258660) (lf 59930430971941) (lf 59930430971941)) (lf 70927023808625)) (node (node (lf 51131384569883) (lf 1008922877850550356) (lf 51131384569883) (lf 51131384569883)) (node (lf 1613893) (lf 882795691481792524) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 1071965570347958342) (lf 136904835899561) (lf 136904835899561)) (lf 3375401)) (node (node (lf 11745419427) (lf 9150341751067296202780) (lf 11745419427) (lf 11745419427)) (node (lf 14295916691) (lf 15570108430) (lf 14295916691) (lf 14295916691)) (lf 13577380161132323242064) (lf 3457381)) (node (node (lf 11363716797751741530148) (lf 1144024268595511348) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718556701) (lf 13153894442) (lf 68725718556701) (lf 68725718556701)) (lf 16980599019) (lf 1144021517937393688))) (node (node (node (lf 221195) (lf 1008913530995081268) (lf 221195) (lf 221195)) (node (lf 139101174472877) (lf 108863664291910) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474179749) (lf 1044942872669356074) (lf 128108474179749) (lf 128108474179749)) (lf 116061638510497148659695712)) (node (node (lf 6375596047) (lf 1026943873429831776) (lf 6375596047) (lf 6375596047)) (node (lf 963880284776317062) (lf 129749620178956) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726115) (lf 1062971565098647632) (lf 15906726115) (lf 15906726115)) (lf 3408183)) (node (node (lf 12416524453) (lf 1008892085954936860) (lf 12416524453) (lf 12416524453)) (node (lf 1761367) (lf 107756703268878) (lf 1761367) (lf 1761367)) (lf 1728691) (lf 3457393)) (node (node (lf 1564851) (lf 1117018065336205412) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 140750105870396) (lf 1826911) (lf 1826911)) (lf 114852675792889672658419804) (lf 1008892087766876188))) (node (node (node (lf 1237015) (lf 1135014320964337722) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 120952453185548) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 8781532987974186729532) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1157564759124213952)) (node (node (lf 1297089473536049180) (lf 126456924340326) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1794253) (lf 108857020432396) (lf 1794253) (lf 1794253)) (lf 1067481769849749676) (lf 3260741)) (node (node (lf 130304812884133) (lf 8265006128515753967656) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120885273) (lf 990900775847247886) (lf 8120885273) (lf 8120885273)) (lf 16712114357) (lf 3391869)) (node (node (lf 8120705081) (lf 1035953266137808996) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 14898937936) (lf 1843297) (lf 1843297)) (lf 141304224522429) (lf 1026927928028200990)))) (node (node (node (node (lf 1204359) (lf 107214464712756) (lf 1204359) (lf 1204359)) (node (lf 855787295844221082) (lf 2023438) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140752589668572) (lf 8560136011600552755226) (lf 140752589668572) (lf 140752589668572)) (lf 140204578824415)) (node (node (lf 102815008776339) (lf 123158725681248) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559225) (lf 84665214124044) (lf 12953559225) (lf 12953559225)) (node (lf 66528037642341) (lf 8707854102468317904964) (lf 66528037642341) (lf 66528037642341)) (lf 3326223)) (node (node (lf 125906229436549) (lf 9150539907251877609496) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989263) (lf 1071984262045827084) (lf 6375989263) (lf 6375989263)) (lf 1144045712696983726) (lf 3195229)) (node (node (lf 105564794618024) (lf 1135009372222488634) (lf 105564794618024) (lf 105564794618024)) (node (lf 14832853147) (lf 103364428267546) (lf 14832853147) (lf 14832853147)) (lf 141303956185273) (lf 109961364463640))) (node (node (node (lf 4764852231) (lf 878307492130979886) (lf 4764852231) (lf 4764852231)) (node (lf 11658900736126696718364) (lf 98417297195044) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 107598678076773038304280612) (lf 8117450188125295378468) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023743041)) (node (node (lf 51131384569869) (lf 116561319690324) (lf 51131384569869) (lf 51131384569869)) (node (lf 125908377215173) (lf 999889283538255884) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129425576) (lf 9445723866517553774662) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522857)) (node (node (lf 15503515783) (lf 109962706780188) (lf 15503515783) (lf 15503515783)) (node (lf 1744981) (lf 738675003700232206) (lf 1744981) (lf 1744981)) (lf 1007667) (lf 3539303)) (node (node (lf 9002857885867424759972) (lf 1144024269400817728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890978005) (lf 15570108458) (lf 123709890978005) (lf 123709890978005)) (lf 16846250171) (lf 94568470110236))) (node (node (node (lf 17985282058) (lf 1135014320561684532) (lf 17985282058) (lf 17985282058)) (node (lf 139100905971869) (lf 1062970470351863900) (lf 139100905971869) (lf 139100905971869)) (node (lf 134705543946405) (lf 1044943972181000234) (lf 134705543946405) (lf 134705543946405)) (lf 141304359002337)) (node (node (lf 122056462254230) (lf 1117015865977405536) (lf 122056462254230) (lf 122056462254230)) (node (lf 128106595147973) (lf 891816085010481164) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 8707863122861712195676) (lf 1941613) (lf 1941613)) (lf 3522875)) (node (node (lf 128105521160357) (lf 1026906484464451612) (lf 128105521160357) (lf 128105521160357)) (node (lf 118211661586583) (lf 882808885621522446) (lf 118211661586583) (lf 118211661586583)) (lf 8121131109) (lf 3424627)) (node (node (lf 2023615) (lf 136352864600176) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 122058944790596) (lf 69825364418591) (lf 69825364418591)) (lf 114852675792886373586534460) (lf 107212853608476))) (node (node (node (lf 10268893331) (lf 963877535526600768) (lf 10268893331) (lf 10268893331)) (node (lf 12953575611) (lf 130849265795084) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777063) (lf 8781541995173441486908) (lf 131407277777063) (lf 131407277777063)) (lf 3195139)) (node (node (lf 2885984291) (lf 136348770959472) (lf 2885984291) (lf 2885984291)) (node (lf 1925315) (lf 1062958370958917644) (lf 1925315) (lf 1925315)) (lf 1957999) (lf 3227975)) (node (node (lf 34637770743823) (lf 109962437984296) (lf 34637770743823) (lf 34637770743823)) (node (lf 8120967193) (lf 1071965570347876366) (lf 8120967193) (lf 8120967193)) (lf 16443547861) (lf 3359103)) (node (node (lf 12953526453) (lf 16576004108) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 17180917840) (lf 6510338129) (lf 6510338129)) (lf 139104127525053) (lf 878297596123529256))))) (node (node (node (node (node (lf 286727) (lf 954870334661230632) (lf 286727) (lf 286727)) (node (lf 16711688377) (lf 108856349188108) (lf 16711688377) (lf 16711688377)) (node (lf 794717) (lf 140752253354076) (lf 794717) (lf 794717)) (lf 9335178535360133824700)) (node (node (lf 14429708439) (lf 1035935129564659776) (lf 14429708439) (lf 14429708439)) (node (lf 12819325087) (lf 12616957964) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394278) (lf 8560181070686570725444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707)) (node (node (lf 1351717) (lf 1144050657881211000) (lf 1351717) (lf 1351717)) (node (lf 14832738501) (lf 127550328799244) (lf 14832738501) (lf 14832738501)) (lf 69826572574767) (lf 3293515)) (node (node (lf 16040583343) (lf 9150611973642008690728) (lf 16040583343) (lf 16040583343)) (node (lf 6376104027) (lf 1062970465587003406) (lf 6376104027) (lf 6376104027)) (lf 974951) (lf 3539327))) (node (node (node (lf 1597579) (lf 13423370412) (lf 1597579) (lf 1597579)) (node (lf 1548349) (lf 12617932860) (lf 1548349) (lf 1548349)) (node (lf 15772459235) (lf 1071941381092147226) (lf 15772459235) (lf 15772459235)) (lf 9445881518900173848766)) (node (node (lf 8043618172539877081226) (lf 13422690371) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 999883785980035084) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028456) (lf 8707908145663846449220) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3293467)) (node (node (lf 8412526040113556504708) (lf 9150593950447406153752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1513271053890756686) (lf 344078) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 62129856913489) (lf 3211615)) (node (node (lf 1482931) (lf 1008922876307046484) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 129752707727386) (lf 16846119067) (lf 16846119067)) (lf 1153058410315186360) (lf 1008913529116033048))) (node (node (node (lf 13356032135) (lf 107214061568046) (lf 13356032135) (lf 13356032135)) (node (lf 103916399665325) (lf 1112497972765573188) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497681061) (lf 8781641061171104284708) (lf 130307497681061) (lf 130307497681061)) (lf 70926889525345)) (node (node (lf 14765490333) (lf 1026938375871692886) (lf 14765490333) (lf 14765490333)) (node (lf 1630279) (lf 103358119886860) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8781695123058330501190) (lf 1925227) (lf 1925227)) (lf 3522863)) (node (node (lf 10920940896786378440740) (lf 900825489059872796) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 134705007206597) (lf 1071941381091704846) (lf 134705007206597) (lf 134705007206597)) (lf 2007251) (lf 3244397)) (node (node (lf 516135) (lf 1144030867007455316) (lf 516135) (lf 516135)) (node (lf 139103053717661) (lf 108864268189756) (lf 139103053717661) (lf 139103053717661)) (lf 68727732019293) (lf 878304192388087836))) (node (node (node (lf 9961593105864873598986) (lf 1008908580441292858) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9298023808193998979228) (lf 84664140283916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074083391570215076) (lf 1044957166320730154) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304224751841)) (node (node (lf 4362330137) (lf 125357412712548) (lf 4362330137) (lf 4362330137)) (node (lf 745551) (lf 107757508788236) (lf 745551) (lf 745551)) (node (lf 1639378441600868458) (lf 9445777921807710224476) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440961)) (node (node (lf 10994736874783047434250) (lf 1134992876326748188) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553853078) (lf 107757508788238) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389566517) (lf 3408249)) (node (node (lf 1515577) (lf 9150548947436481200212) (lf 1515577) (lf 1515577)) (node (lf 123710025162911) (lf 13288210502) (lf 123710025162911) (lf 123710025162911)) (lf 139105067180221) (lf 878294296917508126)))) (node (node (node (node (lf 548899) (lf 1026927928699289640) (lf 548899) (lf 548899)) (node (lf 1531963) (lf 120954265763852) (lf 1531963) (lf 1531963)) (node (lf 8657838161) (lf 130857453863016) (lf 8657838161) (lf 8657838161)) (lf 115457138711704186634747966)) (node (node (lf 12349284502) (lf 1116999922857476160) (lf 12349284502) (lf 12349284502)) (node (lf 17114325151) (lf 14764703756) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 990899676335702084) (lf 1908841) (lf 1908841)) (lf 3260685)) (node (node (lf 125905424130211) (lf 8264898033328603856920) (lf 125905424130211) (lf 125905424130211)) (node (lf 6376005711) (lf 1062970465587003404) (lf 6376005711) (lf 6376005711)) (lf 110620845065368920025317422) (lf 3293521)) (node (node (lf 12953444521) (lf 837768498280611892) (lf 12953444521) (lf 12953444521)) (node (lf 6376087635) (lf 1071978764487606286) (lf 6376087635) (lf 6376087635)) (lf 2023655) (lf 878287699444989976))) (node (node (node (lf 7158066364012550996100) (lf 125357413204068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33539064504349) (lf 1466448) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930162520133) (lf 8707908122574102265882) (lf 59930162520133) (lf 59930162520133)) (lf 70927023841393)) (node (node (lf 6241361947) (lf 139651399639166) (lf 6241361947) (lf 6241361947)) (node (lf 1630403) (lf 1153006175592333324) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 999907975236288582) (lf 136904835915977) (lf 136904835915977)) (lf 3326241)) (node (node (lf 6912548903) (lf 8412471988117571960860) (lf 6912548903) (lf 6912548903)) (node (lf 6107619411) (lf 655374) (lf 6107619411) (lf 6107619411)) (lf 70926084186193) (lf 3514795)) (node (node (lf 1482805) (lf 1144024268192858158) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 11006509092) (lf 68725987057749) (lf 68725987057749)) (lf 8389615675) (lf 107212585173016))) (node (node (node (lf 900812294652477572) (lf 878307492533633076) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 106115557138589) (lf 1071964470836232243) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307766132901) (lf 1153024867290284074) (lf 130307766132901) (lf 130307766132901)) (lf 70926621089857)) (node (node (lf 2080563215) (lf 1135024766928781398) (lf 2080563215) (lf 2080563215)) (node (lf 127008023060679) (lf 120952453414924) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960491) (lf 1062970465587003472) (lf 7449960491) (lf 7449960491)) (lf 3473717)) (node (node (lf 128104447402149) (lf 1144024266984898588) (lf 128104447402149) (lf 128104447402149)) (node (lf 134154714497220) (lf 990882084149297166) (lf 134154714497220) (lf 134154714497220)) (lf 2056403) (lf 3309935)) (node (node (lf 1515687) (lf 1135030264822464608) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 127555966140476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889361469) (lf 954848892238331932))) (node (node (node (lf 14161207443) (lf 1035935129162006586) (lf 14161207443) (lf 14161207443)) (node (lf 4362592287) (lf 107756703039500) (lf 4362592287) (lf 4362592287)) (node (lf 57731273482311) (lf 7305793462074738245692) (lf 57731273482311) (lf 57731273482311)) (lf 1157564759124410592)) (node (node (lf 6510092317) (lf 1135032463510175844) (lf 6510092317) (lf 6510092317)) (node (lf 876635) (lf 1062957271447273484) (lf 876635) (lf 876635)) (node (lf 130307497500845) (lf 8781695136252470034526) (lf 130307497500845) (lf 130307497500845)) (lf 3178821)) (node (node (lf 12684992677) (lf 8486511167091189219358) (lf 12684992677) (lf 12684992677)) (node (lf 5839167513) (lf 1062957271447273486) (lf 5839167513) (lf 5839167513)) (lf 16980582645) (lf 3539321)) (node (node (lf 8120639541) (lf 1117015860944175200) (lf 8120639541) (lf 8120639541)) (node (lf 1008928926708973726) (lf 130855172161606) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304224719037) (lf 109961767116830)))) (node (node (node (node (lf 1204357) (lf 1135014319756378152) (lf 1204357) (lf 1204357)) (node (lf 138001528627387) (lf 135805256138764) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490653) (lf 738675006653104154) (lf 141302345490653) (lf 141302345490653)) (lf 141304358887647)) (node (node (lf 85232590957988797898440714) (lf 117661167542358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705601592) (lf 15972810764) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642343) (lf 1071964470836330564) (lf 66528037642343) (lf 66528037642343)) (lf 3211535)) (node (node (lf 125906229469349) (lf 1144024266716463128) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449731143) (lf 1062971565098647564) (lf 7449731143) (lf 7449731143)) (lf 131407344877742) (lf 3440987)) (node (node (lf 1417385) (lf 1135006073687605300) (lf 1417385) (lf 1417385)) (node (lf 14967087323) (lf 1071986461069115406) (lf 14967087323) (lf 14967087323)) (lf 8121032761) (lf 107213927677976))) (node (node (node (lf 1105927) (lf 139651064365182) (lf 1105927) (lf 1105927)) (node (lf 68723839311901) (lf 16577822828) (lf 68723839311901) (lf 68723839311901)) (node (lf 57731139018789) (lf 7305757420083579682852) (lf 57731139018789) (lf 57731139018789)) (lf 70927023808609)) (node (node (lf 4093878285) (lf 1026937272601968724) (lf 4093878285) (lf 4093878285)) (node (lf 1459221260487139394) (lf 891802890870751244) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108474212521) (lf 1153030364848586822) (lf 128108474212521) (lf 128108474212521)) (lf 3408169)) (node (node (lf 15503515811) (lf 810742501396086812) (lf 15503515811) (lf 15503515811)) (node (lf 14698602707) (lf 15838576654) (lf 14698602707) (lf 14698602707)) (lf 13577380161132323209296) (lf 3359079)) (node (node (lf 103916265447589) (lf 1144024268998164538) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839366271999406669852) (lf 655402) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980599003) (lf 711654512359882780))) (node (node (node (lf 352267) (lf 1026919680415924276) (lf 352267) (lf 352267)) (node (lf 139101174472861) (lf 127555362160720) (lf 139101174472861) (lf 139101174472861)) (node (lf 134706081079493) (lf 1071964470836232234) (lf 134706081079493) (lf 134706081079493)) (lf 116061638510497148122693696)) (node (node (lf 52228882915343) (lf 123154631360608) (lf 52228882915343) (lf 52228882915343)) (node (lf 1035937878814244998) (lf 130849266024460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16846266603) (lf 1071978764487606352) (lf 16846266603) (lf 16846266603)) (lf 3424567)) (node (node (lf 1384613) (lf 9150593952646429409308) (lf 1384613) (lf 1384613)) (node (lf 5839151175) (lf 120952453414926) (lf 5839151175) (lf 5839151175)) (lf 9224480056518695862450) (lf 3482023)) (node (node (lf 1466519) (lf 1144039663100477540) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 108864805060676) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792889672658419772) (lf 1008913529384468508))) (node (node (node (lf 5838675991) (lf 1144021520219095098) (lf 5838675991) (lf 5838675991)) (node (lf 4228243487) (lf 122052099031052) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777123) (lf 9445615774628938547260) (lf 131407277777123) (lf 131407277777123)) (lf 1157564758855778496)) (node (node (lf 1297089473536049176) (lf 1117019164512288870) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1925325) (lf 990900775847247884) (lf 1925325) (lf 1925325)) (lf 1135037413930401964) (lf 3293509)) (node (node (lf 129754989961380) (lf 1008916278968844328) (lf 129754989961380) (lf 129754989961380)) (node (lf 8120967253) (lf 999907975236206606) (lf 8120967253) (lf 8120967253)) (lf 16980549861) (lf 3416479)) (node (node (lf 3825541145) (lf 9150621013826612281444) (lf 3825541145) (lf 3825541145)) (node (lf 6510338141) (lf 15570108496) (lf 6510338141) (lf 6510338141)) (lf 139104664527069) (lf 107212987826206)))) (node (node (node (node (lf 1335431) (lf 102266125246522) (lf 1335431) (lf 1335431)) (node (lf 1126004373065261234) (lf 12013142030) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17181712606) (lf 882790194729222170) (lf 17181712606) (lf 17181712606)) (lf 140204578824383)) (node (node (lf 6862900449933387776138) (lf 125357748478052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197728441) (lf 846761396367736844) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129454227497) (lf 8781641078763290329156) (lf 62129454227497) (lf 62129454227497)) (lf 3391763)) (node (node (lf 6641602578041397330052) (lf 8265105198911463276568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731087) (lf 1153049056546455564) (lf 7449731087) (lf 7449731087)) (lf 62129856946281) (lf 3277149)) (node (node (lf 434227) (lf 109964049088576) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 107762474844186) (lf 14967070931) (lf 14967070931)) (lf 1153058410315284712) (lf 109964250251288))) (node (node (node (lf 1237127) (lf 109964250431534) (lf 1237127) (lf 1237127)) (node (lf 106115557187765) (lf 882808885621522483) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307766132963) (lf 8707745998485074772004) (lf 130307766132963) (lf 130307766132963)) (lf 70927023611969)) (node (node (lf 121508719730843) (lf 1117009268907638868) (lf 121508719730843) (lf 121508719730843)) (node (lf 7822338331541218279556) (lf 1044925280483049484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1049465172316979368) (lf 8560289158177139441734) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3162411)) (node (node (lf 8486285992611741450374) (lf 954857689472204828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5704933445) (lf 846761396367736846) (lf 5704933445) (lf 5704933445)) (lf 111830139851395718072385586) (lf 3228009)) (node (node (lf 1098981675520925874) (lf 8486511185782886891584) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123709890928845) (lf 15838576682) (lf 123709890928845) (lf 123709890928845)) (lf 16846119099) (lf 107213927710748))) (node (node (node (lf 147336437276682) (lf 1144021519816441908) (lf 147336437276682) (lf 147336437276682)) (node (lf 139100905906333) (lf 1071977665580089436) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074085041039229124) (lf 127550328799274) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141304359002305)) (node (node (lf 122058542669978) (lf 1135030264486920288) (lf 122058542669978) (lf 122058542669978)) (node (lf 13490512069) (lf 990895278289027084) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930667) (lf 8781650099156684619868) (lf 68727060930667) (lf 68727060930667)) (lf 3309885)) (node (node (lf 15637749925) (lf 9150611967044938924060) (lf 15637749925) (lf 15637749925)) (node (lf 122609976533143) (lf 990895278289027086) (lf 122609976533143) (lf 122609976533143)) (lf 8121131093) (lf 3506547)) (node (node (lf 1368215) (lf 139651399532656) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 127556503011396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224768237) (lf 1116978478823964700))) (node (node (node (lf 10671562903) (lf 1008911878976176192) (lf 10671562903) (lf 10671562903)) (node (lf 12953575599) (lf 140746078404620) (lf 12953575599) (lf 12953575599)) (node (lf 128108608413863) (lf 8707854098070271393852) (lf 128108608413863) (lf 128108608413863)) (lf 3227907)) (node (node (lf 6644129827) (lf 136352529055856) (lf 6644129827) (lf 6644129827)) (node (lf 1925339) (lf 1071965570347876364) (lf 1925339) (lf 1925339)) (lf 69826572574827) (lf 3260743)) (node (node (lf 61026049810447) (lf 1117002670025932840) (lf 61026049810447) (lf 61026049810447)) (node (lf 1549291054145634328) (lf 127550328799246) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16443547829) (lf 3383707)) (node (node (lf 12416622761) (lf 1466380) (lf 12416622761) (lf 12416622761)) (node (lf 8657838175) (lf 122060555403356) (lf 8657838175) (lf 8657838175)) (lf 9445872513900345131228) (lf 878300894658461736))))) (node (node (node (node (node (lf 548871) (lf 963877533915988008) (lf 548871) (lf 548871)) (node (lf 16711622825) (lf 108859637678092) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313297) (lf 129757271130206) (lf 70925010313297) (lf 70925010313297)) (lf 9445872510601273245884)) (node (node (lf 14429642887) (lf 105562445316160) (lf 14429642887) (lf 14429642887)) (node (lf 17114325179) (lf 13153894412) (lf 17114325179) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 8707755023276515573828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178765)) (node (node (lf 55528894308389) (lf 1144052856904466556) (lf 55528894308389) (lf 55528894308389)) (node (lf 15906480325) (lf 130849266335756) (lf 15906480325) (lf 15906480325)) (lf 69826438324271) (lf 3178833)) (node (node (lf 130854635823270) (lf 1035920280788975656) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241869907) (lf 1071977664975962126) (lf 6241869907) (lf 6241869907)) (lf 974935) (lf 3309953))) (node (node (node (lf 1335443) (lf 116561320181844) (lf 1335443) (lf 1335443)) (node (lf 35738222026805) (lf 16577429564) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 1153006175592775706) (lf 15504007331) (lf 15504007331)) (lf 9408965512754617893054)) (node (node (lf 1286173) (lf 13423370352) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 1044919782924828684) (lf 565315) (lf 565315)) (node (lf 136904835916005) (lf 8781695121958818873412) (lf 136904835916005) (lf 136904835916005)) (lf 3178785)) (node (node (lf 8412526040113757855876) (lf 1134990677303492632) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1513271053890756686) (lf 12616957966) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084202577) (lf 3277151)) (node (node (lf 1532083) (lf 1135023665873649748) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 140747824168986) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056315) (lf 1026904287253135384))) (node (node (node (lf 1384601) (lf 1116999921649516590) (lf 1384601) (lf 1384601)) (node (lf 139100906021045) (lf 107764152664132) (lf 139100906021045) (lf 139100906021045)) (node (lf 125909316706469) (lf 8781650068370359042084) (lf 125909316706469) (lf 125909316706469)) (lf 70926889525313)) (node (node (lf 1302559) (lf 1035945575126450262) (lf 1302559) (lf 1302559)) (node (lf 12027736550504854511682) (lf 107756703268876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449976939) (lf 8781713137456840015942) (lf 7449976939) (lf 7449976939)) (lf 3375413)) (node (node (lf 1333122668064743462) (lf 109961632677916) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1098999269653364932) (lf 846766893925957646) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007219) (lf 3260781)) (node (node (lf 93696104730989123072213014) (lf 1144031966519083094) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 12617121852) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889558125) (lf 864776899690758172))) (node (node (node (lf 1204243) (lf 1008913531397734458) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 90162369511436) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 1071978764487606314) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304224751809)) (node (node (lf 6509813785) (lf 1117018061242564708) (lf 6509813785) (lf 6509813785)) (node (lf 876623) (lf 990899676335603724) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 8781713149551467921500) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473729)) (node (node (lf 10994736881380318601226) (lf 9298275991627431346204) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 9076798001593970114710) (lf 990899676335603726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852564565) (lf 3424633)) (node (node (lf 4362543157) (lf 9150593983432754987092) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 120959567364166) (lf 140202833862815) (lf 140202833862815)) (lf 139105067049149) (lf 837756401438113822)))) (node (node (node (node (lf 9518817198302440800262) (lf 1035935127954047016) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 33539064422427) (lf 135804450734092) (lf 33539064422427) (lf 33539064422427)) (node (lf 794705) (lf 130857722298476) (lf 794705) (lf 794705)) (lf 115457138711704186634616894)) (node (node (lf 85231410240267290920763402) (lf 1135014321366990912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 14898937868) (lf 1581121) (lf 1581121)) (node (lf 62129454243941) (lf 999906875724660804) (lf 62129454243941) (lf 62129454243941)) (lf 3293453)) (node (node (lf 125906229436579) (lf 810731503327019032) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449747535) (lf 1071977664975962124) (lf 7449747535) (lf 7449747535)) (lf 110621361578709332567638062) (lf 3342673)) (node (node (lf 1433769) (lf 864790096044884020) (lf 1433769) (lf 1433769)) (node (lf 8255168603) (lf 1062977062656868366) (lf 8255168603) (lf 8255168603)) (lf 2023639) (lf 711652313336627224))) (node (node (node (lf 1351813) (lf 13087637616) (lf 1351813) (lf 1351813)) (node (lf 68723570860085) (lf 2023504) (lf 68723570860085) (lf 68723570860085)) (node (lf 64328745951333) (lf 882795691481841700) (lf 64328745951333) (lf 64328745951333)) (lf 70927023841377)) (node (node (lf 33537051025421) (lf 139651400097918) (lf 33537051025421) (lf 33537051025421)) (node (lf 1728707) (lf 90162772344844) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 1044943972181082182) (lf 136904835915945) (lf 136904835915945)) (lf 3227941)) (node (node (lf 6912598055) (lf 8486258964412544385052) (lf 6912598055) (lf 6912598055)) (node (lf 14430150867) (lf 14764703758) (lf 14430150867) (lf 14430150867)) (lf 70926084153425) (lf 3375461)) (node (node (lf 93091568025198314593337380) (lf 1008916279774150708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555767837) (lf 120957285662756) (lf 53332555767837) (lf 53332555767837)) (lf 8523833403) (lf 1116999920173121560))) (node (node (node (lf 106507) (lf 109964250480692) (lf 106507) (lf 106507)) (node (lf 139101174472885) (lf 1071964475467087940) (lf 139101174472885) (lf 139101174472885)) (node (lf 134705812644037) (lf 891820483057057834) (lf 134705812644037) (lf 134705812644037)) (lf 70926620958785)) (node (node (lf 6375596055) (lf 1144031966183538774) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044231) (lf 122052099260428) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255266859) (lf 1071977664975962192) (lf 8255266859) (lf 8255266859)) (lf 3522869)) (node (node (lf 1384615) (lf 8265096193911231774748) (lf 1384615) (lf 1384615)) (node (lf 1098999269653364932) (lf 1071946878649925646) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056371) (lf 3375473)) (node (node (lf 1515671) (lf 1144037464077221984) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 129754989428796) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 68727329366109) (lf 954870333855924252))) (node (node (node (lf 14161240211) (lf 107214866874426) (lf 14161240211) (lf 14161240211)) (node (lf 8523358271) (lf 108856348885004) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 8117450201319434911804) (lf 61029942616135) (lf 61029942616135)) (lf 1157564759124410560)) (node (node (lf 6510092313) (lf 1144039659006836836) (lf 6510092313) (lf 6510092313)) (node (lf 12175328519692063621130) (lf 1071964470836232204) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135037413930598604) (lf 8781713150650979549278) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195205)) (node (node (lf 15906218149) (lf 1008893185466564638) (lf 15906218149) (lf 15906218149)) (node (lf 8120967255) (lf 1071964470836232206) (lf 8120967255) (lf 8120967255)) (lf 16712114405) (lf 3187075)) (node (node (lf 4362543145) (lf 1135030259722092640) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621479582) (lf 140750776959046) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304224653533) (lf 1008893187278503966)))) (node (node (node (node (lf 1335429) (lf 1144021519011135528) (lf 1335429) (lf 1335429)) (node (lf 138001394393243) (lf 135805524606988) (lf 138001394393243) (lf 138001394393243)) (node (lf 140752589668572) (lf 84667764391962) (lf 140752589668572) (lf 140752589668572)) (lf 141304358887615)) (node (node (lf 102815008792731) (lf 123158725222496) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575613) (lf 17180917772) (lf 12953575613) (lf 12953575613)) (node (lf 62129454243881) (lf 1153029265336959044) (lf 62129454243881) (lf 62129454243881)) (lf 3244303)) (node (node (lf 125905424130181) (lf 7896161310237346398232) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302181903) (lf 1071978764487606284) (lf 5302181903) (lf 5302181903)) (lf 139654017663150) (lf 3490139)) (node (node (lf 1581229) (lf 864793394579767354) (lf 1581229) (lf 1581229)) (node (lf 14832853203) (lf 1153051255569743886) (lf 14832853203) (lf 14832853203)) (lf 113643749955258445950943288) (lf 864774700667502616))) (node (node (node (lf 1543626759) (lf 878300895061114926) (lf 1543626759) (lf 1543626759)) (node (lf 68723570810909) (lf 15972810803) (lf 68723570810909) (lf 68723570810909)) (node (lf 64328745918533) (lf 8117414159328276348964) (lf 64328745918533) (lf 64328745918533)) (lf 70927023808577)) (node (node (lf 6241361933) (lf 1026937276360065108) (lf 6241361933) (lf 6241361933)) (node (lf 178126521409602) (lf 90165322481676) (lf 178126521409602) (lf 178126521409602)) (node (lf 136904835670185) (lf 8560280150977884684358) (lf 136904835670185) (lf 136904835670185)) (lf 3424553)) (node (node (lf 11745419399) (lf 837764099160358940) (lf 11745419399) (lf 11745419399)) (node (lf 14430134419) (lf 15972810766) (lf 14430134419) (lf 14430134419)) (lf 1007733) (lf 3408231)) (node (node (lf 134702859460773) (lf 1008916280579457088) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441861148) (lf 14764703786) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980598971) (lf 878288799225069596))) (node (node (node (lf 1269899) (lf 107214464221236) (lf 1269899) (lf 1269899)) (node (lf 103915996946589) (lf 135805256138832) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079461) (lf 1153029265336860714) (lf 134706081079461) (lf 134706081079461)) (lf 116061638510494949099438144)) (node (node (lf 122608365592731) (lf 123158389456992) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486466154191170060422) (lf 140746078633996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943843) (lf 1153043558988234832) (lf 16040943843) (lf 16040943843)) (lf 3359035)) (node (node (lf 15637749925) (lf 9298167905236374257692) (lf 15637749925) (lf 15637749925)) (node (lf 6376054855) (lf 127550328487950) (lf 6376054855) (lf 6376054855)) (lf 2007157) (lf 3359091)) (node (node (lf 1564839) (lf 126457259884646) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 13153992772) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792889672658288700) (lf 1026906486276390940))) (node (node (node (lf 2080563219) (lf 109964250579008) (lf 2080563219) (lf 2080563219)) (node (lf 8523341871) (lf 127550328258572) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643271) (lf 8117459208518689669180) (lf 128108608643271) (lf 128108608643271)) (lf 1157563659344150720)) (node (node (lf 1297089473536032792) (lf 1135033563021803622) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1679499) (lf 999907975236206604) (lf 1679499) (lf 1679499)) (lf 9298226494919463764140) (lf 3342661)) (node (node (lf 1433647) (lf 1026930677478359080) (lf 1433647) (lf 1433647)) (node (lf 6510256153) (lf 1044943972181000206) (lf 6510256153) (lf 6510256153)) (lf 16980549845) (lf 3441021)) (node (node (lf 8120639529) (lf 1117018059967430756) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 15838576720) (lf 53332690051153) (lf 53332690051153)) (lf 139104664527037) (lf 1135014319085289502)))) (node (node (node (node (lf 1597575) (lf 107214867365946) (lf 1597575) (lf 1597575)) (node (lf 9224227824150620029082) (lf 135805256138766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17181712604) (lf 8117450182627737239578) (lf 17181712604) (lf 17181712604)) (lf 140203773386943)) (node (node (lf 8043492070650799079562) (lf 125357748936804) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17248559293) (lf 882790193923571724) (lf 17248559293) (lf 17248559293)) (node (lf 66527500738601) (lf 8560289157077627813956) (lf 66527500738601) (lf 66527500738601)) (lf 3162395)) (node (node (lf 8412526040113757855906) (lf 9150548914451132366872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1513271053890756686) (lf 1071986461069115404) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084202605) (lf 3293533)) (node (node (lf 483379) (lf 1135012670757371968) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 10335420442) (lf 16846151899) (lf 16846151899)) (lf 9445854497302812360888) (lf 954870333587488792))) (node (node (node (lf 1368199) (lf 1026916381881040942) (lf 1368199) (lf 1368199)) (node (lf 106115557187757) (lf 882808893070671932) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108474425541) (lf 8781541981979301953572) (lf 128108474425541) (lf 128108474425541)) (lf 70926889590897)) (node (node (lf 12617752730) (lf 1135023667417153620) (lf 12617752730) (lf 12617752730)) (node (lf 8412634141899923931268) (lf 1062939679260966924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150634525732254580904) (lf 8707863110767084290118) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195179)) (node (node (lf 1384489) (lf 1008900885000749084) (lf 1384489) (lf 1384489)) (node (lf 6241820741) (lf 882790193923571726) (lf 6241820741) (lf 6241820741)) (lf 2023669) (lf 3309929)) (node (node (lf 1098979476296319140) (lf 1008911877164236864) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218709) (lf 15972810794) (lf 139103322218709) (lf 139103322218709)) (lf 9372081034554964132026) (lf 810733704162213916))) (node (node (node (lf 9961448981879698046982) (lf 878307492936286266) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7084401006900703232156) (lf 1071978765091717214) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074085041039229092) (lf 999920069864292394) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304358969569)) (node (node (lf 122058542669974) (lf 1144037463741677664) (lf 122058542669974) (lf 122058542669974)) (node (lf 15638012103) (lf 1044938474622779404) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930661) (lf 9445732885811436437596) (lf 68727060930661) (lf 68727060930661)) (lf 3350935)) (node (node (lf 1515689) (lf 1035913683719208988) (lf 1515689) (lf 1515689)) (node (lf 1108007568553951430) (lf 1044938474622779406) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121131061) (lf 3539315)) (node (node (lf 2023591) (lf 1144050658216755320) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664121374) (lf 129755526299716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768221) (lf 1116999920441557020))) (node (node (node (lf 10268893319) (lf 1008913531800387648) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 10334978060) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 8781641074365243818044) (lf 131407143526599) (lf 131407143526599)) (lf 3252619)) (node (node (lf 11208532131) (lf 138551552344176) (lf 11208532131) (lf 11208532131)) (node (lf 1794187) (lf 1153030364848504844) (lf 1794187) (lf 1794187)) (lf 62129856929839) (lf 3342663)) (node (node (lf 61027123585039) (lf 1144024267790204968) (lf 61027123585039) (lf 61027123585039)) (node (lf 12691900407449786155032) (lf 129749620490254) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 16443416757) (lf 3408255)) (node (node (lf 12416622745) (lf 2023436) (lf 12416622745) (lf 12416622745)) (node (lf 6510338129) (lf 127558113624156) (lf 6510338129) (lf 6510338129)) (lf 9445872513900345131196) (lf 878304193193394216))))))
set_option maxRecDepth 524288 in
private def p22432 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf2312c58b0c4901c60d58070837b06940de44878b1a121a4c5c58d1315122e2c6848a890716342414cf98b1a33e2242c58d09090b5e15682d685a70ab41694429856210a2161c2ab05850b0615582c0857f0aac15f41038352040a0b0c58f02c10d7e2c7835e86cf163c1b343618b1e0d821b2c58f06c934be1558dca93d712cc697474b8b0227aa393c74b0e4d373623b85549b9700cc182834508b60b0a1cbc399072d1d36394874c9a7710fc22785548cff10e433f403f807a00fa02cc04f00b100fe01f81e299ab34ec0a1491f923e138a02cc0590d231a4436f870f0645049e2e883b6823f056c0f14017824e005c08f4397872e155218cc31906260c5466a4aa1816a2a82350c7710d41354e2cc8676953b354c54e80ad15b91a263b886889b670abc1814c75855600cc15f471d98de172463a421f834e087a379c71d0e961bca35ecdb30d79372605a80ab01722a8a3a3c2e705ca17443a34dc785ca17346e2c40b076d1ce63b487389b870cbc2aa47478e8e13923acc7590a79370600e8120954302ac5504dbf8856138a6dec4310cfd36ee30d85549b731c6c38447438e861dc43844d878d221b7c3878d869b6f0cfc6b64db5868a0d0c6d64d718b1e35c26d9c76f0dd908760d3821c9b6308240f146ad8dbe1ab26d7c3031b5b136426b855486333304659831919593306187830d198136ae01483029b53185428b4da78b6e08726d2c2b10aa9368e69187409b431b7c3484d9f8c22145a355c74b0d551c6e3b8871a86c7163c1b14d9d881e0ca23a3c7471a360eda6ccc3950c2a36626cdc3951b3310541f74d97881a0ca26cac58f0b160fc26c9c4790a291a8e3a586a29b2310045394d8f806201322f6c5e10bda15526c6c04105ba0b526c5c91506f6277a66fc2f105ee335e0d581a900591d26394874909c9334623c82db05a9100e387872106420b941da43fd87fa100c1fd840119bd100e1fe8cd107ea335a1fec3fd081a100c6644d89825a33ca6c3c4090651361639487489b0700cc1604d8185fa0fb26bfc08306c1351e2c582871a8d188e2c586229afb16a42c1862d0a0a18326bdc1a503fe06f26bcc0fb0d5d35de1538321056e352637787089a23016c190887d8d221b7c38745a18b1216821a8c58906a11fbe3b887428fd3162468847a39a9206c23cbc2091a211e3e3c7887d0fde1e8a3c7c7e90f1e1e5a3f4c0ef0fd1084e0cf82129aeb015c3bec1cf039603623bdc77d0ef50e461c880d501211bbe3b886ee9ae71be43a04d6d854e35b402c4351896e0d426b8c085065e0d8a6b7c2a700b635b615b86f78d221b7c37b46978df61d8434b4d6b8e461dbc38346e98dd21bac3bc46cb8ed21b2a36bc77d0dad1e3e074878e8fdf039407787ee9ad302c45ce4d678262121a6b2ca8701522e726afc43d0aa9350e06e81b091f716241038d4291ab1624259859e91170a2c28a48879116235447d864f110d222e4458d5f0c9621f26afc64d0c9e2352367c2871abd1a0e34186ce836306740d84d63834a093c0fd8579037935866ab81468d731d5435c4d3f87ce34fa6afc057034e16e41114d5d8dca1d9e3b487669ab715d430047e981ce1fa20e0c1a5038135662d885fe9aaf1ae43aa876a9aab06940fd81bc973702a45cd40dd8d921d9206dc0db03b203726a9cb9b01622f226a8c5790c01353e34186e89a9b16242b78d4b039a167a3abc5890ae608042cf46858d0a1d5c29e4d4b8846121a6a4c6e30d931dd43644d478b72188a368c6850da2071a35bc7690d6d1cd63be87349a8b2ebc2038bac9a8715b42cf47538eaa1d4a6a0c5b10aa923662d885fd02e21802445c88b0ca2236269fc08903c533ee0d38cfa9a7b069c2c585b90aa906ee0d281ba837f06940df4211833e084267dc5b919f534ee39a877d0d6534e626584e49a6f16c43104d3581fe04f2303c39b013d06e60d281b88c07181c2a086029a67069c2db82209a63163c040832f06c134be2c4856f1235086e0d3821a924b16244924d2d8aee1812686c1c71a1a1b8248ec589123934ae2c68135084e1212233c5410a9a0d2a230c4610a86119a694c33f165d249610385710b451cfe150829903c51a06340873e923f1d14378c7610de1169610285a485ab0ab416a45458b120d4610385a486930d242a28350891304c4244491b840e168a48cc9191236247c1b489249a4f08242d2491d8412168a48cc917123a0dac48c491786de0dd448b4d258ade16720b2c05502c9348e3b786bc9a430a9c21882b88cff016c345867f0de20ae268fc1fb054534763468d1b8e961c7268cc2a708720ae2360c6810d81345e26883028d631ca43584d15873a155235fc7710d7d341668286be9a270e8418146af8d5e016e027805a9a2315b42d0406380a2018a37cc76f0df1343e0e386c71a1b1df43684d0b8d7a1dbc3434d098076018a67ec28d0b6233f2683c6870d271dbc349469f8ede1a7a682c7710d29340e3a487290d1d1abe084868b0ec21aba680c43309c533fe1d685630bad33f62c583e70cb6188a67dc2870445087e14385b9043d045e0868117005927e62c58511131704e42454989931627e424e89889317123c249898a99f304c42424cf7891e108421d416181020d820a8c16102a2078a4f5c5850b0e27aa67ac1e7044e0a52679c42108e524460f381f11221) (ReplayFast.packedGroup 6 0x25ec4be849b12ed3b26263830f0d393b1e06383ec9a3b34741da4ec5870a0c341774e6180aa39821e5c68b0d121bc438482b706420cec1f983ca87a300ec16543cb87960bcc1e846f3856e1bcc1da4ec390fa0c92760c4cb02d13afe200833f1aed246e6a482b689f312dc48d44f189e20bd427c45b587420282099c02d19ae04cc0f145b38b6616d41814ebd84ee183275dc2df00821dca75cc2ab060a0c0a492c9eb124a0b0273dc4331cf53ade2d8865b0bf9152e2d4860c8a7f14fc2a5834c9d6b096c6bd4eb38af235ea758c31106463a340314eaf89a213d2756c5b10c453aae1ca83029d530c3c29283229d4f3a346844ea58c2a1462751ccc10a4a3a043af4ea1880e149c18f4167841a059a74fc6b90d991ad60a186b508753a7617e84f28e4705dc68446b58e461ad274dc5811aba0a5274cc4150d453a5e7498e9590fa3a1a749c0b700b93a462c484ba9d1f1354269834506861552746c69b0e1d3a2e34e87069d1303240304e8788120c82742c707063d100e20484029d0717bc1e34e3f88b238fa084c68f0d0e1ac437c82cb092e123c0844e818df61c2a73fc87d00b939f66dc83b89cf7138c681805a9cf31d7c73bc87d00b539d621182d49ce70ab46d74e718d26399a737c3a101bd39b626885169cc715f47314e6b873e0e747284e6989961a72733c03b062e0182732c69b1c55398e08c81ba9cc3132c1774e1d85c2387272fc3dd06a60b4a72ec4cb02c938860518e21013d396e3798dd69cb307b42c04e5782fa342235ec6bd0571395639485d49ca70cbc1a543a3874a0e8c728c44308aa1552727c3530c2a0fc2682c17d1b6e34146844e4d826a109c0814e4b810a0d92724c2830439391e1b680f09c8b0cdc1b14e4386b20ce236dc10f005914f610986db0a79390626681649c3f0c1c70f4cc1862a330271fc16f002d33560968cd50e791a661c580c90d32024271ec01d024538ee36886b3028d38e66d68d129bdf132c6f781689c6f0fc41f68e358c2a107a719cd0500c938c61ad83389a2f0ab468b4e2f805e05540264e2d808a078a715c31b01a60182714c2850439389e02b830909a2344c1588dfe9c4b00ec18b80c90152341e68380609c471344689c0571a25388614286ea9c3f11646fd46f78dee0172704c5731c113876183844b1b95386e21a8e1980b61bde37b82b89c2f135426985549c2b15fc0dd4e13823a048422b81bc9c230b2c0bb84690a29383e1ab82c89b6f133407d8db69c1b0aac18383029be30c1c6f84d9389a2364a705c10108ee10a2704c2010b41381e01381209c0b08040de4e0385961a5c6844e01874615526ffc30909de36ce2fa85e3072e36cc2aa4dfd85061baa6fdc4d102de13ca6fcc5e90aa937de1848df58bde13ba3b7c68f0d0e1b04349876e9be70c1c16e8df188b2372a6f7cd231bdb1a1c02e4deb806611641614d079a0e01726f4c2870b72189a6afc4491abd379e21184849bcb19643004de38afe35ea6ebc3851bad37866d0805c9bbf0adc37c86ec9bbb10d415c4727889a13ca37ec3dd0e4e1bf2351c61507d51a66351869900c1376e07d81649bb311e41684dd787ea0ed26eac2bd1ba715ec22f4dd1808200b26e3cd3105a511d608084749b7b1644045837e9b6f05f40b24da7867e0ada6cfc4e51b130bb41db4d6d888e116c2aa4cf58ade129c211845e99e7071c3c04cc188de0b2a48bc3570ee111d6220847508511e1e02482d281ab16e4143821c80a703540298775800601823b9c47905a9053e0a7815f03c51dc601d82c88edf018c00281648ed30c146e5476186a60b223afc30b06451d760278db68eb70a9c6de4759809e35b233fc2a70cfd1d5605c8dc6872313646cf405380a60e4239ec5851b111cb61bd891682d301540b445978b0a33ca239c58508e50ade15382b682d701540b5416780aa059a15ac2a705690ae615382b88b0316042cb460f8b06183a306c5830c19023e029808e812b014c04a409380a6024a163c2a9058d0b2e15482ca8123014c048406580a201920d7c19d035d06ce0ce81b280bf014402f406180a20182164c2a905911c061348cf480bb013c02e46eb834e369a18cc3190616330236dc6eb0db51b1637586c48d771bac35d46df8ed21c020e3c769038d1a6e36f869a85df1dc4177400f8ee2003a1c9c72d07251cce3aa87328e631dd43ac40698eea01a2394c7750ee51c8e3ba87308db31dd436c47178e521e1a36ec7290db919f63b0867c8e2b1d8439e47138ec21c4a37dc7610df51a763b7869c8cf31dbc33c47058ede1c8a29ec75f0a791c0e3ae853c8e031d6c29e43938e2e0e4a36ac71507250bbe38182ee8da71c14177469d8e020bba0e3c6d5038d19ee36981c680d31a74034400f8cf6003a33ec67d001d19e633c800e9b9f015c06d4d09862e01446844dcb80620afa3cbc5890f2d35f613b8d7c9acf16346b34d7f866e35fa69bc58b1a6d235610388d49b070aac6c14d4d894e35326a5c58d1a95181e02b86069a4f16246934d258b1234922d2c5890b49246e2c4891a8913163424440a180ae028204ec0570139028e02b80a2814b015c05242d9855a0b62168c2ad05a124460f989108447069c1114221834e0882313c58b0c4d18862c58620813f015c04f4339855e0ce22d1c5890b45167e2c4859e8b3b16242ce42bd8556)) (q (ReplayFast.packedGroup 6 0x65c440878511d63d1443486e7044a089c1148f5f10aa1f5c0b78e090af23ad46968f5d11cd1b9e0cb8881031620fc1358195101607bc47186cb11a2227447384a10c9a0a5437386e509b61adc7b8489d91a21e1447581971102065440581ef11c6062c41f86cb0046004c2b68e090b3a048c246817509b61b9c31d889d11dd1b9e1358295189a2d84373817d19ff1d4c29848d18f0a23ac0cb8881031620fc13588e3032a202c365830104b2215446888e7113a23bc28b863b0a0a3042468c1ef0942157c3268e9a913b1b2c180856d0fd216740e58d370a2a12b444e4785832e22040c5883f04d6065440581ef11c61b2c18082f70b82191c2778785052a1b9437086e30ece1dec3948f771afa239c4778e090d9e3d1c79a81748f0b0c0417b85c109de065c4408195101607bc471818b107e1b2c112822b046621a442a86cf1c1223bc4738d7d1e563dc2365c6291ede1b2c43486cf11de20ac7a288eb032a065c0c5880b110220fc471866f03de04ac1378d7d0f021e1435b8d4f1ee608940ba8f69020a12340a146cb8d9622040cb882a8d971b2c41548b580ae3d623d3c57109f11b2e4718f6f0f4e3acc7a986e50d6e1b2c0ba81051e8e06540c5880b107e07bc0958f710286239c2468f388d973dbc3d38eb31ea61b9436587670d6e3dd447585ad0dc61ca431481950316202c41f81ef02563ddc473865f11a233fc45a85711ef6123479b88550aca3de27bdc6b7028d3de62eb83b10fae095c0d888549eef156425085809eeb18a432c88e703e63dc412c88550ef212840ca880a9ee305d408281950316202c41f84a11edb04ac0a14eb3844a08ac11388eb10aa196c32c8eb311a23db44734f5384d218a47b947a784d218a44778f530f0a353c3d387d704523dca3d3c2690c521e9c4688f7111d608ac7b9c195052a07bc4054f7184ba0f0c7b847a7851e3dbc1f9867304ba05d47b88f47078a3acc45a83770f4d3d4e7a9818b107d3dbe02b830105ee13bc2f88d3310d217bc7b788811ee3015c06187d704522a727b7c30105ee065c2794f6d86f61e9a7b5c6e90ba93da602b821b0442072c2a085a29ecf157c0d74f6583f63d8e2bc81ba9ec3199c10287e89ebf089c42a8579044e070442a4f5d8f4e0de445a4f5b8786107a79ac869044a215402b88eb04c615942d68f349eb3299c0648a989eaf008c0098f5582aa04827a9c5050c7616bc75e4f518b52183a7a7c28304453d3614185169e97008c0098f499c12151409148d98ada23627a3c023002604940ca81229e8b015c1258d329e871dec3064e33863a38cc6db4f419a920c9279fce7706493cf60ee81869e7710ac37b4f398ae63cda6e7c27f05451e3e6e7878e9a5b0f142338d2c9e6f08042d14f3581820ea42eb46c3840215cc0dd4063862e018a0e3c1c70d860602799c57f1aa93cc62f884f49e5f1adc0a14f2d8e861392795c77b0d653ca62fd84f49e4f0ab41578eee9e4b19643f44f238ae22472395c69b0e553c863b887069e3f00bc0da815902393c46788837c8bf317e42aa4f1d873a0faa78dc40906493c660ff81b89e2f083c0b44f15807633026dccdb9076d3c4e17d802c9e231c4c3854f0f806e03340304dc18ae635ea3b0c76107e11a960088dc085d7007469582d485d3010416a40b38846120a048c2e900160bac048820f0d4a1b040b44091841e02cc04a405f819203cc35486a70d421a4c032805f05ca000c0484f0d829603fc08e4f0b88ae11142aa4ecd87ee3b3274ec2f31d39396601882c09c230c3c29083249b57015c1d282171b551dc618b87709a433964690406380761a4c37c8e1100c539960908017020206dc2aa46ff922e00ec73286fe9e130e2c0568090824f02e41fc8385024d3c1e05a805c9e0b0c94781c74309c53c061708dca9cbf0e14382869307f238ac06980351cbd1dc637c869300761dc403083531d8d38b67168bf89dff11342784efd867e35ba6f0c3b71bc21c8277dc3a106b23be603783389def17c42784e83872a10547414e2d86222cda68ecd1d00b931d616d8c748087010c7164ef580a61a1a193c40d064d080e14082029de70ab41814ef181520172101c20305453bbe04083629b5736ac0514eed802238f2775c30505850b2e1658e81064538a60518e29013d3ba61858ee7881e0c82772c02702453b8e1828ee180620b0a76fc3170ee1354e188832093b317ec2fc845c933f0efc2bb85fc8c4b0f9c1468624931f0d84396497d9ada00cc1614937926e25f449a8227127125f649b8229045a263a4bcc9d912fa12544bc499b82de3aba4cbc30d131b0fec1904937926e26341188996932b17ac6a9407f80fe267c4ca8227133501fe03f8997045e263a03fc22b0466263203dc07f00f600b276ec31100c53b6e38383229db310e42198aea80a71a7c349831b00a53b5e01d8eb09dab020c0164ed38afe06fa55ecabd08722c6229dc77b0b0609dc75e853b0da13b4618880649d9f0fec766c30d064d3b2e18883229cb3352419149e99a920ad23bcc55f1cb11a0e341877892bf12644af49d98942125c4ec49e78b1a162c28949e5815e01724f1c04305a9274e25685a292331a4c684472d92321cb44e9837106da279a4e9c9e506ee27a2396c3790e5a0dcc4f149d1807e01324bbc97713a6274424f89da93a7127425089d292ef) (q (ReplayFast.packedGroup 6 0x3c5a81fc30f1f0d40f60b88ef6a0770c3c5c6431d899a0c7281cc9cb0c8e26da81bc0c91e1140ce79b805ca02f0b7c1694d499a92354a7c2cf8505713fde2ee85549feb02d45e8475b81a6399a33fcff50cfe1d6c5e380b500ba1a2c378901705711d6e7fa805b0d121c243ad8f3516653fd633f90331fee2f1c7fa8bf0a06719fc7fb8fed178e40cc81b8ebb00ba1a2c37882b70d1a1aac34386f90d262f9437f8edf1cce40bc5f9836d018e03dc6cc829317f540de7fb8b2ca0673fdc5968bf920662ed27fbd00b1fee016c34487091d763ba45954fcf88d23f3a7fbc05b0d121c2479a8ff6a06b0a0428b5033898e0c72818c5df0ce540be1b48edea04f02d45934fed816a2f1a5a5c05b0d121c246888d5306162d2a70cc183204d19fe33f8e190eb62fd270cd00b1fd919fe33f816d02aa00bc7f68e190856048400b8e0701f2402c02d86870d261a3c360816d02aa2ed42658e5d1d820c740bb820d17f23aec0cd8be5049a38947338b9f018e0272805c05b1e6f1a2479b4fed9fb619fc0aa816d005e048407c805b0d1e1a243608709165a2c947f68e5d167340bc59c4fe18b1a1624260467fa0163f8402d86890e1219fc3488f35169e3aec7f38b4aa05f05dc80c502d834a06a408e502b818e399a814c6f10e163cd2813c18503c5409643e889ca0471fa42d08571079d40861888d20a03f05b405e8e070c0d40760b6801703360a7c704501b8cca382280cc29f0335405e2188bf49f8b172c7e24f8b82da3e2a80acfd50e9a1c3447749e388f237644f1851311160d842a68622a02717247e2501182da066a807c57d1af54036021835d05b1402e70c843908622ec2804c33f17cd401e2968f40a00b1afc0b24fc58a3e3f12801c7090fde3ffa800c2cd0e593fc62c4858b0ce93d061888f9a9b4f10047a08da68ee711e43b989e31fe205427ffc4c70a4213927fec4c70a42138a18ec31d1ff705f43b7c76f00b53fe670080a49237246c1914ff78d222cda7fac33f01761d627f9c4510af2005a3b9c4790ee613044f180450b36078c7f8c1850c2e14626e2c5c91b893fbe2c185850a153fb62968d968d2314843484e4786d2391a7f5c0a901e12d861fc8b609fd30c341fd8d109fcf103c7f2c30b1a213f8e0bb8fac848709ec12186ea9fc319fc5d6495b893e256a7efc57508c93f561878fd49fbb14441f54fdb885638627ecc0051cb93f5e28884ba9fab131c286491f8a42247a7e9c36307e13a16290830f1d090c4e7678e8106253f463a1831e9cd3015473447318be619da33dc731052219ea381c35711290e4e1c987029f9f05dc28c4fcd89020b627e5c30d1a413f261858ebe9f8f390c2aa4fc5898e13926cfc0b91b3d3f0e30d85be9f83144416c4fbf8e621cdc39e4fbd84ae048a7ddc23301b9247e21c891e9f7301ac0164fb79aae16027dac1a50352048a0dcc11103fa095c0dc4fb3899a14327d8c1cd01193ebe0ac814b03c53eb62658dda9b3b14ac6ce491f898e247a7d5c7090dde3ea668c8a809f4f009c08e43b58b9613920a6c38b015a0ed208fc14d023d3c0e7818ece9f4b02d40794ba1815202dc5d046db82361b6a703c0151c0d3e8e0d281a902492e6e05a8b9a9f430e2c05883b69f3f02d45e44a31867e28c27cec1710bf613c27cdce7706453e662c682d89f2f05c47944e4181f639027cac0b71bad3e4e18484ef05fa0f1a7c8c30f0a4a0c7a7c7c4d11b513e367a289969f17054c7bc4f898356069c0514e2d861e38b27c3c05b0d121c247734e01874a38027c2cd4906513e0e1798f8185fa13da7bfc7091d993df62bc81bc9d873b0c02e469180b60c3c3484f7b803200ac08e4f79836a005a7bbc57d03753dd62c7808503c53dce130809704c93dc62f88eac9d2316347484f6f886a3caa7b4c73f03353d9e2ba84629ecb02d437b4f5f9e8a1d7a7aec2b91a923132283c2e70a0d1a6605686989c6705f471946ff862e1bfa7a5c30b1d0d3a861878ea0803b05bc00e40dd83da037248bcd251e95024631f8f76801b00340484727862e245a0d1c16f0e4d01a60d180688f0b123c3c24f0d805e3c321e8c31707a1274e2b889d28e7b124c39e491f923e0ae2799c24d1e653b4e1278f648f2f19943cb4eb583fe3b4a26bc5791d6911d626b84749aff163c6bf48d58ade23527acc4cd02d13d561888f539e8a0c8a794c3091e513d1e0de80169e8b352415c401d8612058c017844d002e37ec09080ff020213c42f78f47003a3d127a3c2df0916382425d4f459e8a01320d0c19f034205a27a2c79709853cde3848f35881e354a795c2b91a923aa21d5c3ab09c10f761c283dc9ad714141ef4507870a0fdc27f85071d9a35ac1ef488b9116144a759c02f1ea93a6e21184ab19f1383e1888ebe9a4314ac6904d8388a6360a6fec52b064537ae16e8dca9b9310d437b4daf841216826d2cf1b10fb21f47494d2d9d923a12626c30d07ee0c825b0c385076d2a761578da487770aac1a183bb1b5d23be1878521064523ae28a8519051a1364473c3e70c45238e1838dea91a300c416e82bc913b0c447434881898e147427148698a561d7a42ac24b1bf903767b380dd0ef10c4e1898e0e907f020404645d78b5a175a415c5610b5a137c2ea480b80ae1f5e6e48a9c8f0b04bc28185968ab7156c24f86e783ee1602365c82b0d96) (ReplayFast.packedGroup 6 0x306e0568b3c93ef2a845e3496182a2130a4afc1ff01191c7638e8d0b154d1c7605480b5183517362e6871d179d17362e685cb1935255e4b3864b12ad24be4b0895f125e1254498495f8942257a4b0c93312c6125c4b0498993ea03624c1c42b1312260a4face6f0139262624f849b1021260e40988fd093a23a24c0c981131227dc4c189f49e230ecc1d888b29d9714846714ec78ba241aa49ec93f12820eb449e4e818ebe35ae7408ede8dfb034c1fc83850df91c9606983850622102434a87090e4a01946b58f1a9cbf0cfc7888e868de7102405b86f296c313745b04e039fb623ba660c31b1cbd1a7602886930d3a01841c18ec68d3300ec66085251d95176601d83171c0516762ce8d250ada13ba005c31101921a64030800b0d2a1a4c3839056822304442ec4e7d877e0d22379c33f0de63afa72ac30f0a4a3c6a4becd6d12fa15542bf81249c97102473e8e869b1308148114d7f878609543014c2f9caa1d9221ec43d1c2e17a422484f0887b13cc27a8449087a3fda609c439086632624f9cc331826083c617498787ca392a4c2c71b0fde36224c1c497130926064c089f3130612444c349f3893e12644f949818942125424d89808a6b12bc6b343658a0214d2167cd7f005a0b3c0438364a0fb141429ac60d0a6a41e63a98782a0a7041c5d84fbb8622414a3acc7590d123eec83c507b9cce3a3459350798e122c9a83bc4d11c193b2618388d09d0b3b247424ecb9d023b2a817cfdb1c213eee81786868dd3191c11582950dd220aa2edc49f020e3eea2ecc1fd1ec514de2ec85370bb5350e2af8d430ef13d9e4cb8e8d1c553bfe7158e8d1d9d35c61838d709c8b00c416e8041009910a61558f6684e7111421441eb8ad607aa108c273042129660b78efe812307dc0484083810639121dec9fd14b10eee1de83ba9ccb3ed47325039a072273268ec4051a3941d6018845302ba0b0400b8de31b1d397e72f8deca0e71844289498d861a1c1c4c6502f8df240ba833c03b0c2a380e28b851302ee11a4701445f8622117a7eac31b00a21a4c34e80071c553ef62908fd49f2b0b74020815d08a6363c6e3cdc71cb13e1638490670e0d1dce21a8f848853040423f84288aa30b6c3b945438aa2150c1a546978d2e3b7a76ccfbd02412ace76c8ab29ad335a45ec4abd957a10c421a8abe9b433e543908da11d251c9e6f582dd008239d46e9445f87f60c847408726884b00c46e582bd0af6109422f44d589aa01044688d71065e0b4a838c0c50b6941be1d080571de5419e35086930ee936d66da90669d0717c47574dd39bd6374c468442786123a0a09ac135084e121a836c0c91ccd41ae02e868f0d1a361468d8d899b12139a37ec31b06ae1bf476f4e538ae2394a834c4a10ef13efe102856f0cd616827ddc6431f7539460d78e9f028907ae0f581b28aa716142108fbe89a7154c2a383468853134c2144d719ca237aa351c3950d4635c46cc506785560c147554e3d97fe02dc54845af805e38f402642118b5e0842832c3090bde3aba038c337010601c2831c5710b41291e4fe8a46a0c30a0413d85be9f3714ac73d82e71f35417e0b78157089a005a82ec34d078d416e7468e56943313441848eaa87971bdc02d80a707951bce17286f293fb27f450c50598a563e6a4fed00b13f9414e82987071139415e38d831100a21024056838b1e360bbc26e83b6a0ab1c1c79a50538d261a7c3ba505182fa13343b74e4182de3902738ce710d0d39060aa8e409ba30c2468b41a9835206ac1568dd09ffb016c6818ffca09f168c39640018002001c764499586ba0d6423b847d13290ee605c83b8a09b116c48e504b841e3142818c6770ce6166c30c81e2932b1cfc20a89950aaa184c81850498d222a22823d011150941162be85548913114c82240b3891202cc69581209eff3b147bf50038a4210242e89003063d41160198305057d410e10b8ff8872715841c95013882a0d22398c29f0e613e4e2158f929d433a843a19012a07f1a247494f59872e0c1420a83c70ce60d0c30985549e0b083c7ac4d739ae6138a679c1f702850ee62e883b885230a446794cd7899610cc2958f0493530aac0188cd69327206c083882c92e3264c4b8810713513d6607d8f589fb71d0c7fe460b8c162a5a7b3c2b105e20bec27a8f6709e53906017902c8d7b1af47204f9f867e2a32685c0ab15bd2e961328f7301812cc60548ba493b71bbc59849d790fa3d2a4bcc0b71f3d17e66858e408bcf179c2fc4939816e2fc249ac935043624da49ac935014624e437582331281024e4bc89db13ae12644bd4009811e024c00482ed02d11046149841101e53c2605b8c009cdf39bc0514e2d816a2f3a3bac0c90eea3c2263ec0b5016e31f26a4cd491bb9389e12080a4968304dc5fa900b026e2cca598c2b9085613c209bcf17026e016c343900b176a0c745fc84d11d76018c5f24137826e2cb459784091a2238b41858ebb16552c9e1858320826f3c5c7ed801d02c63e747488b2d164a2c9c02d86890e12265c5988a191f0e40fc5a08e271c5904ce099813703c5410605b8bc8969707345a54f179e2e19fc8058bf69e2f19fc59a49438466250a5a5c1cb030d2d165ab820f1f0e025617282e7012a00240b44b4180b61a3c360840f1f0e0b9c1858b451d762d2c78b8b40968b2d3c5a28f1781f6)))) (q (q (ReplayFast.packedGroup 6 0x103c38487071aee1bbc37c836b0572124416347eb8032007c693854500991ce617c873881cf039c3f880ef0fd539ae24682b105563c64407849d0942238473588f49e330ac41558495092e123c4098e6b10193a7e24a8497102539ae2b785d69ca304c42454e49816a40ca714c579024508de17c80290f9208dc856888e9bb32134117885e9b9f239440684a111d1362e41082271035039e07380e510fd357640d881f045e20ca67bc88d0f320dcc43d4a0f881242ea506c0630e0d282e03190549413383c58847598eb201724f0c2fb05e205c485849df83ee05224eec2ad05560b8a439c88f10b6089c43949d591360da41bb89cf912a3c9c3ce49c786e20dbc3d749c5916622f44ddc2af055a0dec1b7879f1dde22c24dcc2ab069126d61558be2936726b4465836d0f5d26b61b583790f4125fe0a78f688ec3010480b42b385660fcc5738b0114e60c444bf8b09135a2c3c75d861515ea00ec83d8b27018e176438382fd0df21d824d6c3111c221c2438687070dde1d343498f0f1a322ae401789ad12d62bd24d6c52102c612345058a0d1412283c02082df213a0ba4169808108d211f439f897b1f7a42e44dc497f94e625fc58780d316020ffc70889a38e0e1a4c4a68ed092ff29cc75d86ff15e925ae72b8acc922b2454587494d82fa2b3248acd051599109617a8424915b015c1cd8dd090ab1bc43858b268e7300a404f824901490ce61a48338835706ac714461d8c3a39b20d5c1ab00de3c2a395c44d152107ae0f580b501722a32338c1391a96144a302c39f1e150afe7358307057d175e231816f08b904ee020813b090d135e0c28da8893f0b6c6ec43c98efa373a0e1c4210e721b7c0e18596876316c42b686590bfd046e322811a84cf357472842598b6e18120fac30506860f2419c88d1130d07ae820872b15b905267db8148807b015c01e8fb8828b07d40a28e9f03d508d629b8683035d06e60d7908119ed046e1d685368223191c14a40ed8ef21db46a78700812f277c4dd81f3012e26cc08d876b0d72099c0ff89a301da089473189d50222278411a822b129a26d46bd81b91e3215044bf8105093e3db472489ac822307fc1128e6313aa07cc26b81111ec625344bf81050452127c42a40ed9346025c4d9826713be273c1d882591bc603b21d8c9a313be025c4d9811b0eca1ca44dd89cf0c9e2784338855917a6091412b89b5129a0ec42eb42679b16273a08dc9cf217e26ec4e7864f06ea271445788ad03fe3ad4023897f0ab62754087811b00f503b61ba89c4812f277c4e789bb0c9e025c1bd891501da011c4bf40ed93be41a44ee40979376273c04b80ed1299025e3b68d4f13be0dec48a89c70c9e07cc07482950e0225ac13389b500fa025c06c49c7846208cc4a689e106ea27141b783c50aee271a696c30f1a59044612c8110a17f0dec48a49c786960cbc4e34e5184d60a5242acf6d136a21544d647d9825a051a16cc04305b11ee63dc87c1020e1f622b4c569020e394209cc5130272145a85ec30708b213ca4e4c9cb12ea125c4e4472b81722a1227fc135090e0ac401644fd870a0c4402884090e4a3b1427f84fd00ca1cac1ef50bb86223e1419250b984d604ac0f78e3aa16f13442894c139936304c61d50b5899639ea859c3111a2139d61888f3e93db27b44f78643137d0e66143822285ff0c144688343068a37ac02082dd00620bfc1cc82d1035239d42aa42d18b1e16341684eb9872e0d0c6d68eb8a0ef073c0e580de9cd739ac83b50b1a14a13d2857c4cb09c542b67108d32a0e70bec15882af08a212a48398554a15736bc02650a98bba17a454e50a786a221da852c5e50bee2a72851c12b19e509fe13f80de80c30c4403090a19d1a227284fc3a1013d3fee26383111ff51476263851ca13b010416f804ca13718545e550999cce3a3443446218cc2188284bc251054542561ac82d893b7276c3844045808a120416a433186620d2a03dc07b011912261708488a1270a7c337509189a23e5a1ddc3450775147628e8e7aa11f17446f04d378bca1552687c4d1083236a420f4601833a09b4687908685170a2c2d88ead1a6e180450c85fea11b1964756459f840a167a845c2050cd6418a844c2a31b9e09ec05050878aca08cc0d750858ae236ba702c5731c093b5604b80da840315cc10081be810f021c76a508380f6257a840c7330d9941fe188830f14f53c4e1df83469cdf055c00b4d4380c61a1a668c38507ee3782516cef500b5259e78b8bde87bb0fe41ee49578d761db4373495183da350a4a4c9fd14590046668801105b6376417a84d9057a0afc1978d3a928f253c4a8836b12a90aee15d83489253252449484a1128d1906320895512ae254a320c64112ce19144b146418c9619024d5c2ab05e213d423246238502188a4d3c9a5150d02b65d080ad1519052e017814a815b02b453f49a5816e2f6249ec93d134a269c4d549a587660ec44d249a7875e269a180c3011e25052e0a58e6ea0f330140588a9685870c1c1614f818fba3e041f746cb8fb21b2c0165057929e15744aa4ff789be41e42984fcd89421b9a3eec2f307dd1f363e687dc92cb01147e646418c8225924abc63f12ad1f363e683750fa5327e7ed8ff71682324464f845f19093fde5828b1308be2be27edca7716822daa737c0ff0241342e17882f90791) (q (ReplayFast.packedGroup 6 0x1f5452387df0f2e017c3e4804f05720bec17882ab055e079c60c87e10c0615b4112834f0bfa3adc3e78dab0b6e1f8c2b581b10f8a18ec5ef8bd9173a1b1c1c586d7076e084438f84cb0e9130663cb8a51809e0ae41558c98948f017c3e48a4705711e5e02f87c905721e5c3ef8a478c9a1f6a3cbc05f0f920ae43cb87d50ca21f6a3cbc05f0f92190c3cb878d077e1f3c17c82f1055e0ab481181cf06c60db43e8464385720be417882ab055e1f841e786430fbe29062b8834c947b0db4464482991fa240431588fe8c6b18d447e440b9452179a02fc05f032e20ba129c02b003215d4714405f80be013c15c82fb0556291c68389e704a615b454e85b11aa1094e02f82b9009e0aac68382fb13ce291c15882af0816094c2f3841f1051102e0cb82b9009e017c2058d7f105320a4325883088170be415580291c4235943de424f849e347a02fc05f1c12306213ec1571ef5017e0cb82b900be294211fc2fb031309f481a405f847e029c147804f05720aac102840b1a0e062461c8c93082628f40bb818505462db405e805f184128f6520804f05f60ab428a84af1a9a28f261cc2b9009e0aac683852d1871062617d9097031240d261cc2fb055600ac00c82ad0322066428a811d1a9a27cc61c4d518322145a205c40b047d329e0c885148817081415c82ab0816107c6534d079a0e14b428f8c949a0f324c2938ca8994f0ae446e862d11be0a0484b8828905b137c416423f809e0ae417c82f10556306411f8d650fc219143ea908b079e32665ec8c498b922f7a11fc20505f20bc415580290146422411f8d89134e1ef260cc2b9032e29464198a49906218fc4174a4587ce351a520c197009e0ae4155882f148214a42968c90948332942978c92947b3dec1558c3d13e7264c3fc49839306373a47dcd69150d23662bb834c8fd7215c0838baa8f732f1c8258c1c8dbb21dc2588c1e8d6312c4455467993e6307a2ebc5d7055628aa2ebc2ab0bae2f0a2fcc5771e25081e10387e88baf28a4852459d86e61e4a237c87906d621ea1f1c3e306bd118e47a849b11c106b674f81ad11f908ee2478493102108e62c585b11539064e0f3908682f70eb43ea417985560ab4522846f14a102c615582ad18da11bc63940778ade118a027c04f02f602c44a482ad0562120c15c82fb05e200940bc819309e637fc277816f047201dc11d88e50922124c47e88fb102108ee2478e6b092a23ec4744077857205e44a482ab18e2329c6298bb119322bac03b80bb0a0617e402e423985f60bc4027817b016225240c984f302de13bc15c8179004a0ac46ff82ad09060aac47988e1047231c46538c531762326457580bb00ba1a3c3608db716d508e6735849b11f623d20c9c2fb05e20ae402780b1047213d40bc817b032608ea0bcc2ad0562120c1558a45149605e4528423b809e0ae411c84290476148e01580190eae235408e423b8572013c7b1823985620aac2eb84eb0ade3db20d6c499102102c602782ab035a02c45ee41ad85f60bc42ce40b1809e0ae415581ad0a5e2d9415582ad0572013c0bd8949035a14bc64182fb13ce0c5c01d82390162064c33840b185e20aac4a482b105f6279c0128db3055a320c6fd8c5118722b9407d80b10212017211cc2b905f60bc47b684f4835b0aac15682e3114d064e17d82f1056200946d985b11ab505ee02782b905f60aac0bd8a4b0326068e4f38a5083270aac1568a450b1a05e6237852311e5013e15c804f02f205ee4a489e082f305c42c4858b1ec5042e738890111fa18dc444404f85720bec155804f03a2076c2c4858b1492279c5288527120223f431b82a31111013e0278f1880ef0ae447280771112042c47e8637120216c406a8d5111b2215a085c6c30ada215c54e85b711b101de0c98ed31022041c42b404f857206b45e382ab055a31b418582fb05e2068c619894905f20ac40128029189203ec02785c11b6602c4637805d080e1a3c34686c11a360edc7d082ed183205a41068b5b014a00ec0638d06809f0aac62482fb05e2068c619848d09de10ac07d82ab055a31b45208a3d009e0a945ad803b00b61abc34786870d621a4c33c810b1a12399c03b81e902f205ec71d41ad85560ae4178894905620bec0128fb91b66102c0d187eb04720a4c0d6423985f60bc415784f31ec616c46af41ad80b61a34355868f0dba170427580b1047608e47d281ad041a031c3dc47eb85560ae4178894905620bec0128fb91b66102c0d186c30ada2a742db80b500ba1a3c34686dd0d563da446c87eb09d61ee40638fa48817102c2098c8c9f730bec17884f509de112415c8019003e058c0cb8c1f096242aa7dbc2fb05f2081483082a29edb065c60fcc1f11fe23f4321888891b30ae4113881f10de18ec326887511b221c27b4c5c10572206c11d88570c76193442e88d910b1214e429863d10b93d8e41a882f0c6620c278cc2ab150d39c6738863b0c9a2412318c6310c76191c4834631920218c447f49f38962229a3dcc2f9055600a405280c50f8a1f244f981930f7139c644886331119307e5f7888f0c7e22325f7c64d0c8e240a4dac64d11b51fc6738805c81630be41558029014e1fc47108c6f016230623f8c2f9055600a405380bb015e388460f47eb818a1ef215cc2ad17de2fec4da8a9705560ab45a0848d05c61fac454830b1dd2) (ReplayFast.packedGroup 6 0x190c1a344b788421ad2205c2570572191c31888450fea0f8c464858700f2102c472856f1b5e03943d6440b8572191c4538351102238240f7812b10ae041c30043b385560abc1e087d484af0ae41478c1e840f0a34473413f85720a3c60f80a70572191c01580190c9e26e4704813f040e12c425b88e5024622ec42b8811020e0ecc5d742078572191c453413f814e193c4dc89dd0572192444d8893115e349c1f1879d06da225202fc2ab055e15fc1a7404f8572095c2058631027e029c103840b0c9e017c02782b90556326444741e783ce18aa205c40b040e162415882af0a3e081c2b6813f014e013c17c82ab005217fc2db80a3178602ac5ce43b783ce21fa12bc25700be18f41db888f040e04fc053804f05720ac415582af0c9e17341318d3d0ae221e41d98bd88c7b081c09f80a7009e0be4178856d0b6208e42fe85238392408a1dbc207027e029c02782f905e20aac2919085079e18f409f80a7040e148c84282f105f20f3c15588bf17b20ebc46e8211076d148e291813f014e081c3278a508c7b18f45ef464f85f20bc415582af14820f3a31ec2b90b920aac5ec4523827e03ac3d8427d84fa23fc32888dc84fb191c32488d684af3824103422d85560abc1a642078572017c1038c1e837f07f40df421185f200a40518a45013d081e103822d005204fc05382f9009e084405182ab1ac908de2bb82ab055e0d1a116c05f04fa213411682ab069221e41bc836b0f323c9c43d422d80be04fc05382ab04ae2f0c116823710bd09f613e840b8556269c09f43b7855623ea13ec2b90556095c1498bc284af0ac415582af1456102a103c13f00be0ac415582af111a081c13e8859046228ac514825684fb04fc02f888d009e0ac415582af034a084443882291456095e2f38bc2842315e42db82470bfd081e15c813f00be22341db80a705f20aac01488fd1ce233f404f88fa827f04fc13e82570422017c15c8207183e193432783c311ad081e09f827d04ae084415c820707860ede31e88da840f04fc5234201983e0ae209fc3b704fa095c108804f057204fc1e183b103cf1d24328863b11bd04fe09f81e704fa017c02782b905620aac01580191c12048c358856f0c8e19e209fc2b904fa04fc1038200876f0edc13e82b90422148c0f386b10c8e017c02782b1055600ac00c8ed90ade19e633c845c876f09f415c85230403079c35886471755079e0f3820103ce09f412b821100be013c15c8c1f05720f0c12d85791ab20eda0f3c05f0572079c60f81e704fa095c10882b907861b7631e89b511ad18f6328864f11f918de45988db06f20dac3d28f2711850ede1db88df0c6e236a1dbc64f0c7a24120f3c1e7076e081e1088257078609f415c82070db91d26480863d11ad1b7640886511011148e2c4825705620abc28fc5e703921fa21dbc1e70ada084412b83c3076e10ac13e804f05720aac28f854f147217fc12e89928a3f15b42c482b105560abc2f38a9d076216dc42981071866089c433863d10e9079e1db852310b622ac0f383511029079e13e81e7009e0ae41558107187a1b745d884ad11fe23dc28f8cd48dbb0ae429488fe8a470edc13e82b90a46191c15587ea8a4709f415c864718410ede13e82570422013c15c83b705620aac1e185231fbe234c32788e88a471c7c469865111c90ede13e82b9076e23b432388e4876f0ae4155804f08c2017c13e871f17de19e213ec05f009e0ae415882ab04fa0edc23284610aea1b721dbc05f110609f412b821100be013c15c82ab11120edc4478c1f09be30f42918801020e21343cb88208a47017c85343b7878621fc31c864b1122223429183b084fb0844015801904fa0edc3a4825b04ba04921dbc2ab0572017c1db888f009e2f7c2e58bc28e93017c13e82b9183e1d247048c388e9300ac00c8f48876f095c108805f009e0ae41e1887f111218e432588910762223213ec2570422017c02782b904fa0edc1e185750bfe21fc2d8862b912218e444443b780be013c15c86dd111e0aac5ef85cb056231c422e856f0b26223213ec16d0422095c05e805f009e0ae415882ab04fa0edc0db86dd08b90ede44782b900560064130811d11aa22343158cfb112109f615882ab13b2096c13e425784220edc02f8257111e013c301852384ba208212bc05f009e0ae4155852304ae11844418c491825095e15582b9009e148c60c85cd00be1d2438f8883187620040838256987712dc43b4749857217043a442579042095c42645238572170402f8c1f0572013c15585cd0b82382402f802b003230e40b68523024930e615c802b00321b7443b84b702450ede15582b9009e32641db4c219756204260ccc3d0b9230ea5d5c351114d0f8e15782ad07c50ede10883b71756013c301825d057220c4326882e97570edc523c2b90e93017c60f46d78afa11921dbc211076e1b5c35887490f2f095c36147498d621d2442d804f0e3e23b440a81070f2d1f8e39a851f0e791f562b883468f2f0aac5d5471f85620aac38f46b1809e0ac415587970ade1ac422e47978056006470481230e930d44455471f8ade119236bc833076f084402782b90c060edc31d825d105d0ede108804f0c0609742b685fd0b6220d2108c05f009e0ae43e48797148e1f7c10886490c7a1f843f1856d0b6217f2108ca470fbe084470487c08423))) (q (ReplayFast.packedGroup 6 0x200c45381ef0c52157408886e10ef635f4306883d0a02172c450455d914e200c2ad88ab048a22a40dc866b10ee197c45785a904de1574427859b091a18a41f982fb055a089436186c7104a046444f84bd09be172c28b883d0a0a15a458f8fe5198d15760f7856504661e8c088455b848a22a4453866505721cf4457863b04fa21da122c803114e00ac00c859109421574261889f048a22ac2ad82b90c9a18cc43b88af0502093c2edc84f0246414a2adc8a70c52196c2ad88af09061d8c36b88a0848b227c45384a105f60bc42e081b90122137c277876d1a9e1d9c33188770bb61734427882510c2091406a4767914e22bc24184ff11421404678455d8aba229c15c81b90c6622ac45785750e93252411c455d914e200c2ae88770cd2198c45588af01221d8c3bd8d7d032220f22aec629100607dc45384a105620abc4a48749115615d432d88af04de15743b68d4f052a1e5c85485550bbe1d9c427867910491e5e45382fb0b1a279c7f08a610a0222823b3c2250aea089c430882509d609622aec5810aba17e44494749851e07dc2c888a705620abc2e080910c8619bc3b2876d0d92353c2e688610b7234f4327857b109e224c11981b08e5f0dac1bc89ce892b123415882ad0a8e15d424a872e8e7b15b411c81c91e491c060d285790aa91b762d8856d1bc908de1b382370289192e1138701178e2f3c37085211e850ede36e887f111a192c44441e783ce0eda31cc7d70f9d18d631a86390c66236a31ac63511ad17e615582af0bf1080e32e82028e6715dc11c472f85620abc35189830b1a120c2ba8d408c5b18cc32588de89070ac415684ff0905142624c862d12011266282850911e50f5e0fb812d0932255c0a343d587a60f5c1ea87f703f2233236bc7350a021cf2366c8fd06d62322365c8bf09be22ea33cc1190cf11a1634287e08d8f0bec17884ef1cc613d235ac12d19e51ac647f8857046622222b5c56b10291a8e0d6880f11e6128447a45ff8bfe21ca0e9c1d3035a203a27fc2fb0032009400f8029055a04e427f8512892b359c24a46858056006400f80290d96137c3ed467985620aac36b464f85620abc0d290448c932084119881a8bff17fc6ec46438b12162c33741e983d22322231c463092a23f2259c8e90f520dcc462449588c623cc24888e488c7118c247849511d101de25980768c7b0ac41568e5086eb27141ba837906ee236a1bac7a506ea1eba0a2c63d0f4205143cf463d8c7a05141b888b28c7b230c1bb88b086d318f41b488c306f6232a31ec7a50f5e0dbc3d0436785f20abc156835f06c602141f741f9855e0ab4042836683e307e40f8888c86d30dcc1b888da828b0db41b487a4827f04fc0dc888e822706e40a2890680ef0bec17882b1055601dc2b7811309ea1172318c833105a20ba317c50319e109fe03e827e8c4b07dc312462d8a0623e2315c501108517fe119822b109507160f785ff0dca17340e288710c4b051c6ab80908b9b07bc2e641c583de07140968111045621b2310c88d110a18060fb8091025a35822ffc7670d6e02440a3812d11e91736134822b0221172e24681b90c520ac4156898b094e13ec44f8ff70c191696134822b052915ae3fe8233100101de15882ab00ed074e0e981ad094223ca2b4c27720f90d460ea835083cf0fcc0f3437586ea26ea0d8c56b0361159e25090a28a6b05c4798451f80820b4a220c4411c1513562298c74896f19a46bf41b98b8206e2249c225126911867f8903088770c5c833440b85ea13521a8c1cf201909ee1709074847f1054351422f832e20ca100c2b1055a14d20f4c3730f59074e15882ad091a06b424388f483730ae40dc8201032e29220dcc201040a16240a282b1055a07a47db82a303a6075c140827b047e2a74704885d10ea122c2ab856f045e22bc1a881b883d30804102814505f6089420589dd06a212b42588e090b42155c2a081b90502329c31041b99202205c47c88f110ba137c0f481070371102e100827d832e2092100c201027e09f44268565111221dc4ee8351096212342568801110622140f48107025a137c25b427d9c1208020d9c2ab055e1f520d7c11308c106761bc87b0828b051415c8609105218cc3168902828b0ae413e840b04ae067470481af10b615ac2d28fbf091a051445541af8572102c12b819d0ac618b413e85a51f7e1234453814586a212b40a2419d917e18b445d41458572051447688ff10b6205447b81e9020e140439e87370d9206ca0a2c5830c5a16a442b88e5102223cc0ce81e9020e108409681451e4e232419586850d8e1cbc0d785cb0875051642b81450f59102e205862d0c5e235a205c8ff0c72237213ec13f0572223c3168888827f0ae409f86090c6104fe14782b9183e04fc13e88ab0962277213ec13f057223b447f8257117e159c45589dd06a2123425688151c1223dc0f7812d10b6108408381430d6a1f8c359425785560abc520423b892604b41138568827f0ae413e840b027e095c28f85cd0572191c15882ad0c6222ec47283e313f2158c45388c911e60d442c3832b047610844088e0910ae067408381930d8e1b3434287330b8610ea2e6c2b90c8e15bc6d7863111761eb41f18a3c8817095c15c840b0b9a18c415c86470c4a229c4ee84ad11d5173613e82b888170ae4205827c8a3f0aac15785710766) (q (ReplayFast.packedGroup 6 0x209c1bc8794833b067445f41d3a0b62272085c07700920d9c0a240ed85620ab42318d671305028e2588076804b080c012810b0146079c15c40a3804a080c03b8049014617bc11b40a380ee080c012810b04ce012c07680190ada07447da821f0bbe028a0e8c2b1055612c422e40ed804a080c085826703ae01dc02581d101da148c361817513e6029c0e981750731075e0d385b7043d074e1568c35178e2d1c3ac8ab083a3042c0128ff106e9042e012820302160ae47b0826a82172524101802505f20914333824301da009403b82f90052012408580a503f20da2085c0490cce095406185df0bd6042c54e40ed804a0aac15780ed11b2342a085c58f06d103b603b8049004a080c11b40a3809208da012c025203601dc101802501da00a402485f91ac615e417c810b0572074c0de81d103e616dc2ef80a30c721f5c3c683790fbd074e012802901da01dc6b1820302160ae40d282f905620abc12385f30bda028c2c683b7085602b437b89fe81db00941e1825b0189009601283c300ee0aac156804b05c6107c07680c482931e7c45e880503e20522076c2b1055e09742f88f7b0a463a444f985ed13fa28ea012c07700920aac1568211004a39f43e787c90f1a03941b687b7130e1f42012c0ed04a6009415c85e10bbe1f5a012c07701da16dc2a0854f0a92084410181d70c520bec17882b1004a074c085852d0a4e27742568513181e36cc20f41d78c520bec0eb81950316042c28b89dd09622fe425685a10a12079441d87fb108220e441b823b1085075e1cc825f178d074e44480eb0f5903b64a4821f0472087c110821104060bec31481d313ce13fc54e848d0aee17ac07682fb055a34a42ec900883a708840e981dd03be075c54e85eb040600a44c485310831074e15882ad0916087c110821100ee0aac02581d3076215d413e85f104be05b4232427d8aea2a7424a858f085618a410f822104220fcc13e84eb08de134c5e38a43205e2f3a13ec39904f90ec61db80768443094c1d8822105710ede15582ad05c6012c25d4221834e0ac415782230442076c2f643b1834e087c10882030215094e17c8f8900520ac41578253076217b471043b185f200a47c480a30b6e087c03b858d00961a8c5a089fe84a70be47c48029014616dc10f82398422080c08582b8843f16242b68a9c84230be401482110486028a108c1971292080c10886690a6e065c7b182b884230fcc0cc8f7b0a4627cc1568f1704a5080e0158019055a162c2d881f30ab61234279823904060fcc32d821f096e25241088111024a06644f98b4104a72adc55a8a671532032483d421f840633f432d823909e6162c2d881f30052094c11283990c06087c1e1860684a7080c32d85b10472162c0f983b1076e084412943b78406196c7ad43b18406196c15c84f30b62267c1f18bcf178e14b445d83b10a5a1b32101c0770096080a1cccd8b103d080e39e8203076e0ae411c858b0b6207cc2798f7b0a4627cc15882af12921ccc1cc43b78b160dd615882af129217b2101c7490aee13cc1d8855d05720edc10183748abb08e415682b109e60ec42ad858b0b6207cc7bd8523097627e432e819a8a470ac41558fde8733179c6a2863684a70e6412f423989e6162c2d88239032a252454e825302e9134e26987c10452212a269c231044e1f12076c851117a218c0768878847308e432c865b0b1601dc15882ab055e17b42f9804909a628c43cf88bd06f622ca11cc4f30b620be4178855d0ada0ec411c85fd04ba148a2aec2b909e6065c4a483b7032a16c42c58a9d04a60ac4157841f0bce05d2279c58b05f60bc415880251292278408890a91b661b7427982b9032e107c1db455b93ba01da0c9c56503261a0c2ea453f8c9220ca29bc02905f216242b682b1055e15542db80a3004a0bec1788db3214a065c3eb87bc8a630be415782ad1fa511be237888c892b0aac29f427d9062254440d426b8c6a2414316890084cf0edc33a82b8848b0d9c1f54201898618f425c41f385620abc38041b38ab207cc6178580828715640f982670b0104462ba823880ef044444d827d10ee229c32882b900ee19cc33a856d115e09bc7f882b1055e252485485ed0aaa169c2db85df10c2192c4278dc1046d01de13e8111113621dc453865105720bec17882b1055e050c45586770402136c27780770ade200c69e81ef10c208ac2d286e30e52046c29b8893075206ca100c27d0222226c43b88a70ca20ae40a1867711560ac415582af040201dc2b7845d0e3e200c69e848d094e04140f78861114216940968f2f0dc908060a1827d0222226c43b88a70ca20ae433b88ab056200ac00c82af055a227c26f8201100607bc24e8245114227e441e826b0dd2218469e85730b32176a122c89f114e200c24e82fb08d212f4412818b107a14543174201828622ac45384df04fa044444d88770ca20ae433b82011142123c0c7883d0f0a140c39a874f0a61050e4a4827d10ee044444d88a70ca20ae432c88a91fe20ac415782390bda15e424a884f01da03544304111822206544124111914e0fcc1568803048a22a42ad88ab037218a4335865f10ee22bc0f785a904de044424184ff1142140424b812d06ca152c6628b270f021e0c38486b70ea61bbc0a18d190a61044612288a90ab622ac0dc866b10ee197c457826f0b52) (ReplayFast.packedGroup 6 0x197c17c80c706a60fc41f980850ab60bc417d807509de0ab403b84ad0092144c09583db197e33bc6698b8b09323a9c593412b80be224407287b2805304ac01480cb804a017c09f81290cbe0fcc04282f105f601d427782af055a0cfc065835f082a32e46668b851ad62c9a065c341067a0cfc04281290ab6123403a802500be04fc31488c9119a231446785830b5201dc2e984ad0eee231c28081c280530cec06380850ab6009402f813f0252166417882fb00ea13bc32182f905620abc0148673078e34f4052833f14b630a454e86130196336a095c33f06560cec06380850ab6009402f813f0252166417882fb00ea13bc321812b0cbe01dc25680490a260ef454e85a706da0d043d687930f561ecc3d481498a0228dc2a9412b86a6021401282f105f601d427782f9055a0f1c1f68cb906ae336a089c55b004a017c09f81290b3208b2042c1f9004a156c02f813f0252166432182ab055e0ab4089835f06c607540428a9d0c2619cc6cd83470cfe0acc095833f0d9504ae03a805f11061ea407287f282270524089807500be222426f888282270524012805f027e156c094859900ea0ac4157811304de09a409584df11e234f4435411380ea05240f3855b004a017c09f81290b32123432180750c520bec15582af055a252454e85a702262394462837106da01dc46988b7056a12b432f83470de2238428988f1082a1c2c1b283190641044e094802509be232407780eb06da235c08983b30d950526012805f0252223c3d888cd06e20db446e88bf01d60ecc3f0412b85620abc1378269120234f4437412980ea009402f813f00ee19dc337804907c612cc012805f027e19bc03a80770cee0f8c02481290256079c26f88c906e623f2095c55b00ea12ec2348077004a017c09f86770cde0f8c02483f30256052459387090dde26cc15b414980ee009402f813f0cee19bc1f1804905e20bec03a84ef16fe26cc6ef83d0825701dc012805f027e19dc33783e300920fcc17882fb00ea13bc1568cb116f20c444d98d768253009402f813f0cde01dc33b83e300920882089c075004a1a12051ccd319621bfc5bf40758ab601d408980a3004a017c09f80770cee23f402483e303d101d615880750af60abc0898d3d0ab61234012805f027e01dc02484b5096212a433b83e3025205240e2812b1025052602f8cf68253009411041138ab6009402f813f014619ba03ac02500be04fc321855b05620abc03b84b5096212a433b866f00920f8c3a581130afa193c69e85a7025206740a4888d102623f43d788cb10e223d40f78075033e1734134812d1a19052633c84db0ab6009403b84b5091a017c09f8629029220043ff822b036505262ac867909b604642be80250ab6123402f813f0c521b9c3b287290baa08940e04129804a156c03b84b102260ac42be84b5091a0bec4d581050251051e40886b511e504a6012807700be04fc33b866f07c601243148831135a22fc2ac81488227009403b805f027e156c25886770cde012425484b50416044c094814701a904a6012805f027e190c2ad8077096a12a425886770cde01241f1820b022608e415882af1a7a11241f381b90a7e04a403b8237178d06e62dc81b901a908e614381a705f600ac00f80290a2a04f469f8de8828f0a1c2dc802507c6017c09f864305f6189c28a81471daa062c1324147834e01dc024801f0052022470c4129844a0ac4012805f027e156c03b84b10cde0abc0898d3d0aae0a1c2dc81a70cee012425a820b07c612a4321848d0c5200ac00f802907ce02240f18cf7025204f448881b9106216043b5876d0d72353c0a3829504da1f920dcc7391e9d044e012807700be156c254842b05f60ab40dc811304722f1c1308263014e1bdc579816d03162adc28a8acb160e341453842398372009402f813f0ab601dc258867707e612a421582fb046e098413180a70dee05b40c5851504722c7c55f8ad30d7a05f453c4239855a40bc5608afd10aa346211bc02500be04fc2ad84b10cee0fcc337864308562f3c11c87090dde08dc5129073205e2f4211cc02500be04fc15688ef06422c9c186909b18f508de68c8ba8822706e4012807700be04fc2ad84b10cee0fcc337864308560abc1568113178e27f46af86130c220c647a283208373017c01285fe8227009417d82f100be14d409f410b8942277a02fc2f105f60094085823b0af613bc089805f046e06e411c866d032e18c40cc819120322f3c06a8d5c847708b4085423984ae042a11bc1130216009417d82f90056006446e8237120615c410288ff00ee418c4e987a70cc2168c02f88f7102a0d9c48383eb0a2612c442d812307aa14044768107188d08de012811311ba0abc1568239119a3bbc11b4239822600941b788dc846f0dec3d8422f855e0ab41f4835e80bf0be41788f33079a017a095c59d100d044e012810b211601dc15582ad05c6012c089848d0322065c40c882f10621fe4095862482270aac156804921160abc48187b106e623341f1835f2026044a110c8cd12060dcc3d8421f8c26357a108c2510189080e36588b683cf1eb426f87a88217042c0f341f9809201da085c025021619840dc822e833b00940ce890282f705ec45f87e1075e23720bdcf1102f61f3a0f8ce3d0dee2a42085c10b004a044c33581e780ee01240cb883103bf))))) (q (q (q (ReplayFast.packedGroup 6 0x18c4039898706be366c0c5805f19122dbc64a8c9d1ad62272039c01f00520aac15682e309620064039402b803e0094027802b06ce1984073402b8556007c01582af14820512039c8c9119a137c4624019803e00a4012804f05f60aac00c86590cce15b403984f9012212b42898085034a293c7da805f1472062c4f94085803e00a4012804f0cca19641b38589010a01240a24091804a013c00f86650cb20d9c2b685890056168c0a281c9010901ce00f856d03ae16240148025009e07442ee811309d607cc1cc404b8c2e145a00fc0ed004a0aac156804b00e62b8c185801f0df61c2c773401f81da012c1568025055601cc571801f07a229b2039c0a70052012401282ab055a017434386890df21c24039840f1aa62d8a039c01f06160b1c4e38320809703b401282ab055a2f54543830b1a220aac0128a2b14520fcc20080a317b1007e00f80730096009402782f105560abc1568a2917ba28ac5ea90a9087a2a1c04883f31fca2f5a048c2f105f613bc2248025009e0be415582af0cee4174108401f804a0aac00f8bde80e704a405881950359012e00f8469004a0aac5ef8bd700960ab401282ab17aa0c2c17c8a29009e28ac85482f1079e2f640bd83f31a222a1a025c02905560abc1a6857b076d00ae0248028803f04ac26d8025009e18a415882ab003e23f4417867910ae07b401581ad0ef21d94364804b0a4611942bd88bb0362065c358404b88d2136c095801f11fa20bc33c802b035a215c012804f0c521de43b586b9020a051a015c029055612d40d7401f8052012c09584db012200a400f8191031620c408c811104ce17e402481de803f04ac26d80910a4604142ba81ad08d20094027862905f60aac28a801f0cf2065c0b6807300561ff440087fb0ef20374281812f0ec6089c1188c5515de1cd46f780fd08e501ce17d84690a2a0094155888d10b2211c281814918e6293c54e82270b6e21c2015c12d004a013c3148cf30d661aec39a876d20d23f3441b85390a0611ca00fc02b003e11a409e812b09b602442918105004a013c31488310ff2046440c819b03ee04b408885030ace0a64150883502921acc0f180730a7502462c28469004a013c17d82ab0056007c4a481430cda19dc2c5829f0322065c28a813d106220cc3fc88190e7e02440fb812d0a0603540398763149a207c13886d0828700a402481ad0256136c2348025009e18a40bc86790316065c337864304160f8c11c818f102620542b5880102861fea0c7c469004a013c314818f1206216c2af83d6831f07143104179906220cc30087f8825711a40954149804a0bec15581a2827f063c28a412b876e00a2094c46908c5046615882ab0032151c8168464822700942eb40b1891a009402782fb05e20ac415582af035a13d421485750be2045405889e709fe42a432e8d3d073228fa058c025009e17c40bc80b12152069c0cc839881db00941558bd681cf0abc156822f1dde039c3c887a501d21e62065c30b0ee23b6a051c2f905e20f340428d0a80bf142442285090c562122014c0291126028c014889313aa229c012804f0c520bec335865f0cca21dc45788ab04de032c4f5880301da22842898501092e152c3c1805f19fd03b625384828197009402786651156197c45785a90cd621dc13788a705f60bc415584ef113e137c0658ca501da172c41e85170a0a32a2076c8af114e009417d82ab1142144c2808ca88197229c246848f09062282051c72f11510216012804f05560abc2bb834f0bbe2a7203bc0d309f900a615782ab00520d3203ac1e70f6100a62bd85710051017e01282ab09b61c7c412819702da046443b8c730466213a014c9b9004a0aac014807501da292c02f4075805226e425c858d00bf0094027889f114e137c45585770bbe252454e40299372009402782fb1bee0aac15782ad190e22a444f88a709363294100823f06be1c0c6504025804a012c03b402580ee012402f8025027e00a4339855b0252166432182af055a252454e861306be044c0a24029810a156c012805f027e04a42cc82f105f601d427782ab055e0ab41f9865f00520cec1a3841500ee12b428983191aee0ab4051402983f2009402f813f0252197c095855b05f601d401487ad0f3a1ec43d987a90f3e12b42d48563067a144c0a487aa8053009402f813f0252197c1f98029010a156c24682f105f601d42778629055a032c45f88bb10f223042d4826f00ee12b428988b90a020d945ca907b198d032e1b680ca825700a415687e50256261c4038113100a01dc024836d0f2504ae012881500ea20342b080290fca017c40088110ab604fc09485990c520ac415582af00ee19cc2568d3d045e203c3ff88070b0a10840cf85ad045620ac3bb86df065606ca014c55b004a017c09f81290b320aac1578029033a04ac0d9c34d10090676014805f022621e2095c1ef0562009402f813f0ab604a42cc82af025619cc69e80850c8618a44a48a9d0b4e06740d9822b037216942b08f6a837301d407488d28367009407488dc833b03a4433412b805202142ad802500be04fc0948599091a0bc417d807509de190c31482ab055e0ab432f8077095a01241de8a9d0256169c13c819d06be0f4c20a860f068e1e04402887911721adc0f787d8833b017c0ce8077009221ec07287a0833b009402f813f0252) (ReplayFast.packedGroup 6 0x130469a8049046e078a097c0d5018a16d4547409d82ba00bc25d901d01aa03147028ee5013904ae2c5801b007e187c1438ff9154904661468e6c80330e7c26c818e801f003c5318019152a102470887070d2604aa00ccb0f02322b32007c019001e2c2c1108b1a80332c7c586823914f1003e005830b0e56003c531815d02de296482f8eb30296040424584bb1c12199c743819b028a1c1a007cb0f03fa29ca005c30b13fa002c0e2800f081e006419087090e0e1fbc349812f142a2bac1828a770dfe41b47338b13154e031c1ca877100ae06746cc83bb098a2c74770852d1b7d04be00581c5001e04bc53186ff151d04be207830b06421c1c3498395150e0c1401882e11e020af409789fb20563652097c343089e10fc4fe8db50aaa36b430d85170316208a034c1e103b603646ca40199522003c00c80691c3a29e437f8b1480d32ba437f8a6c8033006470e8a9280332bb4536830909a204440d7806315e22a7c35380c91f2e2b640558410801f3ba438486ef1f523ba438384fb03ce298c77487090dde0adc19e80190e0e1be4349840f06160aa4028803b20f641b46848f0f07a2034409785970e6e1cec03486c5001e03ec0c041e7957e13440f341f782322a0a0e2ca631e6a1c1c3498a950257395c54140cd8d421afc004406189a237d200ccf451dd1002e0fb8a63047607141228257001610641018409007609ac37f806115d2284c50880cd1626058c1708975134242e40cb89b6801700ec00580fd0742095c135817704da18546d484c5003204ac568401984d605dc1d0826d1b520bd430a89fd04ce00c40b182e11fc20e44134851902ea393478082bd053e006467a8d3b046219bc19980d704ba092c4fa426d883e3c8444e426ba1423422134c16303361464150829908f6393400c81e284cf080c1858ac70996090c095861515e103f637f889d01fa2a9212fc2ed1b89095e01d800b15321bfc44e8abb0e0e094e1d082518d261be4123c7711a120f4420f817708d23a92122ca630476091c12242498ba202e44c24247952a341454142459582046455742438a5a17247968f1a838b298c12186ff1e6a2c2438386930df241b47338edf1546031c1a983a1038a0fc2121cab9122a298a11dca63007607dc5868b191c1e2bb401882e104761bfc44e8fbb00c22c543838aa9018e0e8403182f51e0208c415e423b961a2c7c11cc89d0e0e1a4c72b8ad2846f01ac04442338ba2102478d87090e361fbc6cf42038872080a118c43f13fa067426c8d9500ea38da095c89d02561c1a117c5850b0e0b1a108c3870a79080626782ee83ef08041088a771f922bac183822103ee2c6a110ca77113a1c1c3498220842338747e48a6d042208b62688a0d113908ae124819a842338745368aef113a1c1c34982108443395c56842119cae2b1a101cf451e950806539803b03f22c3c0fecee90e0e1a4c4b541f989a229cc0318f670e0e2c24593811108262c420fbc6ff1f762c4c0d78aa683e7115419841ef8e0e0ca20f6c9e71a2a063a0f4c1071361079e0318a6683bf02e460d41d78d4a09ea0eac03102aa075207ec7070d261be47338edf018e0d4c03182fd01fa36020eac30502de238c22c83431d1e13dc2f180dc83a339dc434417182e2179475741c78a4a39e20dfc52d037d071630a841f0ee1048e17081630062114c0908e59024605b46f141bf880e3b0a01ec58d0b1212fa00cc019007904ce00c81328373006484140878032021a0d9c019051501ee00c807a8363006416741af8032388a0d6c0191431069e00c86da834b00642d941a380323aaa0cfc0191c71067600c8d12822f006408b418f80320c0a016c019005905ee2658fad1b4604b20bcc615083105261d08e27213d051e2fd830b1ade34441e5833b07e63e4a0a2c6930e45050e74e8e20827b1344031413189a228343af412d8a563402095cd230df2376c7e783d08253107c1f641199cae3a34477411380760c441918eb10e0e05dc34986f91cce0f440638469013e028428c806f1a790446268843a81fb38d41f840ed8c2a19c2075c3951d31039e2e884e50e8e3f4206ec121002e04042bf8554816315fc0df40a3826212ac6a5409382fa3b42048c52f1b2d02166ea8dca80f3015c1d28e7280eb15ec6e140738676396202fccab07ea32b2027ce670d261c1c774402b83fa04547bb402986160b2a012c9771a96024a00fc52b21323a0476b807904ea071a00cc01f0052009402782fb05e20aac15782ad003200ac32f82e3096212b4277851300e60f4c1af805f190e32a41ab88c9118e1404467405f80e60094027801f00560bec32f802905560ab417184ad0a260fcc152805f06ae322464185210f1224041ec8d2c80e70094027801f00560bec32f802905560ab417184ad0a261664258866b00920064157808500ea01cc1d98347082a328c6478521111203ac3ed407380e6007c01482ab055a0b8c25880190092021403a836d04050216012804f003e00ac17d865f00520aac15682e3095a144c1788019096213bc1f98c871952324c18a850906421c1c48c8b6c80e70094027801f00560bec32f802905560ab417184ad0a260bc400c84b109de0fcc02f8c87194232a46498315082a0c8464d887d15d9017e012804f003e00ac17d865f00520aac15682e3095a144c2588019055e)) (q (ReplayFast.packedGroup 6 0x3a0401487090b0e11b43f786bf016e02a477f80e30996068469c812f1cc1061e599803303a2003a0a3ce951e0d04f6059813c81c700cc434870d0e2e1c243f7871b007614ac01484691dae05dc74083532132032406387071dfe1a644a4801f02aa2efc5dc8b99144608dc1d087711d4a028430483f31782038c5db413d966600cc007830b00b314ac02c41118222040400780330cfe007c0aa89a71aca02d45ee8bc30a5621a484c8bb30e12031c26587ef1b7e407a088c0b30203003c019867f1651032e22981d68067007c065800f020204442448f0902020444170801f08a6396419d8489019600cc59a8c01177a395c34d84028223032c0198b350d32302a080c00f12ce032e162801f006613ec08080cb13fa044409e81d514361a64519413d96521a645ee4111801e071c5a040cb806613ec00f82c50196040400781110d3204c605b8b2e819700cc27d801f058a032c080811197fe2ccc0e98bba820305bc0aa802f089a417c52c812102963fcc6b181010336122c0c384bb0396381481e85a08197003c73f8ea8806700cc60789fd006604c400f800f1e2e04445ef83051a5e029c0aa8b31166a38b451a80cb0736067c050806f03e904c600780331e1204460198b35016740cc0074033803e05bc0aa8033005e387c1628e1d016638fc22c8f3913023032019c033027a04445f0800f028e3fd2019c13d022200cc00741118222007c1848dfb085613440b78f29003a003c05a8221179a2f0c2978f5e8223003c05b8b2f007626945a08f6702622ff42978111180904f609e800f166e1d645f0413d801e007c0e1801d02de41941848dfb085607dc3ac8bdd001e1d6401d82c51ece2f8c5ed852f027907de007830b1fb61bdc5b8852f00b1070e0e1800f0eb208b45ec41c3965e275c00740cb88be301a031c0b7016a31fa019c0b71805003e531803303ee003c00f8063003a2a4a031c03314c600ec7518a9080672a54531803b04a6092c531800f003e018c697803313fa0b141ca80cb08ea114c7758343047e080401d830b06463ac438381770d261be47338edf07a2031c1a984691b2a36ec11b40cb846228541258a63001e007c0318d2f13fa0c2c0758b1d033a1c1c34986f920da3b7c553835304ad018e0318a630076094a027c0c7009d018e0fc8a63001e03ac5498201003e07e4531800f01d62a4c01d8051072a0f4c118830b05520c8c75880cb0e121c1c0bb83f30fde1a4c37c8e6720da3b7c1e880c706a611a411b86091522055c03184c505de070c5788a9f02260ed456c4113803e055c23a830b06461c1c3498e67018e407c05e84510225070e18583230e0e1be4117870d0e2e1c24377823109f6003c1d4801f152e070c1478293208d070e19686550cae171c2e186d503860dac15a423194c600ec118825281430e6c182803302da02f480f86070142111c013806f042e25f2118c00f04a2007c6978a63007607e41d489fd06160aa41e9839501d6091412e886921323ac474080cb00521c2438680c7019205dc1a9858707e611a423687171b2a08dc304825714022ab454d859306aa398432985ab04621b5212bc395060a095a12ec00f14c603ac1ca8251060a007c69781f913fa285c59080910e0e1a4c37c906d1dbe2aa41a9825780ae067c6da8ef884a73d9c547425183f22a4c1858d21150d092e54981f994c61344505413d835a0b8c451400f827a298c01d82c5001e3a8c54a413d94c600ec162800f027a3d9c0fc8b0d161221a484c87070192094c55141f994c600ec7b38a8f14c60c2c74387070df20f442348edf06a61a4c684817700763eec09e82a91d4a094420f83a10d3a2aa42658a9a827b04f4531803b03f104f61858e870e0e04f453142458a5614bc590423b8b9e10bc270420782e63bda100c52d152d0186184806083fb0cfc4f44141802a3b92071c5c90ca6195424880e304be138200fc1fd00170c2c00f814108020c84383800b09a2018c11c400b80160504185840106421c1c37c82391e2a3f9c54a41ef871208020a0c01f0472081c7f3800b02822c3c0f7852f1622044422f8b0883df134401d8fe706262c240888b1100c610340f7420786123f9c005823b09a23e5c122852f081e092c0d681af02222ab45e98ad70bb2032410780d50c36219410387e684971bfc7f38a8e848b04c411dcfe7001608ec2928a9484773f9c005840f06521c1c37c8f15152908e67f38a62846f0fc417e851a803f007c11b40eb9b3203ac06383530d2e399a11bcfe71525050601d8ea30015007e0058237001614ac21988690e121fbc857870d0d02050438386f91fce08e474083d10b0e11c4501801e8473002c295843310d21c243f790af1fce29a20a0c1410b2a129211bc8690e121fbc21988808463171c36f422189a241947cb8bd2840714842938b2083fb3f9c540400b9fce002a0f3c0f7011627420f0cebf1611076e2ee866e838b15fc1a5419d8a5a0c9a0c0c42b1cb101ce2158072828b0bcc1ce8d3b1e0104be27185ab065a0e4a096c38507ee36e4766412b81aa028207ec4cb02590026064820f0156002204ec7ef09960eac730400f951a002c0078a9114c6227453187070d26399c0638d0902ee0c2c3ad86f91f0a057423a89fd1dbe0f441a984690a32162c07e809d08a204bc0b6901120320a5c14d85a10256) (q (ReplayFast.packedGroup 6 0xac0238003143a01a45b2402b808e4244095804700a622b40018041011e0b7403082d3017e072441f802a811f2f1c60e8ae502be3142030c069008d014e0018061143a2d940d1805280c3011c848812b008e22b40018bc700a63074572819f191d014e0958047115a0c2402088d105ba0d0c16980bf02c200aa023c047000604ac75d805318822c0470d8cca80a7011c001812b1d76014c77e8b0480a7011c001805300c21d7455b40538006014a030c047086a1bdc0018a8a80a702dc5454047800604ac75d84d1008e295452b8ccb19222c1418388d1032e0cec611838b0201011e001805317ae011c4a481a2808f04ac18388d105ba3aec3eb80c300563c8c02389288057000c5e3812b05ba0b4402082d3060e37ac22188d10062391401581950332252475789370b6e01d2029c00309a204ac5eb805700820c1c4d48e0d1bd60b7416883a2800704ac0978003011e014c8488ebb115a01845a18b5f0e3a3bc434786870d821a7c5a2406180c22cec0e38b3c80c302a477886f700c21a2421a870901222d42047c12f212204ac097808f00a6000c45689fd00d22cfc5ad805b16a602a43478687081e083c360869f0129023e029800301c23fa45b4405394c6000e80580cd025604bc4568ebb00a606b45489091062204c454c8ab1116a2abc055820f1e6a1c2438386a10d26023c0018e8880a704ac0978ebb027a2c4c84888ad154e1c74029413d825604bc45680cd2122068455d8a99027a2ac20d0c4351bba3e3437a86ed154a2f2c360869f00122b3a034c0690255033680580cc81c304ac09788ad13fa068c5cd81a0819b04ac09780e1115a27f40348a9f158e03348488ad8819b0324055820f019a1a543548ed1082205dc7c78af080d322b41ca8069061223446f583450686110c2aa85e30c363abc0c58e6c81c304ac09788ad01b6070445681c301c22a7c0558ad881c30c2402088d105ba0bfc1a182d31ba205843f680e10f35070e45681a1153e2ba409e8ad8834322b417f8dd105ba02fc3e5419f9dea2792097c12b1d7604bc0cf81a10de62d3470d8b82834304bc531419f825e27f4095819f03422d9c0d181c28343067c09789fd02563aec20481d116d6068c0d041d183a2067c09789fd03aa068c5a48e931d2e1a3c34482e70d821c2404881d283ab074405b84090256067c09789fd03422d245ad805d0d1e1a3474b86c11a360b9c3aa81d396e23e3c0bb8ddb16a50746095819f025e27f426889fb14da065c01882dd0346077c06187cb057d067e097819f14da2d9c5b4830d1d2d067e4fe812b0346067a097c12b1d7604bc70781d1168204c45d741d1957204c458541c7816a3722097c31113fa04bc0d181c7204a04bc0e0c9fd03462a1a025c04b12fd04be188812b025e07040e181c79f0e2b9a0e1c9fd081e06820e0d025025627f40978409150e068602084d1060e00c44688deb05ba41bc22182d305a21f5c0618075057e1f4c20f8d0f0bba062c757412f825e0c440958419081e34440e0419f8342202c0cf41c183822b9a097c3111d2e04ac20c84090622227438487070e1e1c6c38286ad03822b6457480b901a604bc6eb41c185ba225c0d041a38256010418388d11bd60b7422182d305a205c403a41a189a20c1c4688deb03e638320cfc04100620b746c682d31c9a06c416e89fd09a2279c0cb80c30f95065e18380a11bd5061e21a8f5282bf017434786870d821a7c0044095812a344209ec0ab00a7014c4c64131881e3522097ce4707b904ae0198be500662cac01983111f0e2a22090c96503c5044e7078b0a80c33cec030402b82be00ac70a82c2807f00fc036802c822305cc7bc4033801e2a2c26881130066387c0078bc7024204441848dfb08563d945b24121801e2f1c019816f1c3e134409081110612068c6fd899b035e10ac6998aa10dee1ee440e4121801e00cc70f8111061237ec7f6842b0dee0482019c4d10066044e7cb8110806700cc08840af8742044c7364033806602bc02b84d10612068c0078fed165a37b401d800f0d2638ac5f940af801e2e7c08884d1061204bc0d18395001e2f1c54580af017e04ac3dd87bf0316065c73687c70d9e089c3e1412f801e2cb40078a8b001e2f1c0578a2d17e504ae18481c10afe17d41e74121801e1bfc6474019803207b2089c0c502550446019811109a2003c49c8d4300b904460078b2c820302dc68e40e39d06384a059c65b1d59028602b83a3031d013e498892d093624ca019c00f151500a62958eca803f14ac2908c0c801f00a400f800f009e08e4019848903d640ca019c239009e003c019867f1c922f0a027c029003e0554007816d0142029c05980e30912114c7808e0705e62e84027809e81c7003c019867f1766003c019867f014235944d3839b0166007c0b6802902aa3fec2658be101c605dc80c8be30a5a044a071c00f06161dba059c0a1003e00a40078101091204c2050c0b3003e05b40148155006600bc007830b0202114c09080f9164a017434786890d821c2472e819d167100a6007813d0052028405a8bcc8143061c01d8029027a04444a4801f0066003c29586991d020d4c05a897917363d9c7fa8a271a5e095c5e540298052061c09e81111292007c0aa800f015238f45d18a33009e0282014c187007604f40888033001e0c2c154852b10d2) (ReplayFast.packedGroup 6 0x5540b984d1205a04647798023023a02b4047824d017d00ae0018155000600640b980271d0600bc1fe84570056167c20d8273001237cc08281711336188c12a8349015a24ac4a9905712b22554319810a8057000c0aa8003003205cc0138e831a4a0244001827308ae00bc004802b02e640b4020806909a2025c2f28f711e1604e40f1835b05a601b402080db0092022204bc99b000500ae020802f02e6072c78f81b50046082c0158d170bca0e9c19a8786811f05cc74184d1205a04647798023023a0d2427a888704b603843e6402b82e604741308023044616f468b40278006115c00c84e90056107c01385a300d70a7c0554027804e00ac001801905ee0bcc274802f0082337c20f861502e613440e781cb036a0a740558209015e036404d402b89a200640138003005601ac0c4802f0082337c17980691be6064428a8e6d0902186c0f18f0b00f70d74036833880d7000c017804119be0bcc0b98043808201a40018155033601ac70c835d1fba0d42015c0030032009c27484571be605cc13981b5053609941308349174a03043ee8efb1a79009e20c80030032010c015829f07fa115c2d1802f0082337c17982f700d237cc1398349011e09fc03d808d004e020406b809f015a251a047c0031be6010c1a4802b02aa115c2d184d1005e0104026819120021452021c02b05360062015c003005e010466f84e905e60bdc22b80691be600ac2d1808f082e19bc02186110c2e0d2401380ff1e1638c40f1408f8006006402084e905ee05cc0478115022e098413280990181023e00180190056115c2d1802f0082337c03481730336386404b8081011d025e0208069005e010466f84e905ee37cc1a48097021e021c396409782e600541308265174a030404482171e1500ae20c8019000641dc0ac8173033613a40da8265014e07940e681cf005e010466f842b00d237cc112810509b613ec04b86290ce602a4288812501be0394207802b06ee249c4878565075a08d2072c9bf12de039449140df81be103c299802b0ea21ca408d812b01d203bc485412b86ee244a092c42b03e22f7206fc0df024a125c4b480e51219049649080e512d9037e4b984971379025e00c800302e613a40da826102b2089426884db1a8e144c04b851f009234941054097808204141668e2f1a4e0ff406f80970b522732090c4d113ce13c42fb8d3682330e7430240d99ee60362080c7570a8a005a021c6110c2e3c2c021802d00da0cdc09040e1a0f22e9a06fc9b7139a26bc81c819281af03041208ff8819b26744c88227133102fe1a487cc815f0104034802f009a0b4c08680871f5d02ae33b81790cdd0026020806900ae06a4004408986b6022200ac0151f4d002602b8008815319cc33b86171b6102564f6809513e219344e140958c8e191431f89c080fb252c4a1894480e30e7c7e140698b1e3e62030c1db1bf219ba023c6770c2237e200cc0c5003100ae01586f7056a2c0472d8b0280572b946468da1191d0066035804703d600640018e1f005610ac0308bd68057000c0aa8e0500562fd2023c1eb00322f1c03e842b008e01a403882a2811f012428f4071800605bc70f81910692343c0308e6d191a197449e4069800605545e381eb00fa10ac0b78e1f0542081403881911a1e01840348c96808f000c0aa816f005e04740138019178e07ac2688937008e086c1d2849280fb2524001816f09e2023c00b8d33033224da038c4e9005e356c0d2804f80460472015c04f005612844ad402b92c612744ae401980562524001816f1c3e09cc26887d7018601ac10d807d08ae0254017804102aa0d240558e13023a1df48078d551c5e066c0548019034e0bcc0388fc1013502ae26889e7004e008c00c82f309d23f0c7e34095800600ac0b7809481531e2c3da80e50f8d025606187d7081e106449f407d8056000c03e809502aa000c6fd82f702de3a7427884d10d4a005c6b185791af6066c717809b0c2a06ca04dc513059a0fc204ac00302de13c43be8f7d02aa005a03ec00302de13c470f815501861f5c00b8e050af235ec207807c80d7000c0b78155012100ae01583a1035e13444f3894900060314047845709d206ac30d85bf012a01ac04d8e051aaa1f74337841e812b000c4a480c5011e015c04a8041034d0256001802b015213444f380c50742252404781ab0c36145c0b78e1f032210ac06281eb092602aa047c16f011e025403540ab81561bdc6378b5b1cfe2272055cadd15b2383c53540a9830a035c057406b89a2279c0b78015004e01ac037811d024a3c2c0a98faf1c321872015c4d113ce25240018273018a00ac702809508ae403c70081bd0356073c0208e2f0a9a0aec20c898e812b05bc278808f1efa054c703408f828613c2015c0c509a2279c4a4800302de09cc01781551e1a04740488017004e115c700809f20ee023c7ba80df057600aa048c185012101f61a48419129e25541bc8908805701f401540919cda0a040cd408f89a2279c04781850231023e7ba804305a501a60f580c50c81014e2de821c808f03547a6821c8057106482740099c02345a001c12b008e22b40018053005604ac02388ad00063aec5d68a8b21222f1c0048dc916f9002602e86870d3e1a3c3608dc91846002462e40618dee2a2a015c02b0256011c456800300a742444fb402b80a6)))) (q (q (ReplayFast.packedGroup 6 0x29e2c780a682372e542938b9682332e542928b8e822f2e1c2928b82822b2e148288c6282233a446e684bc821f0fec66d40af9ada3992047c0b9011e02ba082c693020904365b080ec820b034c08280ec82172d2c09941058a0e3b42050c2d1060e115405041019ca6130a015c21d0b7600aa006cadf1762003455340a19c2e028207fce6915a9023e2e4852d025900f626a82f50882114c0ab82db007a360c0b68e6f0d4a119c169857f1b85004600882db05a2023a074c3f7189a2264074401185b6127c23c82d106ba0d6400885131116186c0a88d3b0979023e16d8551011d00fe20385c9007e06fa079c2db08f2114c0ab84bc801b0e2c26680551e0a1b0400686d281df0c3c80140ed870a3f52074cec50e11036e29580da81cf0c4482c40e5801e2bd2059c30d0165038e4ed8ea881c3003c5f340df85c205742298d830986382484285ae81b7039c3a382ed1b720c7a06cc00f1569035e188830d14e903561888a6e819b003c59540cb801e2dca05fc00f15f902ee0078bec81130c1c16e88d11bd61154044834a81670c4481d40b1801e2bfa057c31b07f20e1409380af0e32131c7ea40af81a60e1409380b90e321c8434987051faa1ab47158f0f00ca0f7c26480f300723af413b8290815314ac4e540a78b1a0b5a036c06d0e11028e0078ac88137057484e40999a52246a04bc00f15c502560078bea8123003c544408f8022278a044c32f0a3d01fe6f4826280f702ec847407185c201c472280751a621d8203ac031058233d46c6407180820b8425782d4809b3ad4058804c80db0014802406b9b0e3a4a02fc2eb0361014e1a9846905ad013e5358ab11b6e2b12023c0031529010e43e8ecc807f0b946f0403382fa2b1a015c0530436015c0c7402780aa07ba012c39f028900860ae80ca8033163c03a401789b201c2005c1050015004e3218f5880130b7420540038042000c0198009091a2f545a08a888007000c0b780330012009c00c80170bd217c4009865d05420094736818d1e8d009600980170066002401380190cba00ac2748003005e0a840b781910a3204d40714013802e1344001816f0026002401286150a2604d47594025802e000c0b780130066002401380190be217bc2e081551d6604d485b86dd130200fc63c4013802e002426880ed000600cc0048027003210ac0b78e1f002e17c42f785c102aa066c0c281830dd6004c01f82e3004a3814066403f995e32f457c8cb7070a0fdc05d8de0802f005c0198009004e006400184d102de062401781550322093c28a8135023900ae051818d0a31005e00b80219c3e000a00bc02b00660024001816f02aa3acc00b81350eae2604010402b8006055400180330012009c00c84eb08b2066c0c182e3008d009e4fe8a528033000c4cd80030086000c17b80190012009c30f858b0c363c2c015803f09da1114183802f09a2064428a8135027604740dc82e31c5d00fe00c80090006134401f86150ce2010a024c1c5028100fe00180430012000c22c82e3007d011e6928025004100fe268803f0012028c09f403f800600fc021c16f09e100fe001816f1a4a000c6f88009006600840cd818300490066001816f003100ae0178159021a00fc7d74019800600642688009005e055401580430542064428a81351c25010e0018009003213c4013802b01aa13440aa842b217a4194019819b0a22004c03f8e0503d603144978be88057000c00c84d102aa13c40048027217a419401990190a2201ac32f8c9f05c62724207805e804f134433840198012000c01984d11c3e05bc4cd84f1061210ac22284570ce2351c017815508360ff400c80270322145409a8487027604740ee82e312be38ba013c095196a32ec6458f5d198500663ab859f00320984009402195f22d0464240198eae167c03f4013978e31dc5e58f5d18d9002600180090026252423c90b70b62134444589e7089a09cc00c83510c2a047c25d8e090ada3bb484a85548033134423c888b216e279c2268d9304e63ab4059908d0cba3f5c023815b023e0d6c16c40138012296400140099292002400981ad000600642f789170bf622b469985e30bea00841ca804100d209cc2aa83591c860f141df83ed0efa0f247be888717a605bc49b401980120c2404b4013808201a4001802f00120c2413984d102de42440aa8e411336004c8328db3083a008c709802f004604740ff878e80270c24268816f212237ec4f3818920ca115c151815304e607240fd83971ba2004c0274009800600646f9802f008201a4004802b004e05540b984d1002e381c6b1823d06923e0c0388e431cc9009e0018207083e00bc0b98fa3008201a413980430c3e009c024855506b23c72024c173036e17dc13082851f01010e0018207083e010c0ac802f02e63e8c0a5804100d237cc13981e309e217dc2f28555073a01ea021c00302e60444001802f1f463a74021402b80920064015800302e60242015c02b00930554001402b800600640b9800902960104034802f1f4604440f1802b01021e1a015c0031be6002400c802f02e63e8c1a4814b008201a408881e30056081c20d872d0012000c00c8173005e3e8c139835b024100ae001801902e600241038100804f13442f2821500e100260208069000600bc6f9801902e609cc22b80271d0600240158d25083e) (q (ReplayFast.packedGroup 6 0x3442358005000e00040b5802704210036007800d003e00a60358a6e803f0c3c6d282e108a6372c1798d8302c60c3c20483250e0e1a4c386874d001e2bec56484c702fa024c286850f018e11a4304814507e100361878409064a1c2435f8689001e36945378ab5001a05f48288fad15f5003602d8ac88013003401480090166007c70e806f00be33741ff90b280df02cc0a181171e7d017e70e805f01a601bc767852520a23182037c7070d26024c5db405fa0a2317a00fc00d00520024059801f19ce043c02f8ce10a4a04c4192405f970a336c0698f95188638cc63140298012007c006802900be3b2419d90251b422e3202fc0b705ba2e546608cee8053003400480b300523874764833b00be36942928da11711017e764833b1c3a36846d2852520a23192014c00d001202cc00f802900be04646d2405f816636942928ceb009f40fc3924029801a02dc20480090166007c02082dd1f2a058c6c7808b00522e2c7498da519a21a3408d85c10d56346c07b8dd7051e0cec03a84190ced00f60378d3a80534094006c01f01122a4a004c00d00122c3c8058b868013022400f800d172a0c4474b89fd05ba0104053907f14f62c7c0048197113a3e14555400d801a00a400f8089061e0452014c01f01122c32006c00d02a2007c014816d1be631f402e86890e121a34355868b0e261a1c34f86930d1e1b0416e80411c5e022c18784091b4a03c472a80c7007a046463480a1099a05f40b39070807b0b7402082d306a6052a014c2dd008238bc6f982d306a627f42078a7900522b4c29284cd02fa2c640a581230e2203e4802400d801a0c3c16e804105a60d746c68da50a4a013c74d8d8f00be00f2050c1190eea30b202fc2dd00823634187800d1b4a14940278e9b1b1e112c16e804105a60d7400f89fd02b2149c187811b20a231aa027c01f05ba372c1838c0b05ba396402082d302c6040201ecfb11bcd0036207830f05ba01041698359003e27f405380290a4e149401e804f16322c745688009060e028429a800c809f0b740208d8d003e00f474d8d8f05a60d744fe844b02b2080a01ec52505ba010416989fd1b960c1c1018b1902c6055c41f8d8e80530c3c6c6846905ba010405383250e121c3438d874d0052002476481970676053454d804f1f6500a65698a79099a05f4286401f803e00f402f8cdd161e02a46228f95005239dc76740a9807a007c02f8cdd170e034c1ff8a5d161e28dc059804105ba016c343868d1cea1a4c355852b00523c3c7158ed102c600146c7808b009203d421590b90d5d017e01e801f05ba010402f8e2f009210ac0548521098e3c0c62f8ffb170102a629080a880bf033c01e801f01d2054c28e8cd907fe017a074c2dd0082058c6c7804908563ff2067c521007a007c054cb0914e6034c4d18ece807b007c01e80b3019e02a47ca80e881533e542048b1714f62c6c1c280a8819f2a5406780e9816e3a4c03586870d1a14ac68d8ced021a2e42067c48d05ba01040b18d8f011601242158409016e28dc0598e9300d641ac34786870d1a137436086930d5603c407b80e901a6033c5ac8a21169e35e485c8fac81d328dc5c68a5f188e319c7878d7921721dba054c52b064a3bfc383800701fd00f6099801f05ba00f47ca84091c221c1c263841901520414534805501d102a60548b12826714840354063885640ba01ec01f081200f402fc04105ba00c4817842b1b960bdc6c6805f05a500f6204803c8093010416e8dc6807b058c26d82dd205e10ac03884c2803f0b7402082d306a600f400f8b0f0266103c024815102da31fc783868b0d121c4c384814b1bfa338a024c03d003e103c5c389fd161e0b7402082d306b20d741a98d8d09b6029c02d868b0d1a39d480387130d5600a4674847d02c61cfc6c7808b02ba130c2278d3b0c2619d433783e50bc20964031907101e20324615401f803e05440ad803d02da018c02e868b0e2601ac2958049172232041888146809310242298048803f00f40ad801f00d5057616e859100ea0cec1bf401f8a5a27f426d801f00820b74169835d02c6363c04681571821056e01e8a9482b302340abc1631b1a11dc23e82dd00820b4c1ac835d014e072c5a5859b12fe130c0ba8d3b0bda184c849403d8d2200f2024c2dd1b960bdc72c804105a60d641a98d8d00620554024802d029634aa0a9cb4d1ff630c201ec03d0a420c3c2638d8d08d2103c5398e110e1a1d344a6850c807b1a4401e415185ba0104169835d1b1a27f40aa8e2f01ba108c2298fb10909037616e804105a60d6405380311cb2119c06e404f94ca05f454d403d861e131c2908d8d08d227f42078e110e1a1d34285850d04ee0f4c75087090fde3ffc7a8877f0db20b74817842b1cb20cec2e885c50b82182435f871b00820b4c0a68213007a013c729909314fa2b0c6db8ad6807b0b746e582f71cb2010416983591b1a00c40aa8049005a03e46958169007a2b120a5c2dd006205742298d830136130c19d8dbc828b394c25f414388120ffc5c040e381c62d020a0d0291a3104fe3838693012504f6295877282770c4419f8e4a82730a9c75484cd1d1504d621c8f8c82670c441878b8682631c243448f0900b904be0078afd123e2ad2096cda7159904ae3a190ae824f36d415e41258856380a090c00f15f5047e20a873f08c1) (ReplayFast.packedGroup 6 0x3247f5402380820b7416980811b1a11fc05383051a5e23440468eb900463c7a010c0cd002f039c003400b800e00040058ebb004200f40258b5f028e102400b404b807a001c000800b1d7600841888147179900f6010802b800e14ac0354021801600f40008ebb004200ac5c1403d80023aec02082dd1292000c01480191c5d00ae01080010016010416e8949005638bc00c8ebb17fd00ae0008003000e002c75d82dd008a01041698d8d08fe008418880a7129200c40148175084a040c6e98c6100b60bdc265876f0d12021c0bb8709033a012c67240218002002c75d804105ba001c4a4852b0042009c0aa8e2f00322d540158b5d1a063c1a015c4cb09c610ac72c8f2312ed009e29580011d76001c0018029169a42d45aa40218a560004005804105ba3aec0038949000600840138e2f00322f22013c029186e42d4625401980820b7416980811b1a11fc053830505fe1da469788d1011a006475c8d31039635d426c861b00560fbc1df85be80430164003401785ca01ea005c00f1656001c79b800f1e0e2f12003c00100062a4c00080071292003c005401385c2058c7f080311b523a941c882f51c9a3c0401e8300801700445444007800e2a42004c5ed06b21062003c00b000e00240b681550002004c2078949006214ac00b89fb14d20154265800f14de0b7402082d31c8a22941a9808b1efe0ca453a87090e160d6406e87ef0e2602bc215845b0702186c270891d0b2617048498a7c802f14ac188840f00120244192870b0e261c2402082dd05a60554722808b06a6002c54188a506fa0cec0c0809c801700240aa8001000e004c2078b0b14e60394566852b1e6a0b7402082d31c8a132c384870b06a6022c3f7871306fa0e0419d85910b263964588842b053e13842e080aa8013001c009840f12920004001803100120b74020804505a610940538d8d08d211fc6e982f700be3934043802d03620cdc0058a7715a20c442658243163a0a7c26b85ed029e078c055800d84123912005c40f000214ac0058a6714d210cc07e817b0e8a05dc38a8da9001a128a005c311002d00260058a91002600846c8800914dd00861888401002f2a0c66b8a808017004c54640078002000c549800700262524000800b0022114c01080e51e02037c17a818b001e36a45028a0714de2b6c0478af680172a14009800702aa002c20785d10172005c06d8a76802f001c00981550016005c16e840f062202e42e8889d1c961c2419d8e590856261200bc017001e2b6a005c40f161629cc56680e50a563cd426582dd00820b4c72287090e160d4c04587ef0e26138c039837c8013299c534830b19ad001e000800302ea004c0038b0d179e02e409082dd018a24ea003c013081e00040018175129200c4004801105c2058c072800b1fc21744027800f156a2b2401380070856130c361866512e1001e26585d10172092427386a90e82001c6918fe30335009e2e880b9018a2502004c013081e0004001805f004e2ac4562800915be29ac44e84330255009e009840f00be0004001802700820b7416980311b1a393423f8dd305ee06c404384251292174405c804d05ba01040538da909ae38640a78e45041203144948a9080bf2c2c5398ab9159a0c4466b404f81ca1024301841f13de14b4058404d8c06107c4e6402781ca002c00bc00f14de2be4188852b0465002e558800b15b5004e4a4800100620c140098d2f02aa024416e804105fe23446f58e4505a60b441a18447003234c441f8e7300f2186c0e581ff0efa008c1f7811d077e05b401580168027000400180911d7600a2006c59314f900265e7852b15bd00060048001009a02ea000c0090002003c013806300122cdc4a48013000200240078027009e017c0378c0f200e0034608406f80122fb202fc0091529009e0008009001e1234013815500862fb2009c00f0012000402f801300c712240aa80431989004e02f8009001e252400083050062013c17081631e0210fc15e844f06862a545f68041014e34ec59b800917a200240078bed1c8a022c02080a7181e00c4000894900123c1c05a840f200e1a3460886ab000e177c078801301a6302202fc009001e0004246802702aa010c5bd8cc715fa31ec02cc0b506220162021c3051bd639142238042804f123400480010052009a027c0291989009e6638afd1f3630fa004c00f0012013470e830f009e14940138b76809f103c5448e751655007e00f8a6e809b27f4000830505ba010446880a71d1e0d0c6b885e31bd6110c70e80431c8a065427a404385ba147c41f81cd090a3632004c00917d600248244029860a1c9a006c3051bd623441a182dd0082029c69d85df00621224026843f068a0a7c00980710e62424c1e0807e80130004006840f061e002459a9051177900360008a93081e002618280631bd5000600480e100020032013caf920a2316a00fcab51b6e2b22000c0090002033470e8091001e0c3c8288da50a4a316a000c001001b002405d400180120004007800d197e2de40278afa801b1484006800f16ea010c537400d88123844383800f020a2bdc7fd8c588003002400085210129001e14782990542079a000c009001a003c014830f1b4a283c1878409064a1c1c349870d0e9a1c2435f87ef001e281c5028afb15922be426380ef02fa024c11d8fbd1dba))) (q (ReplayFast.packedGroup 6 0x12c37e800a80a700743ad805280d3001418e804c80cb33e474d854305810006000893880c700047f6406180022f1a02fc00117e901660008bf680ab0004665405380023322027c00117ad01360008bb4809700045f9404980022fe2023c00117f500fe0008a2e8073000466740378002308a01ac001173d00ce0008c1680570004612402780023052011c001184d00860008cb2803f00045f2401d800232aa007c001175900360008b2c801700045f8400595160006006801d026e0004002800300162cda000c30f00160004007800d1fb6149404c400f800a0034007816f001600047ed8525061e103c00e80e31d8617ec813401d8016298a007c00b00023f6c2078f910e121bbc6ee8b22801b0004594800ba01600140238f351cee002c00f8005001e05bc2268e9d14b217040aa8e071eae3a4482f801d005e27f40018d63033600345a5810b05120a0c04680a5013602b409d80e4803f2a44005801f08563caa00fc00b1d521c1c34987090d7e0014007816f02aa0c440288eb31c0e03e454184cd02fa04e4049816b0706031c064820d014a29fa00bc08b0079003e8058005008e007c292800f168200aa007c00f000a007c29385250622103c00582a70046005c20c802103c2044c504816305be3e344ba842b020e40f426186c3135d0086007801f157201dc55d4017800a003c00580230082007c293852513fa01a4089816305be1d8416a835d06b211dc504847d0e7e00dc0e5861900c2129c2cc903d0222385c0dd85dd073e16fc10c87d70186383c03e8adc801f402c007840f15060c4419087090d7e36da007c00f1576034c4cb813f155d003e00b801f0a4a2d0400b801f0a4e0c444fe8001001e01040349051006a008462b400f802e003c188800120a2313a00bc01f0a4e0c44002840f00160c8438486ef002e0ada00fd00b000a011c01c8027006600e4013801f0622103c19287090d7e36dc096402380460392013c01f004e0c446d28bae804f007c01c83111b4e2ae200fcf4100720c440078a81081e0c9438486bf000a3d54215802702c63e7400f82df098625ec36181e8804f009c01cc02b000200140018f4115dd00ae015800a806f058c16f8041000a27f43b082d506ba0d6423b873f03c6166c261821f00c100d618880010a4a414462940338622061c5a0402b80020c448288bb2802f0cec2138a96800b005c78b80051525008616f82d5132a0b4a00bc00500022f7a002c0051e2e0004594900b000b005c0198021005600fc531800501223aec54a4005800a05b406983ff02c6035c2908e111dfe1c1c01a869300ca05dc80c8e110e0e1c14386874d0a42131c06b809105be182c0254005806e0244069802f07fe3aec04d8ae101163cd47b387090e1e001435f86ad01ea03c456a82291d8100de06b80d307fe3844383869300ca05fc04984c70a421c343a68fef0e1e1ab40178163006e03d4045909d014500de06983ff1c221c1c34980930a423bfc01c8037054e0144742838d071e3e3421b842d158a280c33d403f805600cc00b83ff007e0122025c50b00a60f82024c13501b23aec560403f9f56384200bc03300420004574800107fe29b400b80d31d762bbc70887070d26024c563403380422a3c5488fcb001500ae54780218056002c0108033007e103c01780911d761d8404d907f06a6022c72f403f801e29cc57a8ebb05be2c3c174852108d2253480a402b80160084015840f007e008c75d907f1f560c8201fc00f15ea2ae475d891f161d00ae0058021157a103c01f802b03fa354a015c0011fb60cfc015403f961604f455c402380463afa019c00b00423e7c548802b8a5610c415a86f10e1637f419483111b21008e18580d48043298c01080911d762a44810800a8043008c010802f012200ac04d876106ba02340aa829b16964042015c00b1522408453140218002012c015802100920b7c17484690002103c5368e110e1a1d340198fbc805700ac013ca911ede2a02011ca95004600fc013802f008201a44fe804d05be1d8404d835d011a072c104812512c1013654884311c05009e000840f14da38443838001158e05f4013403f800200fc025caef14f60504560403f804600fc024c91f150100fe020806913fa00042078ad90056384416f87610e120ba41ae87ef08fa3ffc7e285c1023e2bc2015c001081e2acc8174023817e003c53780231591009e3498d231fb23b72011c17d0a42131c477806d1d61008609780178002025a006c1d91e79002e0008a86800f0b7401889250019000600080030042001a004c16d0045001e59a89490002008400380110199001e0008949000e002c010802700560ea40b68155002e287c007806b16ee14b416e804105a639145c98d8d00924134004402b8016009c0b681550042005c4a4800100563aec7228023170500ae00b8021004e032c244800f16ed009e0108017000e0004001803100560b740208ebb05a600a45d88b571b1a2e0c26580fb00b611fc72680b7007e1a3c0428b930d820bdc0b2802d010e05dc19b802680570084066400988fe0a7c0049018804f0b7475d84250082009c16940098a2219d400480aa804f36a41b04021a016001a00bc02b002e000401082dd008214ac0058949004e05540b68e2f004601245aa842b0996138c6c2870d1b39012606e8048807b) (q (ReplayFast.packedGroup 4 0x31c7c581ff015e116c00a9042801f013c4a4800f0022004c0128016802725240078011002e3a4c343869f0d1e1b0401882dd1b1a008c1d4803100ca004a008c0690022005e00f8e250069004e03480170055003e4a480510026006c01280370052016c343868b0d26007405e801f055200ec73380c70c0e019c33e800f01f60132014c013004a018c02e801f062e00ec3478d85001e013402f843301f6042485740258052002a00dc949002601a400d8037003e00b401e401b9d261a3c3608d8500ae00c416e8041084a36341698049008a11fc08181b1001e013402f84331f5a42bc0bb85291b52011a009c05700620b840b18013003600dc7f0805b0d0e1a4c00f803b1c56012c0058305024d006e03480108027058c170806907523a4c343868d0d26346c0368061002200dc7f0801f1cce34240638177007a0094029801b0106004c0944053813e02940a4822a807b0ea4035403780d20122008c011009100ce0458e44805b0e84013c0b707523a4c3f88687018e1be43b88edf1c9e107a010d03f0d5200f200ec6f90d26014c00e83a1048d005e03484051c4a40fc01086a9002e3912011c2dd00823634169842508fe39346e982f7005a06c40339037004e00cc01b84cb1f5a39ec0bb85291b52008a036c0b5080a3b1c03983b880d7) (ReplayFast.packedGroup 3 0x680370006001478b8059009e003c4a4800b0022005c0aa806905ba01047228013002a0b4c040808d000e002400080c112520152004c1551c8a002400c4011880a00d40aa8e25004200cc00f400b801e2524008800a802b010c01c4013891203cc01c400b80ae01a4005803f0092122469783050736017c02684cb0026007c18b803b0dfe012c6da825701d63b8c1a9804708560b242948d7280270b7402082d311a20cbc7394011801e2524034803f0092013474984cb0d0e1a3407686ab1a36012c1d08011004e007a008c155016e101401782dd0082363472282d300da11fc045808106b20184078808d02da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22432 : (runProg 6 (evenMask 217) (s22432,get4 s22432 0) p22432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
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
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h10 h16 h22 h24 h36 h38 h44 h68 h72 h74 h80 h85 h88 h103 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u104 := (R u88 (R u72 (R u68 Z398 68) 72) 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22432 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4272,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z1424 91),(R Z6037 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2446 44),(R (R Z7280 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3207⟩,⟨⟨(R u91 Z548 91),Z4530,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1586 91),(R (R (R Z6903 u10 10) u70 70) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2639,Z7728,Z2639,Z2639⟩,Z3326⟩,⟨⟨(R u65 Z866 65),(R Z4720 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1903 101),(R (R Z7010 u70 70) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2811,Z3661⟩,⟨⟨(R Z1170 u24 24),Z5403,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7158 u71 71),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 (R u27 Z3003 27) 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4328 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1498 u85 85),(R Z6163 u71 71),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),Z7359,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3259⟩,⟨⟨Z668,(R Z4572 u36 36),Z668,Z668⟩,⟨(R u88 Z1650 88),(R (R Z6924 u70 70) u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2665,Z7760,Z2665,Z2665⟩,Z3443⟩,⟨⟨Z932,Z5037,Z932,Z932⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7035 u70 70),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2862,Z3749⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5466 u22 22) u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z7182 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3101 u108 108),Z4092⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4400,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1529,Z6495,Z1529,Z1529⟩,⟨Z2571,(R Z7540 u104 104),Z2571,Z2571⟩,Z3276⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),Z4620,(R (R (R Z719 u70 70) u74 74) u80 80),(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨Z1762,(R Z6957 u70 70),Z1762,Z1762⟩,⟨(R Z2698 u120 120),Z7789,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3524⟩,⟨⟨Z1004,(R Z5100 u22 22),Z1004,Z1004⟩,⟨(R u44 Z2131 44),(R Z7059 u71 71),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z2931 121),Z3810⟩,⟨⟨(R Z1358 u74 74),Z5735,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2368,(R (R (R Z7226 u10 10) u74 74) u85 85),Z2368,Z2368⟩,Z3158,Z4140⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z4476 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1548,Z6696,Z1548,Z1548⟩,⟨Z2590,(R Z7619 u85 85),Z2590,Z2590⟩,Z3297⟩,⟨⟨(R u16 Z778 16),Z4676,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u68 Z1860 68),(R Z6990 u70 70),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2774 u38 38),Z7837,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3614⟩,⟨⟨(R u88 Z1033 88),Z5184,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z2219 u108 108),(R Z7127 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2951 57),Z3854⟩,⟨⟨(R u91 Z1392 91),(R Z5788 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2407,(R (R Z7255 u10 10) u74 74),Z2407,Z2407⟩,Z3188,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4288,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1430 91),(R Z6077 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u16 Z2450 16),(R (R Z7285 u10 10) u74 74),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3211⟩,⟨⟨Z560,(R Z4540 u120 120),Z560,Z560⟩,⟨(R u91 Z1596 91),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2645,Z7739,Z2645,Z2645⟩,Z3373⟩,⟨⟨(R (R Z906 u2 2) u22 22),Z4914,(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R u101 Z1939 101),(R Z7022 u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2824,Z3690⟩,⟨⟨(R u88 Z1229 88),Z5409,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u37 Z2284 37),(R Z7163 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3029 91) 121),(R Z3958 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4344 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1503,(R (R Z6194 u10 10) u74 74),Z1503,Z1503⟩,⟨Z2537,Z7385,Z2537,Z2537⟩,Z3264⟩,⟨⟨(R u16 Z673 16),(R Z4580 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6929 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2676,Z7766,Z2676,Z2676⟩,Z3470⟩,⟨⟨Z936,(R Z5078 u36 36),Z936,Z936⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z7043 u10 10) u71 71) u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2870,Z3756⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z5488 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R (R Z7204 u10 10) u74 74),Z2329,Z2329⟩,(R u57 Z3106 57),Z4100⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4420,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1534,(R Z6540 u104 104),Z1534,Z1534⟩,⟨Z2578,(R Z7578 u85 85),Z2578,Z2578⟩,Z3280⟩,⟨⟨(R u16 Z726 16),(R Z4636 u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1787 u36 36),(R (R Z6962 u70 70) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2708 37),(R Z7803 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3564⟩,⟨⟨(R (R Z1015 u4 4) u24 24),(R Z5154 u36 36),(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z7085 u71 71),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2935 121),Z3816⟩,⟨⟨(R u91 Z1378 91),(R Z5769 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,(R (R Z7242 u10 10) u74 74),Z2377,Z2377⟩,Z3172,Z4148⟩⟩,⟨⟨⟨(R Z429 u10 10),Z4490,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1554 27),(R (R (R Z6888 u70 70) u71 71) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,(R Z7627 u85 85),Z2594,Z2594⟩,Z3306⟩,⟨⟨(R u16 Z787 16),Z4684,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 Z1882 37),(R Z6996 u70 70),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2796,Z7842,Z2796,Z2796⟩,Z3619⟩,⟨⟨(R Z1067 u22 22),Z5201,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u44 Z2224 44),(R Z7132 u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2955 57),Z3861⟩,⟨⟨(R u27 Z1396 27),Z5820,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,(R (R Z7261 u10 10) u74 74),Z2427,Z2427⟩,Z3195,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4300 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1469,(R Z6081 u70 70),Z1469,Z1469⟩,⟨(R u44 (R u16 Z2454 16) 44),(R (R Z7292 u10 10) u74 74),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3239⟩,⟨⟨Z640,Z4552,Z640,Z640⟩,⟨(R u16 Z1618 16),(R (R (R Z6913 u10 10) u70 70) u74 74),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2649,(R Z7744 u104 104),Z2649,Z2649⟩,Z3380⟩,⟨⟨Z920,Z4988,Z920,Z920⟩,⟨(R u37 Z1962 37),(R Z7026 u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2850,Z3726⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R (R Z5433 u22 22) u36 36),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u37 Z2291 37),(R Z7168 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3052,Z4056⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4360 u22 22),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1512,(R (R Z6210 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2553,(R Z7495 u85 85),Z2553,Z2553⟩,Z3268⟩,⟨⟨Z680,Z4592,Z680,Z680⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6948 u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2687,(R Z7773 u104 104),Z2687,Z2687⟩,Z3495⟩,⟨⟨(R u91 Z971 91),(R Z5084 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2096 121),(R (R (R Z7048 u10 10) u71 71) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2881 u24 24),Z3776⟩,⟨⟨(R Z1330 u10 10),(R (R Z5613 u36 36) u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2345,(R (R Z7211 u10 10) u74 74),Z2345,Z2345⟩,(R u121 Z3132 121),Z4116⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4436,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1540,Z6564,Z1540,Z1540⟩,⟨Z2582,(R (R Z7589 u85 85) u104 104),Z2582,Z2582⟩,Z3284⟩,⟨⟨(R u16 Z732 16),Z4650,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1812 u103 103),(R (R Z6967 u70 70) u85 85),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 Z2729 101),(R Z7807 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3572⟩,⟨⟨(R u88 Z1022 88),Z5165,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z7094 u71 71),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2942 121),Z3827⟩,⟨⟨(R u91 Z1382 91),(R (R Z5775 u36 36) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,(R (R Z7246 u10 10) u74 74),Z2381,Z2381⟩,Z3178,Z4160⟩⟩,⟨⟨⟨(R Z455 u74 74),Z4504,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1564 27),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2604,Z7693,Z2604,Z2604⟩,Z3313⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4692,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 Z1890 101),(R Z7000 u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2801 u120 120),Z7849,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3635⟩,⟨⟨(R u88 Z1136 88),(R Z5320 u22 22),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z2230 44),(R Z7136 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2975 121),Z3868⟩,⟨⟨(R u27 Z1400 27),Z5850,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2434 u103 103),(R (R (R Z7266 u10 10) u74 74) u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3199,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4316 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1489,(R (R (R Z6102 u10 10) u71 71) u74 74),Z1489,Z1489⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z7343,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3247⟩,⟨⟨Z650,(R Z4563 u36 36),Z650,Z650⟩,⟨(R u88 Z1641 88),(R Z6918 u70 70),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2656,Z7755,Z2656,Z2656⟩,Z3386⟩,⟨⟨Z927,Z5022,Z927,Z927⟩,⟨(R u37 Z1972 37),(R Z7031 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z2857 u103 103) u120 120),Z3742⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5444 u22 22) u36 36),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u101 Z2310 101),(R (R (R Z7175 u10 10) u74 74) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3089,Z4080⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4376,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1524 u22 22),Z6362,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2560,(R Z7523 u104 104),Z2560,Z2560⟩,Z3272⟩,⟨⟨(R u16 Z687 16),Z4604,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z6953 u70 70),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R Z2694 u120 120),Z7784,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3512⟩,⟨⟨(R u91 Z980 91),(R Z5091 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2112,(R (R (R Z7052 u10 10) u71 71) u74 74),Z2112,Z2112⟩,(R u57 Z2916 57),Z3787⟩,⟨⟨(R Z1354 u74 74),(R (R Z5713 u36 36) u120 120),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2355 u38 38),(R (R (R Z7222 u10 10) u74 74) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3144 121),Z4128⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z4460,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1544,(R Z6618 u104 104),Z1544,Z1544⟩,⟨Z2586,(R Z7600 u85 85),Z2586,Z2586⟩,Z3291⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4662,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R Z1817 u103 103),(R Z6982 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2740 101),Z7833,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3591⟩,⟨⟨(R u68 Z1029 68),Z5177,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2207,(R (R Z7105 u71 71) u85 85),Z2207,Z2207⟩,(R u57 Z2947 57),Z3835⟩,⟨⟨(R u91 Z1388 91),(R Z5780 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2394,(R (R Z7251 u10 10) u74 74),Z2394,Z2394⟩,Z3182,Z4168⟩⟩,⟨⟨⟨(R u27 Z531 27),Z4520,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1572 27),(R (R Z6898 u70 70) u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2626,Z7701,Z2626,Z2626⟩,Z3317⟩,⟨⟨Z830,Z4708,Z830,Z830⟩,⟨(R u101 Z1898 101),(R Z7005 u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2805 u120 120),Z3642⟩,⟨⟨Z1160,(R Z5377 u36 36),Z1160,Z1160⟩,⟨(R u44 Z2239 44),(R Z7142 u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2979 121),Z3879⟩,⟨⟨(R u27 Z1404 27),(R Z5863 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u16 Z2439 16),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3203,(R Z4256 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4276 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1426 91),(R (R Z6049 u70 70) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2447 44),(R (R Z7281 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3208⟩,⟨⟨(R u91 Z554 91),Z4532,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1590 91),(R (R (R (R Z6904 u10 10) u70 70) u74 74) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2641,(R Z7733 u104 104),Z2641,Z2641⟩,Z3339⟩,⟨⟨(R Z878 u85 85),Z4724,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z7011 u70 70) u104 104),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,Z2813,Z3663⟩,⟨⟨(R u88 Z1181 88),(R Z5404 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2276,(R Z7159 u71 71),Z2276,Z2276⟩,(R u57 (R u27 Z3012 27) 57),Z3884⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4330 u22 22) u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1499 u85 85),(R (R (R Z6184 u10 10) u74 74) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),(R Z7373 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3260⟩,⟨⟨Z669,(R (R Z4574 u36 36) u120 120),Z669,Z669⟩,⟨(R Z1655 u80 80),(R Z6926 u70 70),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2668 u36 36),Z7761,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3446⟩,⟨⟨Z933,(R Z5038 u120 120),Z933,Z933⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z7039 u10 10) u71 71) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2864,Z3750⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5472 u22 22) u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),(R (R Z7184 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3102 u108 108),Z4094⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4404,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1530,Z6528,Z1530,Z1530⟩,⟨Z2573,Z7554,Z2573,Z2573⟩,Z3277⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4624,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1763,(R Z6958 u70 70),Z1763,Z1763⟩,⟨(R Z2699 u120 120),Z7790,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3539⟩,⟨⟨(R Z1011 u24 24),(R Z5117 u36 36),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2148,(R Z7064 u71 71),Z2148,Z2148⟩,(R u121 Z2932 121),Z3811⟩,⟨⟨(R u27 Z1368 27),Z5736,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2371,(R (R Z7238 u10 10) u74 74),Z2371,Z2371⟩,Z3160,Z4142⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4480,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1549,(R (R (R (R Z6884 u10 10) u70 70) u71 71) u74 74),Z1549,Z1549⟩,⟨Z2591,(R Z7620 u85 85),Z2591,Z2591⟩,Z3300⟩,⟨⟨(R u16 Z780 16),(R Z4678 u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6992 u70 70),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7838,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3615⟩,⟨⟨(R u88 (R u68 Z1034 68) 88),(R Z5187 u120 120),(R u88 (R u68 Z1034 68) 88),(R u88 (R u68 Z1034 68) 88)⟩,⟨(R Z2220 u108 108),(R Z7128 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2952 57),Z3858⟩,⟨⟨(R u91 Z1393 91),Z5789,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,(R (R Z7256 u10 10) u74 74),Z2414,Z2414⟩,Z3192,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4290,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1446,(R Z6078 u70 70),Z1446,Z1446⟩,⟨(R u16 Z2451 16),(R (R Z7287 u10 10) u74 74),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3219⟩,⟨⟨Z565,Z4542,Z565,Z565⟩,⟨(R u91 Z1597 91),(R (R (R (R Z6909 u10 10) u70 70) u74 74) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2646,Z7740,Z2646,Z2646⟩,Z3375⟩,⟨⟨(R (R Z908 u2 2) u22 22),Z4935,(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨(R u37 Z1959 37),(R Z7023 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2827,Z3691⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z5412 u120 120),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u37 Z2285 37),(R Z7164 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4050⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4346 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1504,(R (R Z6196 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2541,Z7386,Z2541,Z2541⟩,Z3265⟩,⟨⟨(R u16 Z674 16),(R Z4584 u36 36),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6930 u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2677,(R Z7770 u104 104),Z2677,Z2677⟩,Z3472⟩,⟨⟨(R u27 Z941 27),Z5081,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u57 Z2067 57),(R (R (R Z7044 u10 10) u71 71) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2871,Z3757⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z5492 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2335,(R (R Z7205 u10 10) u74 74),Z2335,Z2335⟩,(R u57 Z3111 57),Z4104⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z4424,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1535,Z6556,Z1535,Z1535⟩,⟨Z2579,(R Z7582 u85 85),Z2579,Z2579⟩,Z3281⟩,⟨⟨(R u16 Z728 16),Z4640,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1788 u36 36),(R (R (R Z6963 u70 70) u85 85) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2710 37),(R Z7804 u104 104),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3566⟩,⟨⟨(R u68 Z1018 68),(R Z5155 u36 36),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7086 u71 71),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2937 121),Z3823⟩,⟨⟨(R u91 Z1379 91),(R (R Z5770 u36 36) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,(R (R Z7243 u10 10) u74 74),Z2378,Z2378⟩,Z3173,(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4492,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1558 27),(R (R Z6890 u70 70) u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2595,(R Z7631 u85 85),Z2595,Z2595⟩,Z3309⟩,⟨⟨(R u16 Z789 16),Z4686,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 Z1883 37),(R Z6997 u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2797,Z7843,Z2797,Z2797⟩,Z3620⟩,⟨⟨Z1068,(R Z5276 u36 36),Z1068,Z1068⟩,⟨(R u44 Z2226 44),(R Z7133 u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2956 57),Z3862⟩,⟨⟨(R u27 Z1397 27),Z5829,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2429 u103 103),(R (R Z7262 u10 10) u74 74),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3196,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4304,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1470,(R Z6083 u70 70),Z1470,Z1470⟩,⟨(R u16 Z2455 16),Z7310,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3240⟩,⟨⟨Z642,(R Z4556 u36 36),Z642,Z642⟩,⟨(R u16 Z1622 16),(R (R (R Z6914 u10 10) u70 70) u74 74),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2651,(R Z7745 u104 104),Z2651,Z2651⟩,Z3382⟩,⟨⟨Z922,Z5010,Z922,Z922⟩,⟨(R u37 Z1969 37),(R Z7027 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2853 u103 103) u120 120),Z3727⟩,⟨⟨(R u88 Z1238 88),(R Z5436 u22 22),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2299,(R Z7169 u71 71),Z2299,Z2299⟩,(R u44 Z3069 44),Z4060⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4364 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1513,(R (R Z6220 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2554,Z7512,Z2554,Z2554⟩,Z3269⟩,⟨⟨Z681,Z4596,Z681,Z681⟩,⟨Z1712,(R Z6949 u70 70),Z1712,Z1712⟩,⟨Z2688,(R Z7774 u104 104),Z2688,Z2688⟩,Z3508⟩,⟨⟨(R u91 Z973 91),Z5085,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2100 121),(R (R (R Z7049 u10 10) u71 71) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2883 u24 24),Z3780⟩,⟨⟨(R Z1331 u10 10),(R Z5616 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2348,(R (R (R Z7217 u10 10) u74 74) u85 85),Z2348,Z2348⟩,(R u121 Z3136 121),Z4120⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4444,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1541,(R Z6570 u104 104),Z1541,Z1541⟩,⟨Z2583,(R Z7593 u85 85),Z2583,Z2583⟩,Z3285⟩,⟨⟨(R u16 Z733 16),Z4652,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1813 u103 103),(R (R Z6968 u70 70) u85 85),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 Z2732 101),(R Z7809 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3574⟩,⟨⟨(R u88 Z1026 88),(R Z5174 u120 120),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2170,(R (R Z7097 u71 71) u85 85),Z2170,Z2170⟩,(R u121 Z2944 121),Z3829⟩,⟨⟨(R u91 Z1383 91),(R Z5776 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,(R (R Z7247 u10 10) u74 74),Z2382,Z2382⟩,Z3179,Z4162⟩⟩,⟨⟨⟨Z512,Z4508,Z512,Z512⟩,⟨(R u27 Z1566 27),(R (R Z6895 u70 70) u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2616,Z7695,Z2616,Z2616⟩,(R Z3314 u120 120)⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4696 u120 120),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 Z1891 101),(R (R Z7001 u70 70) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2802 u120 120),Z3637⟩,⟨⟨Z1139,Z5366,Z1139,Z1139⟩,⟨(R u44 Z2233 44),(R Z7139 u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2976 121),Z3874⟩,⟨⟨(R u27 Z1401 27),(R Z5853 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2435,Z2435⟩,Z3200,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4320 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1494 u85 85),(R (R (R Z6104 u10 10) u71 71) u74 74),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7349,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3251⟩,⟨⟨Z656,(R Z4564 u36 36),Z656,Z656⟩,⟨(R u88 Z1643 88),(R (R Z6919 u70 70) u85 85),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2658,Z7756,Z2658,Z2658⟩,Z3390⟩,⟨⟨Z929,Z5026,Z929,Z929⟩,⟨(R u37 Z1973 37),(R Z7032 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2858 u103 103),Z3743⟩,⟨⟨(R (R u88 Z1249 88) u120 120),(R Z5452 u22 22),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u101 Z2311 101),(R (R Z7177 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3096,(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4380,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1526 u22 22),(R Z6370 u104 104),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2563,Z7525,Z2563,Z2563⟩,Z3273⟩,⟨⟨Z691,(R Z4608 u120 120),Z691,Z691⟩,⟨Z1752,(R Z6954 u70 70),Z1752,Z1752⟩,⟨(R Z2695 u120 120),Z7786,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3515⟩,⟨⟨(R u91 Z982 91),(R (R Z5092 u22 22) u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2117,(R Z7054 u71 71),Z2117,Z2117⟩,(R u57 Z2925 57),Z3792⟩,⟨⟨Z1355,(R Z5716 u36 36),Z1355,Z1355⟩,⟨Z2356,(R (R (R Z7223 u10 10) u74 74) u85 85),Z2356,Z2356⟩,(R u121 Z3149 121),(R Z4130 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),Z4464,(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38)⟩,⟨Z1545,Z6662,Z1545,Z1545⟩,⟨Z2587,(R Z7601 u85 85),Z2587,Z2587⟩,Z3293⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4664,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1847,(R Z6983 u70 70),Z1847,Z1847⟩,⟨Z2753,Z7834,Z2753,Z2753⟩,Z3596⟩,⟨⟨Z1030,(R Z5179 u120 120),Z1030,Z1030⟩,⟨Z2211,(R Z7118 u71 71),Z2211,Z2211⟩,(R u57 Z2948 57),Z3837⟩,⟨⟨(R u91 Z1389 91),(R (R Z5783 u36 36) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,(R (R Z7252 u10 10) u74 74),Z2401,Z2401⟩,Z3184,(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u91 Z541 91),Z4524,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1580 91),(R (R Z6899 u70 70) u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2627,Z7703,Z2627,Z2627⟩,Z3319⟩,⟨⟨(R u1 Z836 1),(R Z4710 u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1899 101),(R Z7006 u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2806,Z3645⟩,⟨⟨Z1162,(R (R Z5378 u36 36) u120 120),Z1162,Z1162⟩,⟨(R u44 Z2242 44),(R Z7143 u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2980 121),Z3880⟩,⟨⟨(R u91 Z1421 91),(R (R Z6032 u70 70) u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2440 44),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3204,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4280,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1427 91),(R Z6065 u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 (R u16 Z2448 16) 44),(R (R Z7282 u10 10) u74 74),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3209⟩,⟨⟨(R u91 Z557 91),Z4536,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1591 91),(R (R (R Z6906 u10 10) u70 70) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2642,Z7737,Z2642,Z2642⟩,Z3341⟩,⟨⟨Z883,Z4728,Z883,Z883⟩,⟨(R u101 Z1936 101),(R (R Z7012 u70 70) u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2815,Z3668⟩,⟨⟨(R u88 Z1183 88),Z5405,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u37 Z2278 37),(R Z7160 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3014 27) 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4332 u22 22) u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1500,(R (R Z6190 u10 10) u74 74),Z1500,Z1500⟩,⟨(R u121 Z2519 121),(R Z7375 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3262⟩,⟨⟨Z670,(R (R Z4575 u36 36) u120 120),Z670,Z670⟩,⟨Z1659,(R Z6927 u70 70),Z1659,Z1659⟩,⟨(R Z2673 u36 36),Z7763,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3447⟩,⟨⟨Z934,Z5039,Z934,Z934⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R (R (R Z7040 u10 10) u71 71) u74 74) u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2865,Z3752⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z5474 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z7185 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3103 u108 108),Z4096⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4408 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1531,Z6536,Z1531,Z1531⟩,⟨Z2574,Z7555,Z2574,Z2574⟩,Z3278⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),Z4628,(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨Z1765,(R (R Z6960 u70 70) u85 85),Z1765,Z1765⟩,⟨Z2700,Z7792,Z2700,Z2700⟩,Z3543⟩,⟨⟨(R Z1013 u4 4),(R Z5138 u36 36),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z2160,(R Z7066 u71 71),Z2160,Z2160⟩,(R u121 Z2933 121),Z3813⟩,⟨⟨(R u27 Z1371 27),(R Z5760 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2374,(R (R Z7239 u10 10) u74 74),Z2374,Z2374⟩,Z3166,Z4144⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4486,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1552,(R (R Z6885 u70 70) u71 71),Z1552,Z1552⟩,⟨Z2592,(R Z7623 u85 85),Z2592,Z2592⟩,Z3302⟩,⟨⟨(R u16 Z783 16),(R Z4680 u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 Z1879 37),(R (R Z6993 u70 70) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7839,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3616⟩,⟨⟨(R Z1065 u22 22),(R Z5188 u120 120),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z2221 u108 108),(R (R Z7129 u71 71) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2953 57),Z3859⟩,⟨⟨Z1394,Z5793,Z1394,Z1394⟩,⟨Z2415,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2415,Z2415⟩,Z3193,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4292,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1447,(R Z6079 u70 70),Z1447,Z1447⟩,⟨(R u44 Z2452 44),(R (R Z7288 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3233⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4544,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1598 91),(R (R (R Z6911 u10 10) u70 70) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2647,(R Z7742 u104 104),Z2647,Z2647⟩,Z3376⟩,⟨⟨Z913,Z4945,Z913,Z913⟩,⟨(R u37 Z1960 37),(R Z7024 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2829,Z3694⟩,⟨⟨(R u88 Z1232 88),(R Z5431 u22 22),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u37 Z2287 37),(R Z7165 u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 (R u91 Z3040 91) 121),Z4052⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4348 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1506,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1506,Z1506⟩,⟨Z2547,Z7392,Z2547,Z2547⟩,Z3266⟩,⟨⟨(R u16 Z675 16),(R Z4586 u36 36),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6931 u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2681,(R Z7771 u104 104),Z2681,Z2681⟩,Z3475⟩,⟨⟨(R u27 Z945 27),Z5082,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u57 Z2076 57),(R (R (R (R Z7045 u10 10) u71 71) u74 74) u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2873,Z3763⟩,⟨⟨Z1307,(R Z5550 u36 36),Z1307,Z1307⟩,⟨Z2341,(R (R (R Z7207 u10 10) u74 74) u104 104),Z2341,Z2341⟩,(R u57 Z3112 57),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u68 Z191 68),Z4428,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1538,Z6561,Z1538,Z1538⟩,⟨Z2580,(R Z7587 u85 85),Z2580,Z2580⟩,Z3282⟩,⟨⟨(R u16 Z729 16),Z4644,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1799,(R (R Z6965 u70 70) u85 85),Z1799,Z1799⟩,⟨(R u37 Z2716 37),(R Z7805 u104 104),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3568⟩,⟨⟨Z1019,(R Z5156 u36 36),Z1019,Z1019⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z7089 u71 71),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2940 121),Z3824⟩,⟨⟨(R u91 Z1380 91),(R Z5772 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,(R (R Z7244 u10 10) u74 74),Z2379,Z2379⟩,Z3174,Z4154⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4496,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1559 27),(R (R Z6891 u70 70) u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2597,Z7688,Z2597,Z2597⟩,(R Z3311 u120 120)⟩,⟨⟨(R u16 Z793 16),Z4688,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 Z1885 37),(R Z6998 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2798,Z7844,Z2798,Z2798⟩,Z3632⟩,⟨⟨(R u88 Z1132 88),Z5293,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z2227 44),(R Z7134 u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2973 121),Z3864⟩,⟨⟨(R u27 Z1398 27),(R Z5847 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2430 u103 103),(R (R Z7263 u10 10) u74 74),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3197,(R Z4214 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4308,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1477,(R Z6088 u70 70),Z1477,Z1477⟩,⟨Z2464,(R Z7312 u104 104),Z2464,Z2464⟩,Z3245⟩,⟨⟨Z643,(R Z4560 u36 36),Z643,Z643⟩,⟨(R Z1628 u24 24),(R (R (R Z6915 u10 10) u70 70) u74 74),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2652,(R Z7746 u104 104),Z2652,Z2652⟩,Z3384⟩,⟨⟨Z924,(R Z5020 u36 36),Z924,Z924⟩,⟨(R u37 Z1970 37),(R Z7028 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2855 u103 103) u120 120),Z3737⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5441 u22 22),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u101 Z2304 101),(R Z7170 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u44 Z3072 44),(R Z4064 u22 22)⟩⟩,⟨⟨⟨Z88,(R Z4368 u22 22),Z88,Z88⟩,⟨Z1516,(R (R Z6224 u10 10) u74 74),Z1516,Z1516⟩,⟨Z2557,Z7513,Z2557,Z2557⟩,Z3270⟩,⟨⟨(R u16 Z685 16),Z4598,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6950 u70 70),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2689,(R Z7775 u104 104),Z2689,Z2689⟩,Z3509⟩,⟨⟨(R u91 Z977 91),(R Z5089 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2102 121),(R (R (R Z7050 u10 10) u71 71) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2884 u24 24),Z3784⟩,⟨⟨Z1344,(R Z5671 u36 36),Z1344,Z1344⟩,⟨(R Z2351 u38 38),(R (R (R (R Z7219 u10 10) u74 74) u85 85) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3137 121),Z4122⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4446,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1542,(R Z6614 u104 104),Z1542,Z1542⟩,⟨Z2584,(R Z7595 u85 85),Z2584,Z2584⟩,Z3288⟩,⟨⟨Z739,(R Z4658 u120 120),Z739,Z739⟩,⟨(R Z1814 u103 103),(R (R Z6969 u70 70) u85 85),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2734 101),(R Z7810 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3575⟩,⟨⟨(R u88 (R u68 Z1027 68) 88),Z5175,(R u88 (R u68 Z1027 68) 88),(R u88 (R u68 Z1027 68) 88)⟩,⟨(R u44 Z2172 44),(R (R Z7101 u71 71) u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2945 121),Z3830⟩,⟨⟨(R u91 Z1385 91),(R Z5778 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,(R (R Z7248 u10 10) u74 74),Z2388,Z2388⟩,Z3180,Z4164⟩⟩,⟨⟨⟨(R u27 Z522 27),Z4512,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1570 27),(R (R Z6896 u70 70) u71 71),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2621,Z7696,Z2621,Z2621⟩,(R Z3315 u120 120)⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4700,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 Z1892 101),(R Z7003 u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2803 u120 120),Z3639⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z5375 u36 36),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u44 Z2235 44),(R Z7140 u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2977 121),Z3875⟩,⟨⟨(R u27 Z1402 27),Z5854,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2436 44),(R (R (R Z7268 u10 10) u74 74) u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3201,(R Z4240 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4322 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1495 u85 85),(R (R Z6138 u71 71) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z7354 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3252⟩,⟨⟨Z665,(R Z4566 u36 36),Z665,Z665⟩,⟨Z1645,(R Z6921 u70 70),Z1645,Z1645⟩,⟨Z2660,Z7757,Z2660,Z2660⟩,Z3403⟩,⟨⟨Z930,Z5029,Z930,Z930⟩,⟨(R u37 Z1974 37),(R Z7033 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2860,Z3746⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5454 u22 22) u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z7178 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3099 u108 108),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4384 u36 36),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1527,Z6493,Z1527,Z1527⟩,⟨Z2568,Z7528,Z2568,Z2568⟩,Z3274⟩,⟨⟨Z707,Z4612,Z707,Z707⟩,⟨Z1760,(R Z6955 u70 70),Z1760,Z1760⟩,⟨(R Z2696 u120 120),Z7787,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3517⟩,⟨⟨Z985,(R Z5093 u22 22),Z985,Z985⟩,⟨(R u44 Z2119 44),(R Z7057 u71 71),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z2929 57),Z3795⟩,⟨⟨(R Z1356 u74 74),Z5733,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2366,(R (R (R Z7224 u10 10) u74 74) u85 85),Z2366,Z2366⟩,(R u121 Z3150 121),(R Z4132 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),Z4468,(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1546,Z6667,Z1546,Z1546⟩,⟨Z2588,(R (R Z7608 u85 85) u104 104),Z2588,Z2588⟩,Z3294⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4668,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u68 Z1848 68),(R Z6986 u70 70),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2755,Z7835,Z2755,Z2755⟩,Z3603⟩,⟨⟨(R u68 Z1031 68),Z5180,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2214,(R Z7122 u71 71),Z2214,Z2214⟩,(R u57 Z2949 57),Z3840⟩,⟨⟨(R u91 Z1390 91),(R (R Z5785 u36 36) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,(R (R Z7253 u10 10) u74 74),Z2404,Z2404⟩,Z3186,Z4178⟩⟩,⟨⟨⟨(R u91 Z544 91),Z4526,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1584 91),(R (R Z6900 u70 70) u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2630,Z7720,Z2630,Z2630⟩,Z3321⟩,⟨⟨(R u1 Z849 1),(R Z4712 u120 120),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u101 Z1901 101),(R Z7007 u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2808,Z3647⟩,⟨⟨Z1164,(R Z5379 u36 36),Z1164,Z1164⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7148 u71 71) u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2981 121),Z3881⟩,⟨⟨(R u91 Z1422 91),(R (R (R Z6034 u10 10) u70 70) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2441 44),(R (R Z7278 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3205,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4284,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1429 91),(R Z6067 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2449,(R (R Z7284 u10 10) u74 74),Z2449,Z2449⟩,Z3210⟩,⟨⟨(R u91 Z558 91),(R Z4538 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1592 91),(R (R (R Z6907 u10 10) u70 70) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2644,Z7738,Z2644,Z2644⟩,Z3372⟩,⟨⟨Z898,Z4732,Z898,Z898⟩,⟨(R u101 Z1937 101),(R (R Z7014 u70 70) u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2821,Z3689⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z5408 u120 120),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2281 37),(R Z7161 u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3015 27) 57),Z3891⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4336 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1501,(R (R Z6192 u10 10) u74 74),Z1501,Z1501⟩,⟨(R u121 Z2529 121),(R Z7376 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3263⟩,⟨⟨Z671,(R (R Z4576 u36 36) u120 120),Z671,Z671⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6928 u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2675,Z7764,Z2675,Z2675⟩,Z3469⟩,⟨⟨Z935,(R Z5052 u120 120),Z935,Z935⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R (R Z7042 u10 10) u71 71) u74 74),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2867,Z3754⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z5479 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,(R (R Z7187 u10 10) u74 74),Z2325,Z2325⟩,Z3105,Z4098⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4412,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1533,(R Z6538 u104 104),Z1533,Z1533⟩,⟨Z2577,Z7559,Z2577,Z2577⟩,Z3279⟩,⟨⟨Z724,Z4632,Z724,Z724⟩,⟨(R Z1786 u36 36),(R (R Z6961 u70 70) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2703 37),Z7794,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3563⟩,⟨⟨(R (R Z1014 u4 4) u24 24),(R (R Z5153 u36 36) u120 120),(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R Z2164 u108 108),(R Z7084 u71 71),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2934 121),Z3814⟩,⟨⟨(R u27 Z1377 27),(R Z5767 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,(R (R (R Z7240 u10 10) u74 74) u104 104),Z2376,Z2376⟩,Z3169,Z4146⟩⟩,⟨⟨⟨Z406,Z4488,Z406,Z406⟩,⟨Z1553,(R (R Z6887 u70 70) u71 71),Z1553,Z1553⟩,⟨Z2593,(R Z7625 u85 85),Z2593,Z2593⟩,Z3303⟩,⟨⟨(R u16 Z784 16),Z4682,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 Z1880 37),(R Z6995 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7840,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3617⟩,⟨⟨(R Z1066 u22 22),Z5190,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨Z2222,(R Z7131 u71 71),Z2222,Z2222⟩,(R u57 Z2954 57),Z3860⟩,⟨⟨(R u27 Z1395 27),Z5799,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,(R (R Z7259 u10 10) u74 74),Z2418,Z2418⟩,Z3194,Z4206⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4296,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1455,(R Z6080 u70 70),Z1455,Z1455⟩,⟨(R u44 (R u16 Z2453 16) 44),(R (R Z7290 u10 10) u74 74),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3234⟩,⟨⟨Z639,Z4548,Z639,Z639⟩,⟨Z1606,(R (R (R Z6912 u10 10) u70 70) u74 74),Z1606,Z1606⟩,⟨Z2648,(R Z7743 u104 104),Z2648,Z2648⟩,Z3378⟩,⟨⟨Z918,(R Z4987 u120 120),Z918,Z918⟩,⟨(R u37 Z1961 37),(R Z7025 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2830,Z3696⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z5432 u22 22),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u37 Z2290 37),(R Z7167 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4054⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4356 u22 22) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1507,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1507,Z1507⟩,⟨Z2552,(R Z7491 u85 85),Z2552,Z2552⟩,Z3267⟩,⟨⟨Z679,(R Z4588 u36 36),Z679,Z679⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6946 u70 70) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2682,(R Z7772 u104 104),Z2682,Z2682⟩,Z3491⟩,⟨⟨(R u27 Z954 27),Z5083,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2093 121),(R (R (R Z7047 u10 10) u71 71) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2876,Z3775⟩,⟨⟨Z1329,(R Z5610 u36 36),Z1329,Z1329⟩,⟨Z2342,(R (R Z7209 u10 10) u74 74),Z2342,Z2342⟩,(R u57 Z3118 57),Z4112⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4432 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1539,Z6562,Z1539,Z1539⟩,⟨Z2581,(R Z7588 u85 85),Z2581,Z2581⟩,Z3283⟩,⟨⟨(R u16 Z731 16),Z4648,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1811,(R (R Z6966 u70 70) u85 85),Z1811,Z1811⟩,⟨(R u37 Z2720 37),(R Z7806 u104 104),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3570⟩,⟨⟨(R u88 (R u68 Z1021 68) 88),Z5158,(R u88 (R u68 Z1021 68) 88),(R u88 (R u68 Z1021 68) 88)⟩,⟨(R Z2168 u74 74),(R Z7093 u71 71),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2941 121),Z3826⟩,⟨⟨(R u91 Z1381 91),(R Z5773 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,(R (R Z7245 u10 10) u74 74),Z2380,Z2380⟩,Z3175,Z4156⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4500 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1560 27),(R (R Z6892 u70 70) u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,Z7691,Z2600,Z2600⟩,(R Z3312 u120 120)⟩,⟨⟨(R u16 Z796 16),Z4690,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6999 u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2800 u120 120),Z7846,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3633⟩,⟨⟨(R u88 Z1134 88),(R Z5294 u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2229 44),(R Z7135 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2974 121),Z3866⟩,⟨⟨(R u27 Z1399 27),(R Z5848 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2432 u103 103),(R (R Z7264 u10 10) u74 74),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3198,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4312,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1483,(R Z6092 u70 70),Z1483,Z1483⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7324 u85 85) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3246⟩,⟨⟨Z647,(R Z4562 u36 36),Z647,Z647⟩,⟨(R u88 Z1634 88),(R (R (R Z6916 u10 10) u70 70) u74 74),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2654,(R Z7747 u104 104),Z2654,Z2654⟩,Z3385⟩,⟨⟨Z925,Z5021,Z925,Z925⟩,⟨(R u37 Z1971 37),(R Z7029 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z2856 u103 103) u120 120),Z3739⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R Z5443 u22 22),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u101 Z2307 101),(R Z7171 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3074,Z4078⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4372,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1519,(R (R Z6225 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2558,Z7516,Z2558,Z2558⟩,Z3271⟩,⟨⟨(R u16 Z686 16),Z4600,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R Z6951 u70 70) u104 104),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2693,Z7783,Z2693,Z2693⟩,Z3510⟩,⟨⟨(R u91 Z979 91),(R Z5090 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2106 121),(R (R (R Z7051 u10 10) u71 71) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2915 57),Z3786⟩,⟨⟨Z1351,(R Z5710 u36 36),Z1351,Z1351⟩,⟨(R Z2353 u38 38),(R (R (R Z7221 u10 10) u74 74) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3138 121),Z4124⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4456 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1543,(R Z6616 u104 104),Z1543,Z1543⟩,⟨Z2585,(R Z7596 u85 85),Z2585,Z2585⟩,Z3289⟩,⟨⟨Z766,(R Z4660 u120 120),Z766,Z766⟩,⟨Z1815,(R (R Z6970 u70 70) u85 85),Z1815,Z1815⟩,⟨(R u101 Z2738 101),(R Z7811 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3589⟩,⟨⟨(R u88 Z1028 88),Z5176,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u44 Z2175 44),(R (R Z7103 u71 71) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z2946,Z3833⟩,⟨⟨(R u91 Z1387 91),(R (R Z5779 u36 36) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2392,Z2392⟩,Z3181,Z4166⟩⟩,⟨⟨⟨(R u27 Z524 27),(R Z4516 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1571 27),(R (R Z6897 u70 70) u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,Z7699,Z2623,Z2623⟩,(R Z3316 u120 120)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4704,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 Z1893 101),(R Z7004 u70 70),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2804,Z3641⟩,⟨⟨Z1148,(R Z5376 u36 36),Z1148,Z1148⟩,⟨(R u44 Z2236 44),(R Z7141 u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2978 121),Z3876⟩,⟨⟨(R u27 Z1403 27),(R Z5857 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2437,Z2437⟩,Z3202,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4324 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1496,(R Z6156 u71 71),Z1496,Z1496⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7356,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3257⟩,⟨⟨Z666,(R Z4568 u36 36),Z666,Z666⟩,⟨(R u88 Z1647 88),(R Z6922 u70 70),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2662,Z7759,Z2662,Z2662⟩,Z3441⟩,⟨⟨Z931,Z5033,Z931,Z931⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z7034 u70 70),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2861,Z3747⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z5462 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3100,Z4088⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4398,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1528,Z6494,Z1528,Z1528⟩,⟨Z2570,Z7537,Z2570,Z2570⟩,Z3275⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),Z4616,(R (R (R Z718 u70 70) u74 74) u80 80),(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨Z1761,(R Z6956 u70 70),Z1761,Z1761⟩,⟨Z2697,Z7788,Z2697,Z2697⟩,Z3519⟩,⟨⟨Z989,(R Z5095 u22 22),Z989,Z989⟩,⟨(R u44 Z2128 44),(R Z7058 u71 71),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2930 121),Z3799⟩,⟨⟨(R Z1357 u74 74),(R Z5734 u120 120),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2367,(R (R (R Z7225 u10 10) u74 74) u85 85),Z2367,Z2367⟩,Z3155,Z4138⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4472,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1547,Z6683,Z1547,Z1547⟩,⟨Z2589,(R Z7618 u85 85),Z2589,Z2589⟩,Z3296⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4672,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u68 Z1854 68),(R Z6988 u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2764,Z7836,Z2764,Z2764⟩,Z3613⟩,⟨⟨(R u88 (R u68 Z1032 68) 88),(R Z5183 u120 120),(R u88 (R u68 Z1032 68) 88),(R u88 (R u68 Z1032 68) 88)⟩,⟨(R Z2217 u108 108),(R Z7124 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2950 57),Z3841⟩,⟨⟨(R u91 Z1391 91),(R Z5787 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2406,(R (R Z7254 u10 10) u74 74),Z2406,Z2406⟩,Z3187,Z4180⟩⟩,⟨⟨⟨(R u91 Z546 91),Z4528,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1585 91),(R (R (R Z6901 u10 10) u70 70) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,Z7721,Z2632,Z2632⟩,Z3322⟩,⟨⟨(R u65 Z859 65),(R Z4716 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1902 101),(R Z7008 u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2810,Z3651⟩,⟨⟨Z1168,(R Z5381 u36 36),Z1168,Z1168⟩,⟨(R u44 Z2246 44),(R (R Z7149 u71 71) u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z2982 121),Z3882⟩,⟨⟨(R u91 Z1423 91),(R (R (R Z6036 u10 10) u70 70) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u16 Z2444 16),(R (R Z7279 u10 10) u74 74),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3206,Z4268⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22432 ok22432)
